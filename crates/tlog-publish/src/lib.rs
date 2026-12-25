//! Logs hashes of documents and gets witnesses to sign for them.
//!
//! [`Publisher`] keeps a log on disk. For each document it returns a proof that anyone can check
//! offline with `verify-proof`, so readers do not have to trust this crate, or the publisher.
//! [`verify_proof`] says what such a proof shows, and what it does not.

mod witness;

use std::fmt;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use tlog_core::contract::PolicyAndWitnessContract;
use tlog_core::spec::{Hash32, VerifierKey};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{
    CryptoError, Ed25519Key, HybridCheckpointSigner, MlDsa44Key, RealSignatureOracle, Sha256Oracle,
};
use tlog_store::{
    build_consistency_proof_from_tiles, build_inclusion_proof_from_tiles, find_leaf_in_tiles,
    root_from_tiles, CheckpointSigner, LogStore, RealFs, StoreError,
};
use verify_proof::{
    commitment_entry, leaf_hash, result_entry, verify_result, Policy, TlogProof, VerifyError,
};

pub use witness::{HttpWitness, LocalWitness, Witness, WitnessError};

/// Seconds since 1970 by this computer's clock.
///
/// # Panics
///
/// If the clock is set to a time before 1970.
#[must_use]
pub fn unix_time() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("the clock is set to a time before 1970")
        .as_secs()
}

/// The secret keys of a log. Every checkpoint is signed with both: Ed25519 is what most tools and
/// witnesses know today, and ML-DSA-44 also holds against a quantum computer.
pub struct LogKey {
    signer: HybridCheckpointSigner,
    verifier_keys: Vec<VerifierKey>,
}

impl LogKey {
    /// Derives the keys of the log `origin` from two random seeds: Ed25519, then ML-DSA-44.
    pub fn from_seeds(
        origin: &[u8],
        [ed25519, ml_dsa_44]: &[[u8; 32]; 2],
    ) -> Result<Self, CryptoError> {
        let signer = HybridCheckpointSigner::new(
            Some(Ed25519Key::from_seed(origin.to_vec(), ed25519)?),
            MlDsa44Key::from_seed(origin.to_vec(), ml_dsa_44)?,
        )?;
        let verifier_keys = signer.verifier_keys();
        Ok(Self {
            signer,
            verifier_keys,
        })
    }

    /// The public keys, as the `log` lines of a policy file.
    #[must_use]
    pub fn policy_lines(&self) -> String {
        let vkeys = self.signer.vkeys();
        vkeys.iter().map(|vkey| format!("log {vkey}\n")).collect()
    }
}

impl CheckpointSigner for LogKey {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        self.signer
            .sign_checkpoint(origin, tree_size, root_hash, timestamp_unix_s)
            .map_err(|e| StoreError::SignerFailed(e.to_string()))
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        &self.verifier_keys
    }
}

/// Why there is no proof. The entry may be in the log all the same: see [`Publisher::publish`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PublishError {
    /// The policy names other log keys than the secret ones.
    WrongKey,
    /// A witness says that it signed for more entries than this copy of the log has.
    OldCopy {
        witness: String,
        seen: u64,
        here: u64,
    },
    /// This computer's clock is this many seconds ahead of the clocks of all witnesses.
    FastClock { ahead: u64 },
    Witness {
        witness: String,
        error: WitnessError,
    },
    /// The log itself failed. See [`LogStore::append_batch`] for what an append leaves behind.
    Store(StoreError),
    /// What was published, or the commitment that a result belongs to, does not pass the check that
    /// readers make.
    Verify(VerifyError),
}

impl fmt::Display for PublishError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongKey => write!(f, "the secret key does not match the log keys in the policy"),
            Self::OldCopy {
                witness,
                seen,
                here,
            } => write!(
                f,
                "the witness {witness} says that it signed for {seen} entries, but this copy of the log has {here}"
            ),
            Self::FastClock { ahead } => write!(
                f,
                "this computer's clock is {ahead} seconds ahead of the witnesses"
            ),
            Self::Witness { witness, error } => write!(f, "the witness {witness} {error}"),
            Self::Store(e) => write!(f, "{e}"),
            Self::Verify(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for PublishError {}

impl From<StoreError> for PublishError {
    fn from(e: StoreError) -> Self {
        Self::Store(e)
    }
}

impl From<VerifyError> for PublishError {
    fn from(e: VerifyError) -> Self {
        Self::Verify(e)
    }
}

/// How far this computer's clock may be ahead of the witnesses, in seconds.
///
/// The store never signs an earlier time than its last. So once a clock that ran ahead is set right,
/// the log takes no entries for as long as it was ahead.
const MAX_CLOCK_LEAD: u64 = 60 * 60;

type Store = LogStore<RealFs, Sha256Oracle, RealSignatureOracle, LogKey>;

/// A log, and the witnesses that sign for it.
pub struct Publisher<W> {
    store: Store,
    policy: Policy,
    witnesses: Vec<W>,
}

impl<W: Witness> Publisher<W> {
    /// Opens or creates the log in `dir`, and gets the witnesses to sign its newest checkpoint.
    ///
    /// Asking them first protects against an old copy of the log, say from a backup. It looks fine by
    /// itself, but adding to it would sign a second version of entries that the lost part had. A
    /// witness that signed for the lost part remembers it, so this fails before anything is added. If
    /// none did, nobody can tell, but no reader has accepted that part either.
    ///
    /// Their clocks also show whether `now` is far too late. A log that is new, or that has an append
    /// to finish, is signed before they are asked, so a wrong clock can still get into that signature.
    pub fn open(
        dir: &Path,
        key: LogKey,
        policy: Policy,
        witnesses: Vec<W>,
        now: u64,
    ) -> Result<Self, PublishError> {
        if !policy
            .log_keys()
            .iter()
            .all(|trusted| key.verifier_keys.contains(trusted))
        {
            return Err(PublishError::WrongKey);
        }
        let fs = RealFs::open_or_create(dir).map_err(StoreError::Fs)?;
        let root = fs.root_path().to_string();
        let origin = policy.origin().to_vec();
        let store = LogStore::open(
            fs,
            Sha256Oracle,
            RealSignatureOracle,
            key,
            root,
            origin,
            now,
        )?;
        let mut publisher = Self {
            store,
            policy,
            witnesses,
        };
        let checkpoint = publisher.witnessed_checkpoint(publisher.store.tree_size())?;
        let (_, witnessed_at) = publisher.policy.verify_checkpoint(&checkpoint)?;
        let ahead = now.saturating_sub(witnessed_at);
        if ahead > MAX_CLOCK_LEAD {
            return Err(PublishError::FastClock { ahead });
        }
        Ok(publisher)
    }

    /// Number of entries in the log.
    pub fn tree_size(&self) -> u64 {
        self.store.tree_size()
    }

    /// Logs a commitment to a document, given its SHA-256.
    pub fn commitment(&mut self, document: Hash32, now: u64) -> Result<TlogProof, PublishError> {
        self.publish(&commitment_entry(document), now)
    }

    /// Logs the result of an earlier commitment.
    pub fn result(
        &mut self,
        (committed, commitment_proof): (Hash32, &TlogProof),
        document: Hash32,
        now: u64,
    ) -> Result<TlogProof, PublishError> {
        // This comes first because a result can only be shown to be later than its commitment if the
        // witnesses signed for the commitment before the result was in the log.
        let commitment = commitment_proof.verify(&self.policy, &commitment_entry(committed))?;
        let proof = self.publish(&result_entry(document, commitment.leaf_hash), now)?;
        verify_result(
            &self.policy,
            (committed, commitment_proof),
            (document, &proof),
        )?;
        Ok(proof)
    }

    /// Logs any entry, unless it is in the log already, and returns the proof of it.
    ///
    /// If this fails after the entry was added, say because a witness was down, calling it again
    /// finishes the job.
    pub fn publish(&mut self, entry: &[u8], now: u64) -> Result<TlogProof, PublishError> {
        let old_size = self.store.tree_size();
        let found = find_leaf_in_tiles(
            self.store.fs(),
            &Sha256Oracle,
            self.store.public_dir(),
            old_size,
            self.store.root_hash(),
            leaf_hash(entry)?,
        )?;
        let index = match found {
            Some(index) => index,
            None => self.store.append_batch(&[entry], now)?.start_index,
        };
        let proof = TlogProof {
            index,
            inclusion: build_inclusion_proof_from_tiles(
                self.store.fs(),
                &Sha256Oracle,
                self.store.public_dir(),
                self.store.tree_size(),
                self.store.root_hash(),
                index,
            )?,
            checkpoint: self.witnessed_checkpoint(old_size)?,
        };
        // Exactly what a reader will check. No fault that we know of gets this far.
        proof.verify(&self.policy, entry)?;
        Ok(proof)
    }

    /// The newest checkpoint, with a signature from every witness.
    ///
    /// `old_size` is a guess at the last tree they signed. A wrong guess costs one more request.
    fn witnessed_checkpoint(&mut self, old_size: u64) -> Result<Vec<u8>, PublishError> {
        let mut checkpoint = self.store.checkpoint_bytes().to_vec();
        for witness in &mut self.witnesses {
            checkpoint.extend(ask_witness(&self.store, witness, old_size)?);
        }
        Ok(checkpoint)
    }
}

/// Gets one witness to sign the newest checkpoint. Returns its signature line.
fn ask_witness<W: Witness>(
    store: &Store,
    witness: &mut W,
    mut old_size: u64,
) -> Result<Vec<u8>, PublishError> {
    let name = String::from_utf8_lossy(&witness.key().key_name).into_owned();
    let failed = |error| PublishError::Witness {
        witness: name.clone(),
        error,
    };
    let here = store.tree_size();
    let mut asked_again = false;
    let reply = loop {
        let proof = if old_size == 0 {
            Vec::new()
        } else {
            let (fs, dir) = (store.fs(), store.public_dir());
            let old_root = root_from_tiles(fs, &Sha256Oracle, dir, here, old_size)?;
            build_consistency_proof_from_tiles(
                fs,
                &Sha256Oracle,
                dir,
                old_size,
                here,
                old_root,
                store.root_hash(),
            )?
        };
        match witness.add_checkpoint(old_size, &proof, store.checkpoint_bytes()) {
            Ok(reply) => break reply,
            Err(WitnessError::Conflict { size: seen }) if seen > here => {
                return Err(PublishError::OldCopy {
                    witness: name,
                    seen,
                    here,
                });
            }
            Err(WitnessError::Conflict { size: seen }) if !asked_again => {
                old_size = seen;
                asked_again = true;
            }
            Err(error) => return Err(failed(error)),
        }
    };

    // The reply may hold signatures by other keys as well. Keep the one that verifies with this
    // witness's key, and nothing else that it sent.
    let signature = reply.split_inclusive(|&byte| byte == b'\n').find(|line| {
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            &[store.checkpoint_bytes(), line].concat(),
            store.origin(),
            std::slice::from_ref(witness.key()),
        )
        .is_ok()
    });
    match signature {
        Some(line) => Ok(line.to_vec()),
        None => Err(failed(WitnessError::Unavailable(
            "its reply has no valid signature by its key".to_string(),
        ))),
    }
}
