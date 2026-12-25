//! Checks from files alone that a document was logged, and by when.
//!
//! A publisher logs hashes and hands out `.tlog-proof` files. A reader who has the documents, the
//! proof files, and the public keys of the log and its witnesses can check everything here, offline.
//!
//! There are two kinds of log entry. A *commitment* holds the hash of a document, such as a plan. A
//! *result* holds the hash of another document and names the commitment it belongs to.
//!
//! # What a valid result shows
//!
//! When the witnesses signed the tree with the commitment, they had not been shown the result. Every
//! tree they sign contains the one before, so neither document can have changed since.
//!
//! # What it does not show
//!
//! - That the result was *produced* after the commitment. A log orders publication, not work. To show
//!   that, the work must use something that did not exist earlier, such as a random value published
//!   after the witnesses signed.
//! - That there were no other commitments. Someone can log a hundred plans and show you the one that
//!   worked. The log gives them away, since it holds a hundred entries, but the proof files do not.
//! - Anything at all, if the log and every witness you listed lie together.
//!
//! An entry holds only a hash. That hides a document nobody can guess, but not a short or
//! predictable one: anyone can hash their guess and compare.

use std::ffi::OsString;
use std::fmt;
use std::path::{Path, PathBuf};

use tlog_core::contract::{
    AppendError, MerkleContract, NoteError, PolicyAndWitnessContract, ProofError,
};
use tlog_core::policy_witness::{b64_decode, decode_dec_u64};
use tlog_core::spec::{Hash32, SignatureType, VerifiedCheckpoint, VerifierKey, MAX_NOTE_BYTES};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{encode_base64_bytes, RealSignatureOracle, Sha256Oracle};

const PROOF_HEADER: &str = "c2sp.org/tlog-proof@v1";
const COMMITMENT_HEADER: &str = "github.com/1zeroone0/tlog-tiles-pq/commitment@v1";
const RESULT_HEADER: &str = "github.com/1zeroone0/tlog-tiles-pq/result@v1";

/// A `u64` tree is at most 64 levels deep.
const MAX_INCLUSION_HASHES: usize = 64;

/// Largest proof file worth reading: the largest checkpoint, and as much again for the rest.
pub const MAX_PROOF_FILE_BYTES: usize = 2 * MAX_NOTE_BYTES;

/// Why a proof was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyError {
    /// The keys to trust make no sense together.
    Policy(&'static str),
    /// Not a well-formed `tlog-proof@v1` file.
    Malformed(&'static str),
    /// The checkpoint is malformed, is for another log, or lacks a valid signature from every key.
    Checkpoint(NoteError),
    /// The entry is not at this index of the signed tree.
    NotInTree(ProofError),
    /// The witnesses signed the commitment only in a tree that already held the result.
    ResultNotLater,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Policy(why) => write!(f, "unusable keys: {why}"),
            Self::Malformed(why) => write!(f, "not a valid proof file: {why}"),
            Self::Checkpoint(e) => write!(f, "checkpoint not accepted: {e:?}"),
            Self::NotInTree(e) => write!(f, "the document is not in the signed tree: {e:?}"),
            Self::ResultNotLater => write!(
                f,
                "the tree that proves the commitment already held the result"
            ),
        }
    }
}

impl std::error::Error for VerifyError {}

/// The log entry that commits to a document.
#[must_use]
pub fn commitment_entry(document: Hash32) -> Vec<u8> {
    format!("{COMMITMENT_HEADER}\nsha256 {}\n", hex(document)).into_bytes()
}

/// The log entry for the result of an earlier commitment, given that commitment's leaf hash.
#[must_use]
pub fn result_entry(document: Hash32, commitment: Hash32) -> Vec<u8> {
    format!(
        "{RESULT_HEADER}\nsha256 {}\ncommitment {}\n",
        hex(document),
        hex(commitment)
    )
    .into_bytes()
}

/// Lowercase hex, as `sha256sum` prints it.
#[must_use]
pub fn hex(hash: Hash32) -> String {
    hash.0.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Where the proof for a document is kept: `plan.json` has `plan.json.tlog-proof`.
#[must_use]
pub fn proof_path(document: &Path) -> PathBuf {
    let mut path = OsString::from(document);
    path.push(".tlog-proof");
    PathBuf::from(path)
}

/// The log and the witnesses that a reader trusts. Every key listed must have signed.
#[derive(Debug, Clone)]
pub struct Policy {
    origin: Vec<u8>,
    log_keys: Vec<VerifierKey>,
    witness_keys: Vec<VerifierKey>,
}

impl Policy {
    /// Refuses keys that would make "witnessed" mean less than it says: no witness at all, a witness
    /// key whose signatures carry no time, or one key listed twice, such as a log that is its own
    /// witness.
    pub fn new(
        origin: &[u8],
        log_keys: Vec<VerifierKey>,
        witness_keys: Vec<VerifierKey>,
    ) -> Result<Self, VerifyError> {
        if log_keys.is_empty() {
            return Err(VerifyError::Policy("no log key"));
        }
        if witness_keys.is_empty() {
            return Err(VerifyError::Policy("no witness key"));
        }
        if witness_keys
            .iter()
            .any(|key| key.sig_type != SignatureType::MlDsa44CheckpointCosig)
        {
            return Err(VerifyError::Policy(
                "a witness key must be ML-DSA-44 (0x06), because Ed25519 log signatures carry no time",
            ));
        }
        let mut public_keys: Vec<&[u8]> = log_keys
            .iter()
            .chain(&witness_keys)
            .map(|key| key.public_key.as_slice())
            .collect();
        public_keys.sort_unstable();
        if public_keys.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(VerifyError::Policy(
                "one key is listed twice, so it would vouch for itself",
            ));
        }
        Ok(Self {
            origin: origin.to_vec(),
            log_keys,
            witness_keys,
        })
    }

    /// Checks that all of `keys` signed this checkpoint of this log.
    fn check<'a>(
        &self,
        checkpoint: &[u8],
        keys: impl Iterator<Item = &'a VerifierKey>,
    ) -> Result<VerifiedCheckpoint<Sha256Oracle, RealSignatureOracle>, VerifyError> {
        let keys: Vec<VerifierKey> = keys.cloned().collect();
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            checkpoint,
            &self.origin,
            &keys,
        )
        .map_err(VerifyError::Checkpoint)
    }

    /// Checks that every witness signed this checkpoint, and returns when the last one did. Even if
    /// only one of them is honest, the entry was logged by then.
    fn witnessed_at(&self, checkpoint: &[u8]) -> Result<u64, VerifyError> {
        // The log's ML-DSA signature has a time as well, but the log can write any time it likes. So
        // read each witness's time from a check that leaves that key out.
        let untimed = |key: &&VerifierKey| key.sig_type == SignatureType::Ed25519;
        let mut latest = 0;
        for witness in &self.witness_keys {
            let keys = self.log_keys.iter().filter(untimed).chain([witness]);
            let time = self.check(checkpoint, keys)?.min_cosig_timestamp();
            latest =
                latest.max(time.ok_or(VerifyError::Policy("a witness signature has no time"))?);
        }
        Ok(latest)
    }
}

/// What a valid proof shows about one entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Logged {
    pub leaf_hash: Hash32,
    /// Position of the entry in the log, from 0.
    pub index: u64,
    /// Entries in the tree that the log and the witnesses signed.
    pub tree_size: u64,
    /// Unix time by which every witness had signed that tree, by their own clocks.
    pub witnessed_at: u64,
}

/// A C2SP `tlog-proof@v1` file: where an entry is, and the signed checkpoint that covers it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TlogProof {
    pub index: u64,
    /// Inclusion proof, from the entry's sibling up to a child of the root.
    pub inclusion: Vec<Hash32>,
    pub checkpoint: Vec<u8>,
}

impl TlogProof {
    /// Reads a proof file. Nothing in it is trusted until [`verify`](Self::verify) succeeds.
    pub fn parse(file: &[u8]) -> Result<Self, VerifyError> {
        let mut rest = file;
        let mut next_line = || {
            let end = rest.iter().position(|&byte| byte == b'\n');
            let end = end.ok_or(VerifyError::Malformed("it ends in the middle of a line"))?;
            let line = &rest[..end];
            rest = &rest[end + 1..];
            Ok(line)
        };

        if next_line()? != PROOF_HEADER.as_bytes() {
            return Err(VerifyError::Malformed(
                "the first line is not tlog-proof@v1",
            ));
        }
        let mut line = next_line()?;
        if let Some(extra) = line.strip_prefix(b"extra ") {
            // Nobody signs this line, so it is checked for form and then dropped.
            b64_decode(extra)
                .map_err(|_| VerifyError::Malformed("bad base64 in the extra line"))?;
            line = next_line()?;
        }
        let index = line
            .strip_prefix(b"index ")
            .and_then(|digits| decode_dec_u64(digits).ok())
            .ok_or(VerifyError::Malformed("no valid index line"))?;

        let mut inclusion = Vec::new();
        loop {
            let line = next_line()?;
            if line.is_empty() {
                break;
            }
            if inclusion.len() == MAX_INCLUSION_HASHES {
                return Err(VerifyError::Malformed(
                    "more hashes than any tree has levels",
                ));
            }
            let hash = b64_decode(line).ok().and_then(|raw| raw.try_into().ok());
            inclusion.push(Hash32(
                hash.ok_or(VerifyError::Malformed("a proof line is not a base64 hash"))?,
            ));
        }
        Ok(Self {
            index,
            inclusion,
            checkpoint: rest.to_vec(),
        })
    }

    #[must_use]
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = format!("{PROOF_HEADER}\nindex {}\n", self.index).into_bytes();
        for hash in &self.inclusion {
            out.extend_from_slice(&encode_base64_bytes(&hash.0));
            out.push(b'\n');
        }
        out.push(b'\n');
        out.extend_from_slice(&self.checkpoint);
        out
    }

    /// Checks that `entry` is in a tree that the log and every witness signed.
    pub fn verify(&self, policy: &Policy, entry: &[u8]) -> Result<Logged, VerifyError> {
        let checkpoint = policy.check(&self.checkpoint, policy.log_keys.iter())?;
        let witnessed_at = policy.witnessed_at(&self.checkpoint)?;
        let leaf_hash = leaf_hash(entry)?;
        VerifiedTlogCore::verify_inclusion(
            &Sha256Oracle,
            self.index,
            checkpoint.tree_size(),
            leaf_hash,
            &self.inclusion,
            checkpoint.root_hash(),
        )
        .map_err(VerifyError::NotInTree)?;
        Ok(Logged {
            leaf_hash,
            index: self.index,
            tree_size: checkpoint.tree_size(),
            witnessed_at,
        })
    }
}

fn leaf_hash(entry: &[u8]) -> Result<Hash32, VerifyError> {
    VerifiedTlogCore::leaf_hash(&Sha256Oracle, entry).map_err(|e| match e {
        AppendError::EntryTooLarge | AppendError::TreeSizeOverflow => {
            VerifyError::Malformed("the entry is larger than a log can hold")
        }
    })
}

/// Checks a result and the commitment it belongs to. Each document is given by its SHA-256.
///
/// Returns what is shown about the commitment, then about the result.
pub fn verify_result(
    policy: &Policy,
    (commitment, commitment_proof): (Hash32, &TlogProof),
    (result, result_proof): (Hash32, &TlogProof),
) -> Result<(Logged, Logged), VerifyError> {
    let commitment = commitment_proof.verify(policy, &commitment_entry(commitment))?;
    let result = result_proof.verify(policy, &result_entry(result, commitment.leaf_hash))?;
    // The tree that the witnesses signed for the commitment holds entries 0 to tree_size - 1.
    if result.index < commitment.tree_size {
        return Err(VerifyError::ResultNotLater);
    }
    Ok((commitment, result))
}
