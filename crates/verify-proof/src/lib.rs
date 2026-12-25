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
//! The witnesses signed a tree that held the commitment, and not yet this entry for the result. Every
//! tree they sign contains the one before, so neither entry can have changed since.
//!
//! # What it does not show
//!
//! - That the result was new. It may have been known for long, and even be in the log already:
//!   whoever has a result can log a commitment that fits it, and then the same result once more.
//! - That there were no other commitments. Someone can log a hundred plans and show you the one that
//!   worked.
//! - Anything at all, if the log and every witness you listed lie together.
//!
//! The log gives away the first two, since it holds every entry, but a proof is about one. Without
//! reading the whole log, a reader can insist on a log for each question, and accept only entry 0 as
//! the commitment. To show that the *work* came later, it must use something that did not exist
//! earlier, such as a random value published after the witnesses signed.
//!
//! An entry holds only a hash. That hides a document nobody can guess, but not a short or
//! predictable one: anyone can hash their guess and compare.

pub mod cli;

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt;
use std::fs::File;
use std::path::{Path, PathBuf};

use tlog_core::contract::{
    AppendError, MerkleContract, NoteError, PolicyAndWitnessContract, ProofError,
};
use tlog_core::policy_witness::{b64_decode, decode_dec_u64};
use tlog_core::spec::{Hash32, SignatureType, VerifiedCheckpoint, VerifierKey, MAX_NOTE_BYTES};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{encode_base64_bytes, RealSignatureOracle, Sha256Oracle};
use tlog_store::read_at_most;

const PROOF_HEADER: &str = "c2sp.org/tlog-proof@v1";
const COMMITMENT_HEADER: &str = "github.com/1zeroone0/tlog-tiles-pq/commitment@v1";
const RESULT_HEADER: &str = "github.com/1zeroone0/tlog-tiles-pq/result@v1";

/// A `u64` tree is at most 64 levels deep.
const MAX_INCLUSION_HASHES: usize = 64;

/// Largest policy or proof file worth reading: the largest checkpoint, and as much again.
const MAX_FILE_BYTES: usize = 2 * MAX_NOTE_BYTES;

/// Why a proof was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifyError {
    /// A file could not be read.
    Unreadable(String),
    /// Not a policy file that this verifier accepts.
    Policy(String),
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
            Self::Unreadable(why) => write!(f, "failed to read {why}"),
            Self::Policy(why) => write!(f, "policy not accepted: {why}"),
            Self::Malformed(why) => write!(f, "not a valid proof file: {why}"),
            Self::Checkpoint(e) => write!(f, "checkpoint not accepted: {e:?}"),
            Self::NotInTree(e) => write!(f, "the document is not in the signed tree: {e:?}"),
            Self::ResultNotLater => write!(
                f,
                "the commitment's proof is about a tree that already held this result, so it does not show which came first. Only a proof from before the result was logged does"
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

/// The SHA-256 of a file of any size.
pub fn hash_document(path: &Path) -> Result<Hash32, VerifyError> {
    File::open(path)
        .and_then(Sha256Oracle::digest_reader)
        .map_err(|e| unreadable(path, &e))
}

fn read_file(path: &Path) -> Result<Vec<u8>, VerifyError> {
    File::open(path)
        .and_then(|file| read_at_most(file, MAX_FILE_BYTES))
        .map_err(|e| unreadable(path, &e))
}

fn unreadable(path: &Path, error: &std::io::Error) -> VerifyError {
    VerifyError::Unreadable(format!("'{}': {error}", path.display()))
}

/// Where the proof for a document is kept: `plan.json` has `plan.json.tlog-proof`.
#[must_use]
pub fn proof_path(document: &Path) -> PathBuf {
    let mut path = OsString::from(document);
    path.push(".tlog-proof");
    PathBuf::from(path)
}

/// A witness that a reader trusts.
#[derive(Debug, Clone)]
pub struct TrustedWitness {
    pub key: VerifierKey,
    /// Where the log asks this witness for signatures. Readers do not need it.
    pub url: Option<String>,
}

/// The log and the witnesses that a reader trusts. All of them must have signed.
#[derive(Debug, Clone)]
pub struct Policy {
    log_keys: Vec<VerifierKey>,
    witnesses: Vec<TrustedWitness>,
}

impl Policy {
    pub fn read(path: &Path) -> Result<Self, VerifyError> {
        Self::parse(&read_file(path)?)
    }

    /// Parses a [C2SP policy file](https://c2sp.org/tlog-policy), such as:
    ///
    /// ```text
    /// log <key of the log>
    /// witness north <key of a witness> https://witness.example/
    /// witness south <key of a witness>
    /// group both all north south
    /// quorum both
    /// ```
    ///
    /// This verifier always wants every key to sign, and refuses a policy that asks for less:
    ///
    /// - All `log` lines must be keys of one log. The standard accepts a signature by any of them, so
    ///   that a log with an Ed25519 and an ML-DSA key could get by with the weaker one.
    /// - Each witness in the quorum must sign. If one of two were enough, one could sign for the
    ///   commitment and the other for the result, and neither would have compared the two trees.
    pub fn parse(file: &[u8]) -> Result<Self, VerifyError> {
        let mut log_keys = Vec::new();
        let mut witnesses = Vec::new();
        // Each name stands for the witnesses that must sign, by their positions in `witnesses`: one,
        // or all members of a group.
        let mut names: BTreeMap<&[u8], Vec<usize>> = BTreeMap::new();
        let mut grouped: BTreeSet<&[u8]> = BTreeSet::new();
        let mut quorum = None;

        for (number, line) in (1..).zip(file.split(|&byte| byte == b'\n')) {
            let refuse = |why: &str| VerifyError::Policy(format!("line {number}: {why}"));
            let parse_key = |vkey: &[u8]| {
                VerifiedTlogCore::parse_vkey(&Sha256Oracle, vkey)
                    .map_err(|e| refuse(&format!("bad key: {e:?}")))
            };
            if line
                .iter()
                .any(|&byte| byte.is_ascii_control() && byte != b'\t')
            {
                return Err(refuse("control character"));
            }
            let words: Vec<&[u8]> = line
                .split(|&byte| byte == b' ' || byte == b'\t')
                .filter(|word| !word.is_empty())
                .collect();

            let (name, must_sign) = match words[..] {
                [] => continue,
                [first, ..] if first[0] == b'#' => continue,
                [b"log", vkey] | [b"log", vkey, _] => {
                    log_keys.push(parse_key(vkey)?);
                    continue;
                }
                [b"witness", name, vkey] | [b"witness", name, vkey, _] => {
                    let url = words.get(3).map(|url| String::from_utf8_lossy(url).into());
                    let key = parse_key(vkey)?;
                    witnesses.push(TrustedWitness { key, url });
                    (name, vec![witnesses.len() - 1])
                }
                [b"group", name, needed, ref members @ ..] if !members.is_empty() => {
                    let needed = match needed {
                        b"all" => members.len() as u64,
                        b"any" => 1,
                        k => decode_dec_u64(k).map_err(|_| refuse("bad threshold"))?,
                    };
                    if needed != members.len() as u64 {
                        return Err(refuse("not every member of this group would have to sign"));
                    }
                    let mut must_sign = Vec::new();
                    for &member in members {
                        if !grouped.insert(member) {
                            return Err(refuse("a member is already in a group"));
                        }
                        must_sign
                            .extend(names.get(member).ok_or_else(|| refuse("unknown member"))?);
                    }
                    (name, must_sign)
                }
                [b"quorum", b"none"] => {
                    return Err(refuse("without a witness, nothing shows when"))
                }
                [b"quorum", name] => {
                    let must_sign = names.get(name).ok_or_else(|| refuse("unknown quorum"))?;
                    if quorum.replace(must_sign.clone()).is_some() {
                        return Err(refuse("second quorum line"));
                    }
                    continue;
                }
                _ => return Err(refuse("not a log, witness, group or quorum line")),
            };
            if name == b"none" || names.insert(name, must_sign).is_some() {
                return Err(refuse("this name is taken"));
            }
        }
        let quorum = quorum.ok_or_else(|| VerifyError::Policy("no quorum line".into()))?;
        Self::new(log_keys, &witnesses, &quorum)
    }

    /// Refuses keys that would make "witnessed" mean less than it says.
    fn new(
        log_keys: Vec<VerifierKey>,
        listed: &[TrustedWitness],
        quorum: &[usize],
    ) -> Result<Self, VerifyError> {
        let refuse = |why: &str| Err(VerifyError::Policy(why.into()));
        let Some(first) = log_keys.first() else {
            return refuse("no log line");
        };
        if log_keys.iter().any(|key| key.key_name != first.key_name) {
            return refuse("the log lines name more than one log");
        }
        let witnesses: Vec<_> = quorum.iter().map(|&at| listed[at].clone()).collect();
        if witnesses
            .iter()
            .any(|witness| witness.key.sig_type != SignatureType::MlDsa44CheckpointCosig)
        {
            return refuse(
                "a witness key must be ML-DSA-44 (0x06): an Ed25519 log key signs no time",
            );
        }
        let mut public_keys: Vec<&[u8]> = log_keys
            .iter()
            .chain(listed.iter().map(|witness| &witness.key))
            .map(|key| key.public_key.as_slice())
            .collect();
        public_keys.sort_unstable();
        if public_keys.windows(2).any(|pair| pair[0] == pair[1]) {
            return refuse("one key is listed twice, so it would vouch for itself");
        }
        Ok(Self {
            log_keys,
            witnesses,
        })
    }

    /// The name of the log, which every checkpoint starts with.
    #[must_use]
    pub fn origin(&self) -> &[u8] {
        &self.log_keys[0].key_name
    }

    #[must_use]
    pub fn log_keys(&self) -> &[VerifierKey] {
        &self.log_keys
    }

    #[must_use]
    pub fn witnesses(&self) -> &[TrustedWitness] {
        &self.witnesses
    }

    /// Checks that the log and every witness signed this checkpoint. Also returns when the last of the
    /// witnesses did: even if only one of them is honest, the tree existed by then.
    pub fn verify_checkpoint(&self, note: &[u8]) -> Result<(SignedTree, u64), VerifyError> {
        let tree = self.check(note, self.log_keys.iter())?;
        // The log's ML-DSA signature has a time as well, but the log can write any time it likes. So
        // read each witness's time from a check that leaves that key out.
        let untimed = |key: &&VerifierKey| key.sig_type == SignatureType::Ed25519;
        let mut witnessed_at = 0;
        for witness in &self.witnesses {
            let keys = self.log_keys.iter().filter(untimed).chain([&witness.key]);
            let time = self.check(note, keys)?.min_cosig_timestamp();
            let time = time.ok_or(VerifyError::Checkpoint(NoteError::RequiredKeyMissing))?;
            witnessed_at = witnessed_at.max(time);
        }
        Ok((tree, witnessed_at))
    }

    /// Checks that all of `keys` signed this checkpoint of this log.
    fn check<'a>(
        &self,
        note: &[u8],
        keys: impl Iterator<Item = &'a VerifierKey>,
    ) -> Result<SignedTree, VerifyError> {
        let keys: Vec<VerifierKey> = keys.cloned().collect();
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            note,
            self.origin(),
            &keys,
        )
        .map_err(VerifyError::Checkpoint)
    }
}

/// The size and root of a tree, from a checkpoint with valid signatures.
pub type SignedTree = VerifiedCheckpoint<Sha256Oracle, RealSignatureOracle>;

/// What a valid proof shows about one entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Logged {
    pub leaf_hash: Hash32,
    /// Position of the entry in the log, from 0.
    pub index: u64,
    /// Entries in the tree that the log and the witnesses signed.
    pub tree_size: u64,
    /// Unix time by which every witness had signed that tree, by their own clocks. The order of two
    /// entries comes from the trees and not from these times, which can go back if a clock is set.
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
    /// Reads the proof of a document from the file next to it.
    pub fn read_for(document: &Path) -> Result<Self, VerifyError> {
        Self::parse(&read_file(&proof_path(document))?)
    }

    /// Parses a proof file. Nothing in it is trusted until [`verify`](Self::verify) succeeds.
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
        let (tree, witnessed_at) = policy.verify_checkpoint(&self.checkpoint)?;
        let leaf_hash = leaf_hash(entry)?;
        VerifiedTlogCore::verify_inclusion(
            &Sha256Oracle,
            self.index,
            tree.tree_size(),
            leaf_hash,
            &self.inclusion,
            tree.root_hash(),
        )
        .map_err(VerifyError::NotInTree)?;
        Ok(Logged {
            leaf_hash,
            index: self.index,
            tree_size: tree.tree_size(),
            witnessed_at,
        })
    }
}

/// The hash that stands for an entry in the log, which is also how a result names its commitment.
pub fn leaf_hash(entry: &[u8]) -> Result<Hash32, VerifyError> {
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
