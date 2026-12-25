//! The publisher with witnesses in this process. `cli.rs` has them behind HTTP.

use std::cell::Cell;
use std::fs;
use std::path::Path;

use tempfile::TempDir;
use tlog_core::contract::NoteError;
use tlog_core::spec::{Hash32, VerifierKey};
use tlog_crypto::{format_vkey, MlDsa44Key, RealSignatureOracle, Sha256Oracle};
use tlog_publish::{LocalWitness, LogKey, PublishError, Publisher, Witness, WitnessError};
use tlog_store::{CheckpointSigner, LogStore, RealFs, StoreError};
use verify_proof::{commitment_entry, verify_result, Policy, VerifyError};

const ORIGIN: &[u8] = b"example.com/lab";
const CHECKPOINT: &str = "log/public/checkpoint";

fn log_key() -> LogKey {
    LogKey::from_seeds(ORIGIN, &[[1; 32], [2; 32]]).expect("key")
}

fn new_witness(seed: u8) -> LocalWitness {
    let name = format!("witness.example/{seed}").into_bytes();
    let key = MlDsa44Key::from_seed(name, &[seed; 32]).expect("key");
    LocalWitness::new(key, ORIGIN, log_key().required_vkeys())
}

fn policy(witnesses: &[&LocalWitness]) -> Policy {
    let mut file = log_key().policy_lines();
    let mut names = String::new();
    for (i, witness) in witnesses.iter().enumerate() {
        file += &format!("witness w{i} {}\n", format_vkey(witness.key()));
        names += &format!(" w{i}");
    }
    file += &format!("group everyone all{names}\nquorum everyone\n");
    Policy::parse(file.as_bytes()).expect("policy")
}

fn open<W: Witness>(
    dir: &TempDir,
    policy: &Policy,
    witnesses: Vec<W>,
) -> Result<Publisher<W>, PublishError> {
    let log = dir.path().join("log");
    Publisher::open(&log, log_key(), policy.clone(), witnesses, 1)
}

fn temp_dir() -> TempDir {
    tempfile::tempdir().expect("temp dir")
}

fn hash(document: &str) -> Hash32 {
    Sha256Oracle::digest(document.as_bytes())
}

#[test]
fn a_result_is_shown_to_be_later_than_its_commitment() {
    let dir = temp_dir();
    let mut witness = new_witness(7);
    let policy = policy(&[&witness]);
    let (plan, result) = (hash("plan"), hash("result"));

    // Each step opens the log again, as the command-line tool does.
    witness.clock = || 100;
    let plan_proof = open(&dir, &policy, vec![&mut witness])
        .and_then(|mut log| log.commitment(plan, 1))
        .expect("commitment");
    witness.clock = || 200;
    let result_proof = open(&dir, &policy, vec![&mut witness])
        .and_then(|mut log| log.result((plan, &plan_proof), result, 1))
        .expect("result");

    let (before, after) =
        verify_result(&policy, (plan, &plan_proof), (result, &result_proof)).expect("valid");
    let shown =
        |logged: verify_proof::Logged| (logged.index, logged.tree_size, logged.witnessed_at);
    assert_eq!((shown(before), shown(after)), ((0, 1, 100), (1, 2, 200)));
}

#[test]
fn a_result_is_not_logged_without_a_valid_commitment() {
    let dir = temp_dir();
    let mut witness = new_witness(7);
    let policy = policy(&[&witness]);
    let mut log = open(&dir, &policy, vec![&mut witness]).expect("open");
    let proof = log.commitment(hash("plan"), 1).expect("commitment");
    let refused = log.result((hash("another plan"), &proof), hash("result"), 1);
    assert!(matches!(
        refused,
        Err(PublishError::Verify(VerifyError::NotInTree(_)))
    ));
    assert_eq!(log.tree_size(), 1);
}

#[test]
fn a_commitment_proof_from_after_the_result_is_too_late() {
    let dir = temp_dir();
    let mut witness = new_witness(7);
    let policy = policy(&[&witness]);
    let mut log = open(&dir, &policy, vec![&mut witness]).expect("open");
    let (plan, result) = (hash("plan"), hash("result"));
    let proof = log.commitment(plan, 1).expect("commitment");
    log.result((plan, &proof), result, 1).expect("result");

    // Say the first proof was lost. A new one only shows that the plan was logged by now.
    let new_proof = log.commitment(plan, 1).expect("commitment");
    let refused = log.result((plan, &new_proof), result, 1);
    assert_eq!(refused, Err(VerifyError::ResultNotLater.into()));
}

#[test]
fn a_proof_from_a_damaged_tile_is_not_handed_out() {
    let dir = temp_dir();
    let mut witness = new_witness(7);
    let policy = policy(&[&witness]);
    let mut log = open(&dir, &policy, vec![&mut witness]).expect("open");
    log.commitment(hash("a"), 1).expect("commitment");
    log.commitment(hash("b"), 1).expect("commitment");

    let tile = dir.path().join("log/public/tile/0/000.p/2");
    let mut hashes = fs::read(&tile).expect("tile");
    hashes[32] ^= 1;
    fs::write(&tile, hashes).expect("write");
    let refused = log.commitment(hash("a"), 1);
    assert!(
        matches!(refused, Err(PublishError::Store(StoreError::Corruption(_)))),
        "{refused:?}"
    );
}

/// A witness that can be out of reach.
struct Unreliable<'a> {
    witness: LocalWitness,
    is_down: &'a Cell<bool>,
}

impl Witness for Unreliable<'_> {
    fn key(&self) -> &VerifierKey {
        self.witness.key()
    }

    fn add_checkpoint(
        &mut self,
        old_size: u64,
        proof: &[Hash32],
        checkpoint: &[u8],
    ) -> Result<Vec<u8>, WitnessError> {
        if self.is_down.get() {
            return Err(WitnessError::Unavailable("down".to_string()));
        }
        self.witness.add_checkpoint(old_size, proof, checkpoint)
    }
}

#[test]
fn trying_again_after_a_witness_was_down_adds_no_second_entry() {
    let dir = temp_dir();
    let (always_up, sometimes_down) = (Cell::new(false), Cell::new(false));
    let (first, second) = (new_witness(7), new_witness(8));
    let policy = policy(&[&first, &second]);
    let witnesses = vec![
        Unreliable {
            witness: first,
            is_down: &always_up,
        },
        Unreliable {
            witness: second,
            is_down: &sometimes_down,
        },
    ];
    let mut log = open(&dir, &policy, witnesses).expect("open");
    log.commitment(hash("a"), 1).expect("both sign");

    // The second witness misses two entries, so the two no longer agree on the last tree.
    sometimes_down.set(true);
    for (document, size) in [("b", 2), ("c", 3), ("c", 3)] {
        let failed = log.commitment(hash(document), 1);
        assert!(
            matches!(failed, Err(PublishError::Witness { .. })),
            "{failed:?}"
        );
        assert_eq!(log.tree_size(), size);
    }
    sometimes_down.set(false);
    for (document, index) in [("c", 2), ("b", 1), ("a", 0)] {
        let proof = log.commitment(hash(document), 1).expect("both sign");
        let shown = proof.verify(&policy, &commitment_entry(hash(document)));
        assert_eq!(
            shown.map(|logged| (logged.index, logged.tree_size)),
            Ok((index, 3))
        );
    }
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir(to).expect("create");
    for entry in fs::read_dir(from).expect("list") {
        let entry = entry.expect("entry");
        let to = to.join(entry.file_name());
        if entry.file_type().expect("type").is_dir() {
            copy_dir(&entry.path(), &to);
        } else {
            fs::copy(entry.path(), to).expect("copy");
        }
    }
}

#[test]
fn an_old_copy_of_the_log_is_refused_and_left_alone() {
    let (dir, backup) = (temp_dir(), temp_dir());
    let mut witness = new_witness(7);
    let policy = policy(&[&witness]);
    let mut log = open(&dir, &policy, vec![&mut witness]).expect("open");
    log.commitment(hash("a"), 1).expect("commitment");
    copy_dir(&dir.path().join("log"), &backup.path().join("log"));
    log.commitment(hash("b"), 1).expect("commitment");
    drop(log);

    let checkpoint = fs::read(backup.path().join(CHECKPOINT)).expect("checkpoint");
    let old_copy = |here| PublishError::OldCopy {
        witness: "witness.example/7".to_string(),
        seen: 2,
        here,
    };
    let refused = open(&backup, &policy, vec![&mut witness]).err();
    assert_eq!(refused, Some(old_copy(1)));
    assert_eq!(
        fs::read(backup.path().join(CHECKPOINT)).ok(),
        Some(checkpoint)
    );

    // The same if the log was lost altogether, and only the key is left.
    let refused = open(&temp_dir(), &policy, vec![&mut witness]).err();
    assert_eq!(refused, Some(old_copy(0)));
}

#[test]
fn a_clock_that_runs_ahead_adds_nothing_to_the_log() {
    let dir = temp_dir();
    let mut witness = new_witness(7);
    witness.clock = || 10_000;
    let policy = policy(&[&witness]);
    let log = dir.path().join("log");
    let mut publish = |document, now| {
        Publisher::open(&log, log_key(), policy.clone(), vec![&mut witness], now)
            .and_then(|mut log| log.commitment(hash(document), now))
            .map(|proof| proof.index)
    };
    assert_eq!(publish("a", 10_000), Ok(0));
    let ahead = 60 * 60 + 1;
    assert_eq!(
        publish("b", 10_000 + ahead),
        Err(PublishError::FastClock { ahead })
    );
    // Had it been added, the log would refuse this earlier time.
    assert_eq!(publish("b", 10_000), Ok(1));
}

#[test]
fn a_rewritten_log_is_refused_by_the_witness() {
    let (dir, forged) = (temp_dir(), temp_dir());
    let mut witness = new_witness(7);
    let policy = policy(&[&witness]);
    let mut log = open(&dir, &policy, vec![&mut witness]).expect("open");
    log.commitment(hash("plan"), 1).expect("commitment");
    drop(log);

    // The publisher has the real key, so it can sign any tree. This one starts with another plan.
    let forge = |documents: &[&str]| {
        let root = forged.path().join("log");
        let mut store = LogStore::open(
            RealFs::open_or_create(&root).expect("folder"),
            Sha256Oracle,
            RealSignatureOracle,
            log_key(),
            root.to_str().expect("UTF-8"),
            ORIGIN.to_vec(),
            1,
        )
        .expect("open");
        let entries: Vec<_> = documents
            .iter()
            .map(|d| commitment_entry(hash(d)))
            .collect();
        store.append_batch(&entries, 1).expect("append");
    };
    for (documents, why) in [
        (["better plan"], "RootMismatchAtEqualSize"),
        (["more"], "InvalidConsistencyProof"),
    ] {
        forge(&documents);
        match open(&forged, &policy, vec![&mut witness]).err() {
            Some(PublishError::Witness {
                error: WitnessError::Refused(msg),
                ..
            }) => {
                assert!(msg.contains(why), "{msg}");
            }
            other => panic!("{other:?}"),
        }
    }
}

/// A witness whose replies are changed on the way.
struct Rewritten(LocalWitness, fn(Vec<u8>) -> Vec<u8>);

impl Witness for Rewritten {
    fn key(&self) -> &VerifierKey {
        self.0.key()
    }

    fn add_checkpoint(
        &mut self,
        old_size: u64,
        proof: &[Hash32],
        checkpoint: &[u8],
    ) -> Result<Vec<u8>, WitnessError> {
        self.0
            .add_checkpoint(old_size, proof, checkpoint)
            .map(self.1)
    }
}

#[test]
fn only_the_signature_of_the_witness_itself_is_kept() {
    let publish = |rewrite| {
        let witness = new_witness(7);
        let policy = policy(&[&witness]);
        open(&temp_dir(), &policy, vec![Rewritten(witness, rewrite)])
            .and_then(|mut log| log.commitment(hash("plan"), 1))
            .map(|proof| proof.to_bytes())
    };
    let plain = publish(|reply| reply).expect("valid");
    let noisy = publish(|reply| {
        let stranger = "\u{2014} stranger.example AAAAAAAA\n\n".as_bytes();
        [stranger, &reply, &reply, b"not a signature"].concat()
    });
    assert_eq!(noisy.map(|proof| proof.len()), Ok(plain.len()));

    for rewrite in [
        |_| Vec::new(),
        |mut reply: Vec<u8>| {
            let middle = reply.len() / 2;
            reply[middle] = if reply[middle] == b'A' { b'B' } else { b'A' };
            reply
        },
    ] {
        let refused = publish(rewrite);
        assert!(
            matches!(refused, Err(PublishError::Witness { .. })),
            "{refused:?}"
        );
    }
}

#[test]
fn a_witness_that_nobody_asked_is_missed_at_once() {
    let (first, second) = (new_witness(7), new_witness(8));
    let policy = policy(&[&first, &second]);
    let refused = open(&temp_dir(), &policy, vec![first]).err();
    let missing = VerifyError::Checkpoint(NoteError::RequiredKeyMissing);
    assert_eq!(refused, Some(missing.into()));
}

#[test]
fn a_key_that_the_policy_does_not_name_signs_nothing() {
    let dir = temp_dir();
    let witness = new_witness(7);
    let policy = policy(&[&witness]);
    let other = LogKey::from_seeds(ORIGIN, &[[1; 32], [3; 32]]).expect("key");
    let log = dir.path().join("log");
    let refused = Publisher::open(&log, other, policy, vec![witness], 1).err();
    assert_eq!(refused, Some(PublishError::WrongKey));
    assert!(!log.exists());
}
