//! Proof files and the commitment/result check. Each refusal changes one thing in a valid case.

use tlog_core::contract::{HashOracle, MerkleContract, NoteError, ProofError};
use tlog_core::spec::{Hash32, VerifierKey};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{signature_line, Ed25519Key, HybridCheckpointSigner, MlDsa44Key, Sha256Oracle};
use verify_proof::{
    commitment_entry, result_entry, verify_result, Logged, Policy, TlogProof, VerifyError,
};

const ORIGIN: &[u8] = b"example.com/log";
/// The log lies about its own time to show that nobody reads it.
const LOG_TIME: u64 = 1;

fn log_signer() -> HybridCheckpointSigner {
    let ed25519 = Ed25519Key::from_seed(ORIGIN.to_vec(), &[1; 32]).expect("key");
    let ml_dsa = MlDsa44Key::from_seed(ORIGIN.to_vec(), &[2; 32]).expect("key");
    HybridCheckpointSigner::new(Some(ed25519), ml_dsa).expect("signer")
}

fn witness(seed: u8) -> MlDsa44Key {
    let name = format!("witness.example/{seed}").into_bytes();
    MlDsa44Key::from_seed(name, &[seed; 32]).expect("key")
}

fn policy(witnesses: &[u8]) -> Policy {
    let witness_keys = witnesses
        .iter()
        .map(|&seed| witness(seed).verifier_key().clone())
        .collect();
    Policy::new(ORIGIN, log_signer().verifier_keys(), witness_keys).expect("policy")
}

fn leaf(entry: &[u8]) -> Hash32 {
    VerifiedTlogCore::leaf_hash(&Sha256Oracle, entry).expect("small entry")
}

fn node(left: Hash32, right: Hash32) -> Hash32 {
    Sha256Oracle.sha256(&[&[1][..], &left.0, &right.0].concat())
}

/// `MTH` and `PATH` of RFC 9162, written straight from the definitions.
fn root(leaves: &[Hash32]) -> Hash32 {
    if leaves.len() == 1 {
        return leaves[0];
    }
    let (left, right) = leaves.split_at(leaves.len().next_power_of_two() / 2);
    node(root(left), root(right))
}

fn path(leaves: &[Hash32], index: usize) -> Vec<Hash32> {
    if leaves.len() == 1 {
        return Vec::new();
    }
    let (left, right) = leaves.split_at(leaves.len().next_power_of_two() / 2);
    let (mut inner, sibling) = if index < left.len() {
        (path(left, index), root(right))
    } else {
        (path(right, index - left.len()), root(left))
    };
    inner.push(sibling);
    inner
}

/// A proof for `entries[index]` in the tree of all `entries`, signed by the log and `witnesses`.
fn prove(entries: &[Vec<u8>], index: usize, witnesses: &[(u8, u64)]) -> TlogProof {
    let leaves: Vec<Hash32> = entries.iter().map(|entry| leaf(entry)).collect();
    let (size, root) = (leaves.len() as u64, root(&leaves));
    let mut checkpoint = log_signer()
        .sign_checkpoint(ORIGIN, size, root, LOG_TIME)
        .expect("sign");
    for &(seed, time) in witnesses {
        let key = witness(seed);
        let cosignature = key
            .sign_checkpoint_cosig(ORIGIN, size, root, time)
            .expect("cosign");
        checkpoint.extend(signature_line(key.verifier_key(), &cosignature));
    }
    TlogProof {
        index: index as u64,
        inclusion: path(&leaves, index),
        checkpoint,
    }
}

/// A log of a plan, someone else's entry, and the plan's result.
struct Case {
    plan: Hash32,
    result: Hash32,
    entries: Vec<Vec<u8>>,
}

impl Case {
    fn new() -> Self {
        let plan = Sha256Oracle::digest(b"plan");
        let result = Sha256Oracle::digest(b"result");
        let commitment = commitment_entry(plan);
        let entries = vec![
            commitment.clone(),
            b"unrelated".to_vec(),
            result_entry(result, leaf(&commitment)),
        ];
        Self {
            plan,
            result,
            entries,
        }
    }

    /// The plan in the tree of the first `size` entries, witnessed at time 100.
    fn plan_proof(&self, size: usize) -> TlogProof {
        prove(&self.entries[..size], 0, &[(7, 100)])
    }

    fn result_proof(&self) -> TlogProof {
        prove(&self.entries, 2, &[(7, 200)])
    }
}

fn remove(from: &[u8], part: &[u8]) -> Vec<u8> {
    let start = from
        .windows(part.len())
        .position(|window| window == part)
        .expect("part of it");
    [&from[..start], &from[start + part.len()..]].concat()
}

#[test]
fn a_valid_result_shows_both_positions_and_the_witness_times() {
    let case = Case::new();
    let shown = verify_result(
        &policy(&[7]),
        (case.plan, &case.plan_proof(1)),
        (case.result, &case.result_proof()),
    );
    let before = Logged {
        leaf_hash: leaf(&case.entries[0]),
        index: 0,
        tree_size: 1,
        witnessed_at: 100,
    };
    let after = Logged {
        leaf_hash: leaf(&case.entries[2]),
        index: 2,
        tree_size: 3,
        witnessed_at: 200,
    };
    assert_eq!(shown, Ok((before, after)));
}

#[test]
fn a_result_is_refused_unless_it_came_after_that_very_commitment() {
    let case = Case::new();
    let policy = policy(&[7]);
    let check = |plan: Hash32, plan_proof: &TlogProof, result: Hash32| {
        verify_result(&policy, (plan, plan_proof), (result, &case.result_proof())).map(|_| ())
    };
    let other = Sha256Oracle::digest(b"another document");
    let not_in_tree = Err(VerifyError::NotInTree(ProofError::RootMismatch));

    // The result is entry 2, so a tree of 2 did not have it yet and a tree of 3 did.
    assert_eq!(check(case.plan, &case.plan_proof(2), case.result), Ok(()));
    assert_eq!(
        check(case.plan, &case.plan_proof(3), case.result),
        Err(VerifyError::ResultNotLater)
    );
    // Another result, or a result for another plan that was logged just as properly.
    assert_eq!(check(case.plan, &case.plan_proof(1), other), not_in_tree);
    let other_proof = prove(&[commitment_entry(other)], 0, &[(7, 100)]);
    assert_eq!(check(other, &other_proof, case.result), not_in_tree);
}

#[test]
fn a_proof_is_refused_if_any_part_of_it_changes() {
    let case = Case::new();
    let entry = &case.entries[2];
    let good = case.result_proof();
    let refused = |proof: &TlogProof, entry: &[u8]| {
        proof
            .verify(&policy(&[7]), entry)
            .expect_err("must be refused")
    };
    assert!(good.verify(&policy(&[7]), entry).is_ok());

    let not_in_tree = |e: VerifyError| assert!(matches!(e, VerifyError::NotInTree(_)), "{e}");
    not_in_tree(refused(&good, &case.entries[0]));
    let mut moved = good.clone();
    moved.index = 1;
    not_in_tree(refused(&moved, entry));
    let mut shortened = good.clone();
    shortened.inclusion.pop();
    not_in_tree(refused(&shortened, entry));
    let mut altered = good.clone();
    altered.inclusion[0].0[0] ^= 1;
    not_in_tree(refused(&altered, entry));

    // Not witnessed, or witnessed by a stranger.
    let missing = VerifyError::Checkpoint(NoteError::RequiredKeyMissing);
    assert_eq!(refused(&prove(&case.entries, 2, &[]), entry), missing);
    assert_eq!(
        refused(&prove(&case.entries, 2, &[(8, 200)]), entry),
        missing
    );
    // Every signature line counts, including both of the log's own.
    for line in good
        .checkpoint
        .split_inclusive(|&byte| byte == b'\n')
        .skip(4)
    {
        let mut unsigned = good.clone();
        unsigned.checkpoint = remove(&good.checkpoint, line);
        assert_eq!(refused(&unsigned, entry), missing);
    }
    // The witness signed a different tree.
    let mut swapped = good.clone();
    let mark = "\u{2014} witness.example/7".as_bytes();
    let line_start = |note: &[u8]| {
        note.windows(mark.len())
            .position(|window| window == mark)
            .expect("witness line")
    };
    swapped.checkpoint.truncate(line_start(&good.checkpoint));
    let other = case.plan_proof(2).checkpoint;
    swapped.checkpoint.extend(&other[line_start(&other)..]);
    assert_eq!(
        refused(&swapped, entry),
        VerifyError::Checkpoint(NoteError::KnownKeySignatureInvalid)
    );
    // A different log.
    let elsewhere = Policy::new(
        b"example.com/other",
        log_signer().verifier_keys(),
        vec![witness(7).verifier_key().clone()],
    )
    .expect("policy");
    assert_eq!(
        good.verify(&elsewhere, entry),
        Err(VerifyError::Checkpoint(NoteError::OriginMismatch))
    );
}

#[test]
fn with_several_witnesses_all_must_sign_and_the_latest_time_counts() {
    let entry = commitment_entry(Sha256Oracle::digest(b"plan"));
    let proof = prove(
        std::slice::from_ref(&entry),
        0,
        &[(7, 100), (8, 300), (9, 200)],
    );
    let time = |witnesses: &[u8]| {
        proof
            .verify(&policy(witnesses), &entry)
            .map(|logged| logged.witnessed_at)
    };
    assert_eq!(time(&[7]), Ok(100));
    assert_eq!(time(&[7, 8, 9]), Ok(300));
    assert_eq!(
        time(&[7, 10]),
        Err(VerifyError::Checkpoint(NoteError::RequiredKeyMissing))
    );
}

#[test]
fn a_policy_that_proves_nothing_is_refused() {
    let log = log_signer().verifier_keys();
    let [ed25519, ml_dsa] = [log[0].clone(), log[1].clone()];
    let honest = witness(7).verifier_key().clone();
    let renamed = MlDsa44Key::from_seed(b"witness.example/alias".to_vec(), &[7; 32])
        .expect("key")
        .verifier_key()
        .clone();
    let build = |log: &[&VerifierKey], witnesses: &[&VerifierKey]| {
        let owned = |keys: &[&VerifierKey]| keys.iter().map(|&key| key.clone()).collect();
        Policy::new(ORIGIN, owned(log), owned(witnesses)).is_ok()
    };
    assert!(build(&[&ed25519, &ml_dsa], &[&honest]));
    assert!(!build(&[], &[&honest]), "no log");
    assert!(!build(&[&ed25519], &[]), "no witness");
    assert!(!build(&[&ml_dsa], &[&ed25519]), "a witness without a time");
    assert!(!build(&[&ed25519, &ml_dsa], &[&ml_dsa]), "own witness");
    assert!(!build(&[&ed25519], &[&honest, &renamed]), "counted twice");
}

#[test]
fn files_round_trip_and_malformed_ones_are_refused() {
    let proof = Case::new().result_proof();
    let bytes = proof.to_bytes();
    assert_eq!(TlogProof::parse(&bytes), Ok(proof.clone()));

    let text = String::from_utf8(bytes).expect("ASCII and an em dash");
    let edit = |from: &str, to: &str| {
        assert_eq!(text.matches(from).count(), 1, "{from:?}");
        TlogProof::parse(text.replace(from, to).as_bytes())
    };
    // The optional line is allowed, and dropped because nobody signs it.
    assert_eq!(
        edit("index 2\n", "extra aGk=\nindex 2\n"),
        Ok(proof.clone())
    );

    let hash =
        String::from_utf8(tlog_crypto::encode_base64_bytes(&proof.inclusion[0].0)).expect("base64");
    for (from, to) in [
        ("tlog-proof@v1", "tlog-proof@v2"),
        ("index 2\n", ""),
        ("index 2\n", "index 02\n"),
        ("index 2\n", "index -2\n"),
        ("index 2\n", "index 18446744073709551616\n"),
        ("index 2\n", "index 2\r\n"),
        ("index 2\n", "extra !\nindex 2\n"),
        ("index 2\n", "index 2\nextra aGk=\n"),
        (hash.as_str(), "AAAA"),
        (hash.as_str(), &hash[..hash.len() - 1]),
        (hash.as_str(), &format!(" {hash}")),
        (hash.as_str(), &vec![hash.as_str(); 65].join("\n")),
    ] {
        let parsed = edit(from, to);
        assert!(
            matches!(parsed, Err(VerifyError::Malformed(_))),
            "{to:?} gave {parsed:?}"
        );
    }
    // Cut off anywhere before the blank line. A cut later on leaves a shorter checkpoint, which is
    // for the signature check to refuse.
    let blank = text.find("\n\n").expect("blank line") + 1;
    for end in 0..=blank {
        assert!(TlogProof::parse(&text.as_bytes()[..end]).is_err(), "{end}");
    }
}
