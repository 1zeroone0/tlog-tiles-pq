//! Policy files, proof files, and the commitment/result check. Each refusal changes one thing in a
//! valid case.

use std::fs;
use std::path::Path;
use std::process::Command;

use tlog_core::contract::{HashOracle, MerkleContract, NoteError, ProofError};
use tlog_core::spec::Hash32;
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{signature_line, Ed25519Key, HybridCheckpointSigner, MlDsa44Key, Sha256Oracle};
use verify_proof::{
    commitment_entry, proof_path, result_entry, verify_result, Logged, Policy, TlogProof,
    VerifyError,
};

const ORIGIN: &[u8] = b"example.com/log";
/// The log lies about its own time to show that nobody reads it.
const LOG_TIME: u64 = 1;

fn log_signer(origin: &[u8]) -> HybridCheckpointSigner {
    let ed25519 = Ed25519Key::from_seed(origin.to_vec(), &[1; 32]).expect("key");
    let ml_dsa = MlDsa44Key::from_seed(origin.to_vec(), &[2; 32]).expect("key");
    HybridCheckpointSigner::new(Some(ed25519), ml_dsa).expect("signer")
}

fn witness(seed: u8) -> MlDsa44Key {
    let name = format!("witness.example/{seed}").into_bytes();
    MlDsa44Key::from_seed(name, &[seed; 32]).expect("key")
}

/// A policy file that wants both keys of the log and all of `witnesses`.
fn policy_file(origin: &[u8], witnesses: &[u8]) -> String {
    let mut file = String::new();
    for key in log_signer(origin).vkeys() {
        file += &format!("log {key}\n");
    }
    let mut names = String::new();
    for &seed in witnesses {
        file += &format!("witness w{seed} {}\n", witness(seed).vkey());
        names += &format!(" w{seed}");
    }
    file + &format!("group everyone all{names}\nquorum everyone\n")
}

fn policy(witnesses: &[u8]) -> Policy {
    Policy::parse(policy_file(ORIGIN, witnesses).as_bytes()).expect("policy")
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
    let mut checkpoint = log_signer(ORIGIN)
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
    // A different log with the same keys.
    let elsewhere = policy_file(b"example.com/other", &[7]);
    let elsewhere = Policy::parse(elsewhere.as_bytes()).expect("policy");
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
fn policy_files_are_read_strictly() {
    let log = log_signer(ORIGIN).vkeys();
    let alias = MlDsa44Key::from_seed(b"witness.example/alias".to_vec(), &[7; 32]).expect("key");
    let parse = |text: &str| {
        let text = text
            .replace("<ed>", &log[0])
            .replace("<pq>", &log[1])
            .replace("<other log>", &log_signer(b"example.com/other").vkeys()[0])
            .replace("<w7>", &witness(7).vkey())
            .replace("<w8>", &witness(8).vkey())
            .replace("<w7 renamed>", &alias.vkey());
        Policy::parse(text.as_bytes())
    };

    let (w7, w8) = ("witness.example/7", "witness.example/8");
    for (text, names) in [
        ("log <ed>\nlog <pq>\nwitness a <w7>\nquorum a\n", vec![w7]),
        (
            "# note\n\n \tlog\t<ed>  https://l/ \nwitness a <w7>\nquorum a",
            vec![w7],
        ),
        (
            "log <ed>\nwitness a <w7>\nwitness b <w8>\nquorum b\n",
            vec![w8],
        ),
        (
            "log <ed>\nwitness a <w7>\nwitness b <w8>\ngroup g any a\ngroup h 2 g b\nquorum h\n",
            vec![w7, w8],
        ),
    ] {
        let policy = parse(text).unwrap_or_else(|e| panic!("{text}{e}"));
        assert_eq!(policy.origin(), ORIGIN);
        let found = policy.witnesses().iter().map(|w| w.key.key_name.clone());
        assert_eq!(
            found.collect::<Vec<_>>(),
            names.iter().map(|n| n.as_bytes()).collect::<Vec<_>>()
        );
    }
    let policy = parse("log <ed>\nwitness a <w7> https://w/\nquorum a\n").expect("policy");
    assert_eq!(policy.witnesses()[0].url.as_deref(), Some("https://w/"));

    let two = "log <ed>\nwitness a <w7>\nwitness b <w8>\n";
    for (text, why) in [
        ("witness a <w7>\nquorum a\n", "no log line"),
        (
            "log <ed>\nlog <other log>\nwitness a <w7>\nquorum a\n",
            "more than one log",
        ),
        ("log <ed>\nwitness a <w7>\n", "no quorum line"),
        ("log <ed>\nquorum none\n", "nothing shows when"),
        (
            "log <ed>\nquorum a\nwitness a <w7>\n",
            "line 2: unknown quorum",
        ),
        (
            "log <ed>\nwitness a <w7>\nquorum a\nquorum a\n",
            "second quorum",
        ),
        (
            &format!("{two}group g any a b\nquorum g\n"),
            "not every member",
        ),
        (
            &format!("{two}group g 1 a b\nquorum g\n"),
            "not every member",
        ),
        (
            &format!("{two}group g 3 a b\nquorum g\n"),
            "not every member",
        ),
        (&format!("{two}group g 02 a b\nquorum g\n"), "bad threshold"),
        (
            &format!("{two}group g all\nquorum g\n"),
            "not a log, witness",
        ),
        (
            &format!("{two}group g all a a\nquorum g\n"),
            "already in a group",
        ),
        (
            &format!("{two}group g all a c\nquorum g\n"),
            "unknown member",
        ),
        (&format!("{two}group a all b\nquorum a\n"), "name is taken"),
        (
            "log <ed>\nwitness none <w7>\nquorum none\n",
            "line 2: this name is taken",
        ),
        ("log <ed> https://l/ more\n", "not a log, witness"),
        ("LOG <ed>\n", "not a log, witness"),
        ("log <ed>\r\n", "control character"),
        ("log nonsense\n", "line 1: bad key"),
        // Keys that would make "witnessed" mean less than it says.
        ("log <pq>\nwitness a <ed>\nquorum a\n", "must be ML-DSA-44"),
        ("log <pq>\nwitness a <pq>\nquorum a\n", "listed twice"),
        (
            "log <ed>\nlog <pq>\nlog <ed>\nwitness a <w7>\nquorum a\n",
            "listed twice",
        ),
        (
            "log <ed>\nwitness a <w7>\nwitness b <w7 renamed>\ngroup g all a b\nquorum g\n",
            "listed twice",
        ),
        (
            "log <ed>\nwitness a <w7>\nwitness b <w7 renamed>\nquorum a\n",
            "listed twice",
        ),
    ] {
        match parse(text) {
            Err(VerifyError::Policy(msg)) => assert!(msg.contains(why), "{text}gave: {msg}"),
            other => panic!("{text}gave {other:?}"),
        }
    }
}

/// Runs the command line that a reader would type. Returns its exit code and what it printed.
fn verify_proof(dir: &Path, args: &str) -> (Option<i32>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_verify-proof"))
        .current_dir(dir)
        .args(args.split(' '))
        .output()
        .expect("run verify-proof");
    let text = [output.stdout, output.stderr].concat();
    (output.status.code(), String::from_utf8(text).expect("text"))
}

#[test]
fn a_reader_checks_files_from_the_command_line() {
    let dir = tempfile::tempdir().expect("temp dir");
    let write = |name: &str, data: &[u8]| fs::write(dir.path().join(name), data).expect("write");
    let case = Case::new();
    write("policy", policy_file(ORIGIN, &[7]).as_bytes());
    for (name, proof) in [
        ("plan", case.plan_proof(1)),
        ("result", case.result_proof()),
    ] {
        write(name, name.as_bytes());
        let proof_file = proof_path(&dir.path().join(name));
        fs::write(proof_file, proof.to_bytes()).expect("write");
    }

    let commitment = "commitment --policy policy --commitment plan";
    let result = "result --policy policy --commitment plan --result result";
    assert_eq!(
        verify_proof(dir.path(), commitment),
        (
            Some(0),
            "OK commitment index=0 tree_size=1 witnessed_at=100\n".into()
        )
    );
    assert_eq!(
        verify_proof(dir.path(), result),
        (
            Some(0),
            "OK result index=2 tree_size=3 witnessed_at=200 commitment_index=0 commitment_witnessed_at=100\n"
                .into()
        )
    );

    let refused = |args: &str, why: &str| {
        let (code, text) = verify_proof(dir.path(), args);
        assert!(
            code == Some(1) && text.contains(why),
            "{args} gave {code:?}: {text}"
        );
    };
    write("result", b"better result");
    refused(
        result,
        "result 'result': the document is not in the signed tree",
    );
    write("plan", b"better plan");
    refused(
        result,
        "commitment 'plan': the document is not in the signed tree",
    );
    refused(
        commitment,
        "commitment 'plan': the document is not in the signed tree",
    );
    fs::remove_file(dir.path().join("plan.tlog-proof")).expect("remove");
    refused(commitment, "failed to read 'plan.tlog-proof'");
    refused(
        "commitment --policy missing --commitment plan",
        "failed to read 'missing'",
    );
    // `for f in *` can meet a file with this name. That is no request for help, which exits with 0.
    for name in ["-h", "--help"] {
        let args = format!("commitment --policy policy --commitment {name}");
        refused(&args, &format!("failed to read '{name}'"));
    }
    // Nor can a name write a line of its own on the terminal.
    let args = "commitment --policy policy --commitment x\u{1b}[2K\rOK";
    let (code, text) = verify_proof(dir.path(), args);
    assert!(code == Some(2) && !text.contains('\u{1b}'), "{text}");
}

#[test]
fn an_answer_that_cannot_be_printed_is_an_error() {
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    let status = Command::new(env!("CARGO_BIN_EXE_verify-proof"))
        .arg("--help")
        .stdout(writer)
        .status();
    assert_eq!(status.expect("run verify-proof").code(), Some(1));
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
