//! A lab logs a prediction, then the result. The prediction was wrong, so the lab tries to cheat.
//!
//! ```text
//! cargo run --example demo
//! ```
//!
//! The keys are fixed and the witness runs in this process, so that the demo needs no setup and no
//! network. The rest is real: the signatures, the log on disk, and every check.

use std::error::Error;
use std::path::Path;
use std::{fs, io};

use tlog_core::spec::Hash32;
use tlog_crypto::{format_vkey, MlDsa44Key, Sha256Oracle};
use tlog_publish::{unix_time, LocalWitness, LogKey, PublishError, Publisher, Witness};
use tlog_store::CheckpointSigner;
use verify_proof::{commitment_entry, leaf_hash, result_entry, verify_result, Policy};

const LAB: &[u8] = b"lab.example/predictions";

const PREDICTION: &str = "Model 7 will score above 70%.";
const RESULT: &str = "Model 7 scored 61%.";
const BETTER_RESULT: &str = "Model 7 scored 74%.";
const LATE_PREDICTION: &str = "Model 7 will score about 60%.";

fn main() -> Result<(), Box<dyn Error>> {
    let dir = tempfile::tempdir()?;
    let [log_dir, backup, new_log] = ["log", "backup", "new-log"].map(|d| dir.path().join(d));

    // The lab has the secret key. Readers have a policy: the public keys of the lab and the witness.
    let mut witness = new_witness("witness.example", 3);
    let policy = policy_for(&witness)?;

    println!("A lab logs a prediction, and then the result. The log holds only their hashes.\n");
    println!("  1. \"{PREDICTION}\"");
    let prediction = hash(PREDICTION);
    let mut log = open(&log_dir, &policy, &mut witness)?;
    let prediction_proof = log.commitment(prediction, unix_time())?;
    copy_dir(&log_dir, &backup)?;

    println!("  2. \"{RESULT}\"\n");
    let result = hash(RESULT);
    let result_proof = log.result((prediction, &prediction_proof), result, unix_time())?;
    drop(log);

    // A reader needs the two documents, their proofs and the policy, and no network.
    let (before, after) = verify_result(
        &policy,
        (prediction, &prediction_proof),
        (result, &result_proof),
    )?;
    println!("A reader checks the proofs offline. The witness signed for the prediction when the log had");
    println!(
        "{} entry. The result came later, as entry {}.\n",
        before.tree_size,
        after.index + 1
    );

    println!("Now the lab wants to look better. It still has its secret key.\n");

    must_fail(
        &format!("Show \"{BETTER_RESULT}\" with the old proof."),
        verify_result(
            &policy,
            (prediction, &prediction_proof),
            (hash(BETTER_RESULT), &result_proof),
        ),
    );

    // Nothing stops the lab from signing another log. It can even run a witness of its own for that.
    let mut own_witness = new_witness("lab.example/witness", 4);
    let mut log = open(&new_log, &policy_for(&own_witness)?, &mut own_witness)?;
    let own_proof = log.commitment(prediction, unix_time())?;
    log.result((prediction, &own_proof), hash(BETTER_RESULT), unix_time())?;
    drop(log);
    must_fail(
        "Write a new log with the better result, and ask the witness to sign that.",
        open(&new_log, &policy, &mut witness),
    );

    must_fail(
        "Restore a backup from before the result, and go on from there.",
        open(&backup, &policy, &mut witness),
    );

    // The log takes any entry in any order. The order is what gives this one away.
    let late = hash(LATE_PREDICTION);
    let late_result = result_entry(result, leaf_hash(&commitment_entry(late))?);
    let mut log = open(&log_dir, &policy, &mut witness)?;
    let late_result_proof = log.publish(&late_result, unix_time())?;
    let late_proof = log.commitment(late, unix_time())?;
    must_fail(
        &format!("Log \"{LATE_PREDICTION}\" now, and say it came first."),
        verify_result(&policy, (late, &late_proof), (result, &late_result_proof)),
    );

    println!("What a valid proof does not show:");
    println!(
        "  - That the lab did not know the result earlier. A log shows the order of publishing."
    );
    println!(
        "  - That there was only one prediction. The log has them all, but a proof is about one."
    );
    Ok(())
}

fn hash(document: &str) -> Hash32 {
    Sha256Oracle::digest(document.as_bytes())
}

fn must_fail<T, E: Error>(cheat: &str, outcome: Result<T, E>) {
    match outcome {
        Ok(_) => panic!("this must not work: {cheat}"),
        Err(why) => println!("  {cheat}\n    Refused: {why}.\n"),
    }
}

fn lab_key() -> LogKey {
    LogKey::from_seeds(LAB, &[[1; 32], [2; 32]]).expect("valid name")
}

fn new_witness(name: &str, seed: u8) -> LocalWitness {
    let key = MlDsa44Key::from_seed(name.into(), &[seed; 32]).expect("valid name");
    LocalWitness::new(key, LAB, lab_key().required_vkeys())
}

fn policy_for(witness: &LocalWitness) -> Result<Policy, Box<dyn Error>> {
    let (log, witness) = (lab_key().policy_lines(), format_vkey(witness.key()));
    let file = format!("{log}witness w {witness}\nquorum w\n");
    Ok(Policy::parse(file.as_bytes())?)
}

fn open<'a>(
    dir: &Path,
    policy: &Policy,
    witness: &'a mut LocalWitness,
) -> Result<Publisher<&'a mut LocalWitness>, PublishError> {
    let now = unix_time();
    Publisher::open(dir, lab_key(), policy.clone(), vec![witness], now)
}

fn copy_dir(from: &Path, to: &Path) -> io::Result<()> {
    fs::create_dir(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let to = to.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_dir(&entry.path(), &to)?;
        } else {
            fs::copy(entry.path(), to)?;
        }
    }
    Ok(())
}
