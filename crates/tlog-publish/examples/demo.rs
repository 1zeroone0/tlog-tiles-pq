//! A lab logs a prediction, then the result. The prediction was wrong, so the lab tries to cheat.
//!
//! ```text
//! cargo run --example demo
//! ```
//!
//! The lab's log and the witness are set up in `common`.

mod common;

use std::error::Error;
use std::path::Path;
use std::{fs, io};

use common::{hash, must_fail, new_witness, open, policy_for};
use tlog_publish::unix_time;
use verify_proof::{hex, verify_result};

const LAB: &str = "lab.example/predictions";

const PREDICTION: &str = "Model 7 will score above 70%.";
const RESULT: &str = "Model 7 scored 61%.";
const BETTER_RESULT: &str = "Model 7 scored 74%.";
const LATE_PREDICTION: &str = "Model 7 will score about 60%.";

fn main() -> Result<(), Box<dyn Error>> {
    let dir = tempfile::tempdir()?;
    let [log_dir, backup, new_log] = ["log", "backup", "new-log"].map(|d| dir.path().join(d));

    // The lab has the secret key. Readers have a policy: the public keys of the lab and the witness.
    let mut witness = new_witness("witness.example", 3, LAB);
    let policy = policy_for(LAB, &witness);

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
        "{} entry. The result came later, at index {}.\n",
        before.tree_size, after.index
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
    let mut own_witness = new_witness("lab.example/witness", 4, LAB);
    let mut log = open(&new_log, &policy_for(LAB, &own_witness), &mut own_witness)?;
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

    // This one works. The new entries are in the right order, and that is all that a proof shows.
    let late = hash(LATE_PREDICTION);
    let mut log = open(&log_dir, &policy, &mut witness)?;
    let late_proof = log.commitment(late, unix_time())?;
    let again_proof = log.result((late, &late_proof), result, unix_time())?;
    verify_result(&policy, (late, &late_proof), (result, &again_proof))?;
    println!("  Log \"{LATE_PREDICTION}\" now, and then the same result again.");

    // The entries are plain text in the public part of the log.
    let entries = fs::read(log_dir.join("public/tile/entries/000.p/4"))?;
    let entries = String::from_utf8_lossy(&entries);
    println!(
        "    Accepted. Only the whole log shows that it holds this result {} times, and that a",
        entries.matches(&hex(result)).count()
    );
    println!("    prediction that failed came first.\n");

    println!(
        "A proof shows the order of two entries. It does not show that the result was new, or"
    );
    println!("that there was only one prediction.");
    Ok(())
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
