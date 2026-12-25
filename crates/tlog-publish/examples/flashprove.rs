//! Gives FlashProve what it asks its clients to bring: commitments that are the same for everyone.
//!
//! ```text
//! cargo run --example flashprove                    # the log alone, on any machine
//! cargo run --example flashprove -- <checkout>      # and FlashProve's verifier, on Linux
//! ```
//!
//! With [FlashProve](https://github.com/anthropics/FlashProve), whoever serves a language model can
//! show that a group of replies lies near the choices of a model whose weights were fixed ahead. That
//! is only worth something if the client has the right commitments to these weights. Its client guide
//! says to take them "from a voucher, not from the provider, ahead and the same as all clients", and
//! adds: "Whoever gives you these can make any yes."
//!
//! Here the provider logs them, and may then hand them out itself:
//!
//! - *The same as all clients.* Each model has a log of its own, and a client accepts only its first
//!   entry. A witness signs no second log of the same name, so there is only one first entry. All
//!   clients that ask for this name and trust this witness get the same commitments.
//! - *Ahead.* The witness signs the time. A client that sends its request later knows that the
//!   commitments came first. This example cannot show that, because the reply that FlashProve stores
//!   is older than this log.
//!
//! The log does not say that the commitments are *good*: which model they are of, or that the verifier
//! key is not a false one, which would accept anything. That still takes a voucher. But one public
//! statement is enough for everybody, since everybody has the same commitments.

mod common;

use std::env;
use std::error::Error;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use common::{hash, must_fail, new_witness, open, policy_for};
use tlog_publish::unix_time;
use verify_proof::{commitment_entry, Policy, TlogProof};

/// One log for each model.
const MODEL: &str = "provider.example/toy-model";

/// The commitments of the example that FlashProve 0.20.0 stores in `examples/stored`: its file `ids`,
/// and the digest of the verifier key, which `client/kits.txt` lists. The key says what is proved.
const COMMITMENTS: &str = r#"{"model": "47f8ddcd5d4fec83fe0179cac82f5b2f11efdd228891264f368da990545f861a", "safeguards": "3d3489d9c9d811a946958b486e235e842deb5dae80543efbe34fc07633135634", "vk": "e1cc316e2f3bf59ed2d7d1f617f8a2ff2c6f917156bbe2f7b6e7832031e8bf9e"}
"#;

fn main() -> Result<(), Box<dyn Error>> {
    let checkout = env::args_os().nth(1);
    let dir = tempfile::tempdir()?;
    let [log_dir, second_log] = ["log", "second-log"].map(|d| dir.path().join(d));
    let mut witness = new_witness("witness.example", 3, MODEL);
    let policy = policy_for(MODEL, &witness);

    println!("A provider logs the commitments of a model, before it takes any requests.\n");
    let mut log = open(&log_dir, &policy, &mut witness)?;
    let proof = log.commitment(hash(COMMITMENTS), unix_time())?;
    drop(log);

    accept(&policy, COMMITMENTS, &proof)?;
    println!("A client gets the commitments and a proof from the provider, and checks the proof.");
    println!("They are the first entry of the log, so every other client has the same.\n");
    match checkout {
        Some(checkout) => run_flashprove(Path::new(&checkout), dir.path())?,
        None => println!("  SKIPPED: FlashProve's check of a reply, which needs a checkout.\n"),
    }

    // A real provider would commit to other weights, and FlashProve would accept their replies under
    // these commitments. It has no way to know that other clients were given different ones.
    println!("Now the provider gives one client other commitments, those of a cheaper model.\n");
    let cheaper = COMMITMENTS.replace("47f8ddcd", "00000000");

    must_fail(
        "Hand them out with the old proof.",
        accept(&policy, &cheaper, &proof),
    );

    let mut own_witness = new_witness("provider.example/witness", 4, MODEL);
    let own_policy = policy_for(MODEL, &own_witness);
    open(&second_log, &own_policy, &mut own_witness)?.commitment(hash(&cheaper), unix_time())?;
    must_fail(
        "Start a second log of the same name with them, and ask the witness to sign that.",
        open(&second_log, &policy, &mut witness),
    );

    let mut log = open(&log_dir, &policy, &mut witness)?;
    let cheaper_proof = log.commitment(hash(&cheaper), unix_time())?;
    must_fail(
        "Log them after the first ones, and hand them out with a proof of their own.",
        accept(&policy, &cheaper, &cheaper_proof),
    );

    println!("What this does not show:");
    println!("  - That the commitments are good. Someone must vouch for the model and the key.");
    println!("  - That they came before the reply. The stored one is older than this log.");
    Ok(())
}

/// What a client checks before it uses commitments, no matter who gave them to it.
fn accept(policy: &Policy, commitments: &str, proof: &TlogProof) -> Result<(), Box<dyn Error>> {
    let logged = proof.verify(policy, &commitment_entry(hash(commitments)))?;
    if logged.index != 0 {
        return Err("other commitments came first in this log".into());
    }
    Ok(())
}

/// Has FlashProve check the reply that it stores as an example, under the accepted commitments.
fn run_flashprove(checkout: &Path, dir: &Path) -> Result<(), Box<dyn Error>> {
    if !cfg!(target_os = "linux") {
        return Err("FlashProve's verifier runs on Linux only".into());
    }
    let checkout = checkout.canonicalize()?;
    let stored = checkout.join("examples/stored");
    // The client's own copy, so that these are the bytes that were checked.
    let commitments = dir.join("commitments");
    fs::write(&commitments, COMMITMENTS)?;

    // `check` first builds the verifier, if it has to. If something is missing, it says what.
    let output = Command::new("python3")
        .arg(checkout.join("start.py"))
        .arg("check")
        .arg(stored.join("kit"))
        .arg(&commitments)
        .arg(stored.join("given"))
        .arg("--requests")
        .arg(stored.join("requests"))
        .arg("--toy")
        // So that what it keeps goes away with `dir`.
        .env("TMPDIR", dir)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("XDG_STATE_HOME", dir.join("state"))
        .stderr(Stdio::inherit())
        .output()?;
    let said = String::from_utf8_lossy(&output.stdout);
    let last_line = said.lines().last().unwrap_or("nothing");
    println!("  FlashProve checks a toy model's reply under these commitments, and says:");
    println!("    {last_line}\n");
    if !output.status.success() {
        return Err(format!("FlashProve did not accept the reply ({})", output.status).into());
    }
    Ok(())
}
