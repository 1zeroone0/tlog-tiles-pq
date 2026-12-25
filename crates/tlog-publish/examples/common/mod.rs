//! What the examples share. The keys are fixed and the witness runs in this process, so that they
//! need no setup and no network. The rest is real: the signatures, the log on disk, and every check.

use std::fmt::Display;
use std::path::Path;

use tlog_core::spec::Hash32;
use tlog_crypto::{format_vkey, MlDsa44Key, Sha256Oracle};
use tlog_publish::{unix_time, LocalWitness, LogKey, PublishError, Publisher, Witness};
use tlog_store::CheckpointSigner;
use verify_proof::Policy;

pub fn hash(document: &str) -> Hash32 {
    Sha256Oracle::digest(document.as_bytes())
}

fn log_key(origin: &[u8]) -> LogKey {
    LogKey::from_seeds(origin, &[[1; 32], [2; 32]]).expect("valid name")
}

/// A witness that follows the log `origin`, and has seen nothing of it yet.
pub fn new_witness(name: &str, seed: u8, origin: &str) -> LocalWitness {
    let key = MlDsa44Key::from_seed(name.into(), &[seed; 32]).expect("valid name");
    let origin = origin.as_bytes();
    LocalWitness::new(key, origin, log_key(origin).required_vkeys())
}

/// What readers get once, and trust from then on: the public keys of the log and of its witness.
pub fn policy_for(origin: &str, witness: &LocalWitness) -> Policy {
    let log = log_key(origin.as_bytes()).policy_lines();
    let witness = format_vkey(witness.key());
    let file = format!("{log}witness w {witness}\nquorum w\n");
    Policy::parse(file.as_bytes()).expect("valid policy")
}

/// Opens the log in `dir`, or starts one, with the secret key that belongs to the policy.
pub fn open<'a>(
    dir: &Path,
    policy: &Policy,
    witness: &'a mut LocalWitness,
) -> Result<Publisher<&'a mut LocalWitness>, PublishError> {
    let key = log_key(policy.origin());
    Publisher::open(dir, key, policy.clone(), vec![witness], unix_time())
}

/// Prints why a cheat was refused.
///
/// # Panics
///
/// If it was not.
pub fn must_fail<T, E: Display>(cheat: &str, outcome: Result<T, E>) {
    match outcome {
        Ok(_) => panic!("this must not work: {cheat}"),
        Err(why) => println!("  {cheat}\n    Refused: {why}.\n"),
    }
}
