//! Standalone offline verifier CLI for C2SP `tlog-tiles` + ML-DSA-44 (`0x06`) proofs.
//!
//! Exit codes:
//! - `0`: Verification succeeded (or `--help` printed).
//! - `1`: Cryptographic, policy, proof, or I/O verification failed.
//! - `2`: Invalid CLI arguments or usage error.

use std::env;
use std::ffi::OsString;
use std::fmt;
use std::fs::File;
use std::path::Path;
use std::process::ExitCode;

use tlog_core::contract::{MerkleContract, PolicyAndWitnessContract};
use tlog_core::spec::{Hash32, VerifiedCheckpoint, VerifierKey, MAX_ENTRY_BYTES, MAX_NOTE_BYTES};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{RealSignatureOracle, Sha256Oracle};
use tlog_store::{
    audit_log_dir, build_consistency_proof_from_tiles, build_inclusion_proof_from_tiles,
    read_at_most, RealFs,
};
use verify_proof::{
    commitment_entry, hex, proof_path, verify_result, Policy, TlogProof, MAX_PROOF_FILE_BYTES,
};

const USAGE: &str = "\
Usage:
  verify-proof checkpoint  --origin <origin> --vkey <vkey>... --checkpoint <file>
  verify-proof inclusion   --origin <origin> --vkey <vkey>... --checkpoint <file> --tiles <dir> --index <u64> --entry <file>
  verify-proof consistency --origin <origin> --vkey <vkey>... --old <checkpoint> --new <checkpoint> --tiles <dir>
  verify-proof audit-dir   --origin <origin> --vkey <vkey>... --log-dir <dir>
  verify-proof commitment  --origin <origin> --vkey <vkey>... --witness <vkey>... --commitment <file>
  verify-proof result      --origin <origin> --vkey <vkey>... --witness <vkey>... --commitment <file> --result <file>
  verify-proof --help | -h

Notes:
  --vkey and --witness may be repeated. Every key given must have signed.
  commitment and result read the proof of each document from <file>.tlog-proof.
  Exit 0 = verified, 1 = verification/I/O error, 2 = CLI usage error.";

enum CliError {
    Usage(String),
    Verify(String),
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(msg) | Self::Verify(msg) => f.write_str(msg),
        }
    }
}

fn main() -> ExitCode {
    let args: Result<Vec<String>, OsString> =
        env::args_os().skip(1).map(OsString::into_string).collect();
    let result = match args {
        Ok(args) => run(&args),
        Err(_) => Err(CliError::Usage(
            "command-line arguments must be valid UTF-8".to_string(),
        )),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(CliError::Usage(msg)) => {
            eprintln!("error: {msg}\n\n{USAGE}");
            ExitCode::from(2)
        }
        Err(CliError::Verify(msg)) => {
            eprintln!("verification failed: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), CliError> {
    let Some((command, rest)) = args.split_first() else {
        return Err(CliError::Usage("missing subcommand".to_string()));
    };
    if command == "help" || args.iter().any(|arg| arg == "-h" || arg == "--help") {
        println!("{USAGE}");
        return Ok(());
    }
    match command.as_str() {
        "checkpoint" => cmd_checkpoint(rest),
        "inclusion" => cmd_inclusion(rest),
        "consistency" => cmd_consistency(rest),
        "audit-dir" => cmd_audit_dir(rest),
        "commitment" => cmd_commitment(rest),
        "result" => cmd_result(rest),
        other => Err(CliError::Usage(format!("unknown subcommand '{other}'"))),
    }
}

/// The `--flag value` and `--flag=value` arguments of one subcommand.
struct Flags(Vec<(String, String)>);

impl Flags {
    fn parse(args: &[String], known: &[&str]) -> Result<Self, CliError> {
        let mut found = Vec::new();
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            let (flag, inline) = match arg.split_once('=') {
                Some((flag, value)) => (flag, Some(value.to_string())),
                None => (arg.as_str(), None),
            };
            if !known.contains(&flag) {
                return Err(CliError::Usage(format!("unexpected argument '{arg}'")));
            }
            let value = inline
                .or_else(|| args.next().cloned())
                .ok_or_else(|| CliError::Usage(format!("missing value for {flag}")))?;
            found.push((flag.to_string(), value));
        }
        Ok(Self(found))
    }

    /// Every value of a flag that must appear at least once.
    fn all(&self, flag: &str) -> Result<Vec<&str>, CliError> {
        let values: Vec<&str> = self
            .0
            .iter()
            .filter(|(name, _)| name == flag)
            .map(|(_, value)| value.as_str())
            .collect();
        if values.is_empty() {
            return Err(CliError::Usage(format!("missing required flag {flag}")));
        }
        Ok(values)
    }

    /// The value of a flag that must appear exactly once.
    fn one(&self, flag: &str) -> Result<&str, CliError> {
        match self.all(flag)?[..] {
            [value] => Ok(value),
            _ => Err(CliError::Usage(format!("duplicate flag {flag}"))),
        }
    }
}

fn parse_vkeys(raw_vkeys: &[&str]) -> Result<Vec<VerifierKey>, CliError> {
    let mut out = Vec::with_capacity(raw_vkeys.len());
    for (idx, raw) in raw_vkeys.iter().enumerate() {
        let vk = VerifiedTlogCore::parse_vkey(&Sha256Oracle, raw.as_bytes())
            .map_err(|e| CliError::Verify(format!("invalid --vkey #{}: {e:?}", idx + 1)))?;
        out.push(vk);
    }
    Ok(out)
}

fn read_bytes(path: &str, label: &str, max_len: usize) -> Result<Vec<u8>, CliError> {
    File::open(path)
        .and_then(|file| read_at_most(file, max_len))
        .map_err(|e| CliError::Verify(format!("failed to read {label} '{path}': {e}")))
}

/// Reads a checkpoint and checks its signatures, its origin and, for an empty log, its root.
///
/// At any other size the root is checked by the inclusion or consistency proof that uses it. An
/// empty log has no such proof, so its one valid root, `SHA-256("")`, is checked here.
fn load_checkpoint(
    path: &str,
    label: &str,
    origin: &str,
    vkeys: &[VerifierKey],
) -> Result<VerifiedCheckpoint<Sha256Oracle, RealSignatureOracle>, CliError> {
    let bytes = read_bytes(path, label, MAX_NOTE_BYTES)?;
    let verified = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &RealSignatureOracle,
        &bytes,
        origin.as_bytes(),
        vkeys,
    )
    .map_err(|e| CliError::Verify(format!("{label} verification failed: {e:?}")))?;
    if verified.tree_size() == 0 && verified.root_hash() != Sha256Oracle::digest(&[]) {
        return Err(CliError::Verify(format!(
            "{label} is for an empty log, but its root is not SHA-256(\"\")"
        )));
    }
    Ok(verified)
}

fn resolve_tiles_dir(tiles_dir: &str) -> Result<String, CliError> {
    let base = Path::new(tiles_dir);
    if base.join("tile").is_dir() {
        return Ok(tiles_dir.to_string());
    }
    let public_dir = base.join("public");
    if public_dir.join("tile").is_dir() {
        return public_dir
            .to_str()
            .map(str::to_owned)
            .ok_or_else(|| CliError::Verify(format!("non-UTF-8 path under '{tiles_dir}'")));
    }
    Ok(tiles_dir.to_string())
}

fn resolve_public_dir(log_dir: &str) -> Result<String, CliError> {
    let base = Path::new(log_dir);
    let public_cp = base.join("public").join("checkpoint");
    if public_cp.is_file() {
        let public_dir = base.join("public");
        return public_dir
            .to_str()
            .map(str::to_owned)
            .ok_or_else(|| CliError::Verify(format!("non-UTF-8 path under '{log_dir}'")));
    }
    let direct_cp = base.join("checkpoint");
    if direct_cp.is_file() {
        return Ok(log_dir.to_string());
    }
    Err(CliError::Verify(format!(
        "no checkpoint found at '{}' or '{}'",
        public_cp.display(),
        direct_cp.display()
    )))
}

fn cmd_checkpoint(args: &[String]) -> Result<(), CliError> {
    let flags = Flags::parse(args, &["--origin", "--vkey", "--checkpoint"])?;
    let (origin, vkeys) = (flags.one("--origin")?, flags.all("--vkey")?);
    let checkpoint = flags.one("--checkpoint")?;

    let vkeys = parse_vkeys(&vkeys)?;
    let verified = load_checkpoint(checkpoint, "checkpoint", origin, &vkeys)?;

    let origin = String::from_utf8_lossy(verified.origin());
    let root_hex = hex(verified.root_hash());
    let min_ts = match verified.min_cosig_timestamp() {
        Some(ts) => ts.to_string(),
        None => "none".to_string(),
    };
    println!(
        "OK checkpoint origin={origin} tree_size={} root={root_hex} min_cosig_ts={min_ts}",
        verified.tree_size()
    );
    Ok(())
}

fn cmd_inclusion(args: &[String]) -> Result<(), CliError> {
    let flags = Flags::parse(
        args,
        &[
            "--origin",
            "--vkey",
            "--checkpoint",
            "--tiles",
            "--index",
            "--entry",
        ],
    )?;
    let (origin, vkeys) = (flags.one("--origin")?, flags.all("--vkey")?);
    let (checkpoint, tiles) = (flags.one("--checkpoint")?, flags.one("--tiles")?);
    let (index, entry) = (flags.one("--index")?, flags.one("--entry")?);
    let index = index
        .parse::<u64>()
        .map_err(|e| CliError::Usage(format!("invalid --index '{index}': {e}")))?;

    let vkeys = parse_vkeys(&vkeys)?;
    let verified = load_checkpoint(checkpoint, "checkpoint", origin, &vkeys)?;

    let entry_bytes = read_bytes(entry, "entry", MAX_ENTRY_BYTES)?;
    let leaf_hash = VerifiedTlogCore::leaf_hash(&Sha256Oracle, &entry_bytes)
        .map_err(|e| CliError::Verify(format!("failed to hash entry: {e:?}")))?;

    let tiles_dir = resolve_tiles_dir(tiles)?;
    let fs = RealFs::open_existing(&tiles_dir)
        .map_err(|e| CliError::Verify(format!("failed to open tiles dir '{tiles_dir}': {e}")))?;
    let proof = build_inclusion_proof_from_tiles(
        &fs,
        &Sha256Oracle,
        &tiles_dir,
        verified.tree_size(),
        index,
    )
    .map_err(|e| CliError::Verify(format!("failed to build inclusion proof from tiles: {e}")))?;

    VerifiedTlogCore::verify_inclusion(
        &Sha256Oracle,
        index,
        verified.tree_size(),
        leaf_hash,
        &proof,
        verified.root_hash(),
    )
    .map_err(|e| CliError::Verify(format!("inclusion proof verification failed: {e:?}")))?;

    println!(
        "OK inclusion index={index} tree_size={} proof_len={}",
        verified.tree_size(),
        proof.len()
    );
    Ok(())
}

fn cmd_consistency(args: &[String]) -> Result<(), CliError> {
    let flags = Flags::parse(args, &["--origin", "--vkey", "--old", "--new", "--tiles"])?;
    let (origin, vkeys) = (flags.one("--origin")?, flags.all("--vkey")?);
    let (old, new, tiles) = (
        flags.one("--old")?,
        flags.one("--new")?,
        flags.one("--tiles")?,
    );

    let vkeys = parse_vkeys(&vkeys)?;
    let old_cp = load_checkpoint(old, "old checkpoint", origin, &vkeys)?;
    let new_cp = load_checkpoint(new, "new checkpoint", origin, &vkeys)?;

    let mut witness = VerifiedTlogCore::witness_init(
        &Sha256Oracle,
        &RealSignatureOracle,
        origin.as_bytes(),
        &vkeys,
    );
    VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &old_cp, &[])
        .map_err(|e| CliError::Verify(format!("witness rejected old checkpoint: {e:?}")))?;

    let old_size = old_cp.tree_size();
    let new_size = new_cp.tree_size();
    let proof = if old_size > 0 && old_size < new_size {
        let tiles_dir = resolve_tiles_dir(tiles)?;
        let fs = RealFs::open_existing(&tiles_dir).map_err(|e| {
            CliError::Verify(format!("failed to open tiles dir '{tiles_dir}': {e}"))
        })?;
        build_consistency_proof_from_tiles(
            &fs,
            &Sha256Oracle,
            &tiles_dir,
            old_size,
            new_size,
            old_cp.root_hash(),
            new_cp.root_hash(),
        )
        .map_err(|e| {
            CliError::Verify(format!("failed to build consistency proof from tiles: {e}"))
        })?
    } else {
        Vec::new()
    };

    VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &new_cp, &proof)
        .map_err(|e| CliError::Verify(format!("witness rejected new checkpoint: {e:?}")))?;

    println!(
        "OK consistency old_size={old_size} new_size={new_size} proof_len={}",
        proof.len()
    );
    Ok(())
}

fn cmd_audit_dir(args: &[String]) -> Result<(), CliError> {
    let flags = Flags::parse(args, &["--origin", "--vkey", "--log-dir"])?;
    let (origin, vkeys) = (flags.one("--origin")?, flags.all("--vkey")?);
    let log_dir = flags.one("--log-dir")?;

    let vkeys = parse_vkeys(&vkeys)?;
    let public_dir = resolve_public_dir(log_dir)?;
    let fs = RealFs::open_existing(&public_dir)
        .map_err(|e| CliError::Verify(format!("failed to open public dir '{public_dir}': {e}")))?;
    let summary = audit_log_dir(
        &fs,
        &Sha256Oracle,
        &RealSignatureOracle,
        &public_dir,
        origin.as_bytes(),
        &vkeys,
    )
    .map_err(|e| CliError::Verify(format!("audit-dir failed: {e}")))?;

    println!(
        "OK audit-dir tree_size={} entries_checked={} hash_tiles_checked={} entry_bundles_checked={}",
        summary.tree_size,
        summary.tree_size,
        summary.hash_tiles_checked,
        summary.entry_bundles_checked
    );
    Ok(())
}

fn load_policy(flags: &Flags) -> Result<Policy, CliError> {
    let origin = flags.one("--origin")?;
    let (log_keys, witness_keys) = (flags.all("--vkey")?, flags.all("--witness")?);
    let (log_keys, witness_keys) = (parse_vkeys(&log_keys)?, parse_vkeys(&witness_keys)?);
    Policy::new(origin.as_bytes(), log_keys, witness_keys)
        .map_err(|e| CliError::Verify(e.to_string()))
}

/// Hashes a document and reads the proof file next to it.
fn load_document(path: &str) -> Result<(Hash32, TlogProof), CliError> {
    let hash = File::open(path)
        .and_then(Sha256Oracle::digest_reader)
        .map_err(|e| CliError::Verify(format!("failed to read '{path}': {e}")))?;
    let proof_path = proof_path(Path::new(path)).display().to_string();
    let proof = TlogProof::parse(&read_bytes(&proof_path, "proof", MAX_PROOF_FILE_BYTES)?)
        .map_err(|e| CliError::Verify(format!("'{proof_path}': {e}")))?;
    Ok((hash, proof))
}

fn cmd_commitment(args: &[String]) -> Result<(), CliError> {
    let flags = Flags::parse(args, &["--origin", "--vkey", "--witness", "--commitment"])?;
    let commitment = flags.one("--commitment")?;
    let policy = load_policy(&flags)?;

    let (hash, proof) = load_document(commitment)?;
    let logged = proof
        .verify(&policy, &commitment_entry(hash))
        .map_err(|e| CliError::Verify(format!("commitment '{commitment}': {e}")))?;
    println!(
        "OK commitment index={} tree_size={} witnessed_at={}",
        logged.index, logged.tree_size, logged.witnessed_at
    );
    Ok(())
}

fn cmd_result(args: &[String]) -> Result<(), CliError> {
    let flags = Flags::parse(
        args,
        &[
            "--origin",
            "--vkey",
            "--witness",
            "--commitment",
            "--result",
        ],
    )?;
    let (commitment, result) = (flags.one("--commitment")?, flags.one("--result")?);
    let policy = load_policy(&flags)?;

    let (commitment_hash, commitment_proof) = load_document(commitment)?;
    let (result_hash, result_proof) = load_document(result)?;
    // On its own first, so that an error names the right document.
    commitment_proof
        .verify(&policy, &commitment_entry(commitment_hash))
        .map_err(|e| CliError::Verify(format!("commitment '{commitment}': {e}")))?;
    let (before, after) = verify_result(
        &policy,
        (commitment_hash, &commitment_proof),
        (result_hash, &result_proof),
    )
    .map_err(|e| CliError::Verify(format!("result '{result}': {e}")))?;
    println!(
        "OK result index={} tree_size={} witnessed_at={} commitment_index={} commitment_witnessed_at={}",
        after.index, after.tree_size, after.witnessed_at, before.index, before.witnessed_at
    );
    Ok(())
}
