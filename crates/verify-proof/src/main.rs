//! Standalone offline verifier CLI for C2SP `tlog-tiles` + ML-DSA-44 (`0x06`) proofs.
//!
//! Exit codes:
//! - `0`: Verification succeeded (or `--help` printed).
//! - `1`: Cryptographic, policy, proof, or I/O verification failed.
//! - `2`: Invalid CLI arguments or usage error.

use std::env;
use std::fmt;
use std::fs::File;
use std::path::Path;
use std::process::ExitCode;

use tlog_core::contract::{MerkleContract, PolicyAndWitnessContract};
use tlog_core::spec::{Hash32, VerifierKey, MAX_ENTRY_BYTES, MAX_NOTE_BYTES};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{RealSignatureOracle, Sha256Oracle};
use tlog_store::{
    audit_log_dir, build_consistency_proof_from_tiles, build_inclusion_proof_from_tiles,
    read_at_most, RealFs,
};

const USAGE: &str = "\
Usage:
  verify-proof checkpoint  --origin <origin> --vkey <vkey>... --checkpoint <file>
  verify-proof inclusion   --origin <origin> --vkey <vkey>... --checkpoint <file> --tiles <dir> --index <u64> --entry <file>
  verify-proof consistency --origin <origin> --vkey <vkey>... --old <checkpoint> --new <checkpoint> --tiles <dir>
  verify-proof audit-dir   --origin <origin> --vkey <vkey>... --log-dir <dir>
  verify-proof --help | -h

Notes:
  --vkey may be repeated multiple times (at least one required).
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

enum Command {
    Help,
    Checkpoint(CheckpointArgs),
    Inclusion(InclusionArgs),
    Consistency(ConsistencyArgs),
    AuditDir(AuditDirArgs),
}

struct CheckpointArgs {
    origin: String,
    vkeys: Vec<String>,
    checkpoint: String,
}

struct InclusionArgs {
    origin: String,
    vkeys: Vec<String>,
    checkpoint: String,
    tiles: String,
    index: u64,
    entry: String,
}

struct ConsistencyArgs {
    origin: String,
    vkeys: Vec<String>,
    old_checkpoint: String,
    new_checkpoint: String,
    tiles: String,
}

struct AuditDirArgs {
    origin: String,
    vkeys: Vec<String>,
    log_dir: String,
}

fn main() -> ExitCode {
    let raw_args: Vec<String> = match env::args_os()
        .skip(1)
        .map(|a| {
            a.into_string()
                .map_err(|_| CliError::Usage("command-line arguments must be valid UTF-8".into()))
        })
        .collect()
    {
        Ok(args) => args,
        Err(err) => {
            eprintln!("error: {err}\n\n{USAGE}");
            return ExitCode::from(2);
        }
    };

    match parse_args(&raw_args).and_then(run_command) {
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

fn parse_args(args: &[String]) -> Result<Command, CliError> {
    let Some((subcmd, rest)) = args.split_first() else {
        return Err(CliError::Usage("missing subcommand".to_string()));
    };

    match subcmd.as_str() {
        "-h" | "--help" | "help" => Ok(Command::Help),
        "checkpoint" => parse_checkpoint_args(rest),
        "inclusion" => parse_inclusion_args(rest),
        "consistency" => parse_consistency_args(rest),
        "audit-dir" => parse_audit_dir_args(rest),
        other => Err(CliError::Usage(format!("unknown subcommand '{other}'"))),
    }
}

fn next_flag_value<'a, I>(
    flag: &str,
    inline: Option<&'a str>,
    iter: &mut I,
) -> Result<String, CliError>
where
    I: Iterator<Item = &'a String>,
{
    if let Some(val) = inline {
        return Ok(val.to_string());
    }
    iter.next()
        .cloned()
        .ok_or_else(|| CliError::Usage(format!("missing value for {flag}")))
}

fn set_once(slot: &mut Option<String>, flag: &str, val: String) -> Result<(), CliError> {
    if slot.is_some() {
        return Err(CliError::Usage(format!("duplicate flag {flag}")));
    }
    *slot = Some(val);
    Ok(())
}

fn require_flag(slot: Option<String>, flag: &str) -> Result<String, CliError> {
    slot.ok_or_else(|| CliError::Usage(format!("missing required flag {flag}")))
}

fn require_vkeys(vkeys: Vec<String>) -> Result<Vec<String>, CliError> {
    if vkeys.is_empty() {
        return Err(CliError::Usage(
            "missing required flag --vkey (at least one required)".to_string(),
        ));
    }
    Ok(vkeys)
}

fn split_flag(arg: &str) -> (&str, Option<&str>) {
    if !arg.starts_with("--") {
        return (arg, None);
    }
    match arg.split_once('=') {
        Some((flag, val)) => (flag, Some(val)),
        None => (arg, None),
    }
}

fn parse_checkpoint_args(args: &[String]) -> Result<Command, CliError> {
    let mut origin = None;
    let mut vkeys = Vec::new();
    let mut checkpoint = None;
    let mut iter = args.iter();

    while let Some(arg) = iter.next() {
        if arg == "-h" || arg == "--help" {
            return Ok(Command::Help);
        }
        let (flag, inline) = split_flag(arg);
        match flag {
            "--origin" => set_once(
                &mut origin,
                "--origin",
                next_flag_value("--origin", inline, &mut iter)?,
            )?,
            "--vkey" => vkeys.push(next_flag_value("--vkey", inline, &mut iter)?),
            "--checkpoint" => set_once(
                &mut checkpoint,
                "--checkpoint",
                next_flag_value("--checkpoint", inline, &mut iter)?,
            )?,
            _ => {
                return Err(CliError::Usage(format!(
                    "unexpected argument '{arg}' for subcommand 'checkpoint'"
                )));
            }
        }
    }

    Ok(Command::Checkpoint(CheckpointArgs {
        origin: require_flag(origin, "--origin")?,
        vkeys: require_vkeys(vkeys)?,
        checkpoint: require_flag(checkpoint, "--checkpoint")?,
    }))
}

fn parse_inclusion_args(args: &[String]) -> Result<Command, CliError> {
    let mut origin = None;
    let mut vkeys = Vec::new();
    let mut checkpoint = None;
    let mut tiles = None;
    let mut index_raw = None;
    let mut entry = None;
    let mut iter = args.iter();

    while let Some(arg) = iter.next() {
        if arg == "-h" || arg == "--help" {
            return Ok(Command::Help);
        }
        let (flag, inline) = split_flag(arg);
        match flag {
            "--origin" => set_once(
                &mut origin,
                "--origin",
                next_flag_value("--origin", inline, &mut iter)?,
            )?,
            "--vkey" => vkeys.push(next_flag_value("--vkey", inline, &mut iter)?),
            "--checkpoint" => set_once(
                &mut checkpoint,
                "--checkpoint",
                next_flag_value("--checkpoint", inline, &mut iter)?,
            )?,
            "--tiles" => set_once(
                &mut tiles,
                "--tiles",
                next_flag_value("--tiles", inline, &mut iter)?,
            )?,
            "--index" => set_once(
                &mut index_raw,
                "--index",
                next_flag_value("--index", inline, &mut iter)?,
            )?,
            "--entry" => set_once(
                &mut entry,
                "--entry",
                next_flag_value("--entry", inline, &mut iter)?,
            )?,
            _ => {
                return Err(CliError::Usage(format!(
                    "unexpected argument '{arg}' for subcommand 'inclusion'"
                )));
            }
        }
    }

    let index_str = require_flag(index_raw, "--index")?;
    let index = index_str
        .parse::<u64>()
        .map_err(|e| CliError::Usage(format!("invalid --index '{index_str}': {e}")))?;

    Ok(Command::Inclusion(InclusionArgs {
        origin: require_flag(origin, "--origin")?,
        vkeys: require_vkeys(vkeys)?,
        checkpoint: require_flag(checkpoint, "--checkpoint")?,
        tiles: require_flag(tiles, "--tiles")?,
        index,
        entry: require_flag(entry, "--entry")?,
    }))
}

fn parse_consistency_args(args: &[String]) -> Result<Command, CliError> {
    let mut origin = None;
    let mut vkeys = Vec::new();
    let mut old_checkpoint = None;
    let mut new_checkpoint = None;
    let mut tiles = None;
    let mut iter = args.iter();

    while let Some(arg) = iter.next() {
        if arg == "-h" || arg == "--help" {
            return Ok(Command::Help);
        }
        let (flag, inline) = split_flag(arg);
        match flag {
            "--origin" => set_once(
                &mut origin,
                "--origin",
                next_flag_value("--origin", inline, &mut iter)?,
            )?,
            "--vkey" => vkeys.push(next_flag_value("--vkey", inline, &mut iter)?),
            "--old" => set_once(
                &mut old_checkpoint,
                "--old",
                next_flag_value("--old", inline, &mut iter)?,
            )?,
            "--new" => set_once(
                &mut new_checkpoint,
                "--new",
                next_flag_value("--new", inline, &mut iter)?,
            )?,
            "--tiles" => set_once(
                &mut tiles,
                "--tiles",
                next_flag_value("--tiles", inline, &mut iter)?,
            )?,
            _ => {
                return Err(CliError::Usage(format!(
                    "unexpected argument '{arg}' for subcommand 'consistency'"
                )));
            }
        }
    }

    Ok(Command::Consistency(ConsistencyArgs {
        origin: require_flag(origin, "--origin")?,
        vkeys: require_vkeys(vkeys)?,
        old_checkpoint: require_flag(old_checkpoint, "--old")?,
        new_checkpoint: require_flag(new_checkpoint, "--new")?,
        tiles: require_flag(tiles, "--tiles")?,
    }))
}

fn parse_audit_dir_args(args: &[String]) -> Result<Command, CliError> {
    let mut origin = None;
    let mut vkeys = Vec::new();
    let mut log_dir = None;
    let mut iter = args.iter();

    while let Some(arg) = iter.next() {
        if arg == "-h" || arg == "--help" {
            return Ok(Command::Help);
        }
        let (flag, inline) = split_flag(arg);
        match flag {
            "--origin" => set_once(
                &mut origin,
                "--origin",
                next_flag_value("--origin", inline, &mut iter)?,
            )?,
            "--vkey" => vkeys.push(next_flag_value("--vkey", inline, &mut iter)?),
            "--log-dir" => set_once(
                &mut log_dir,
                "--log-dir",
                next_flag_value("--log-dir", inline, &mut iter)?,
            )?,
            _ => {
                return Err(CliError::Usage(format!(
                    "unexpected argument '{arg}' for subcommand 'audit-dir'"
                )));
            }
        }
    }

    Ok(Command::AuditDir(AuditDirArgs {
        origin: require_flag(origin, "--origin")?,
        vkeys: require_vkeys(vkeys)?,
        log_dir: require_flag(log_dir, "--log-dir")?,
    }))
}

fn run_command(cmd: Command) -> Result<(), CliError> {
    match cmd {
        Command::Help => {
            println!("{USAGE}");
            Ok(())
        }
        Command::Checkpoint(args) => cmd_checkpoint(&args),
        Command::Inclusion(args) => cmd_inclusion(&args),
        Command::Consistency(args) => cmd_consistency(&args),
        Command::AuditDir(args) => cmd_audit_dir(&args),
    }
}

fn parse_vkeys(raw_vkeys: &[String]) -> Result<Vec<VerifierKey>, CliError> {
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

fn hex_hash(hash: Hash32) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(hash.0.len() * 2);
    for byte in hash.0 {
        out.push(char::from(HEX[usize::from(byte >> 4)]));
        out.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    out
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

fn cmd_checkpoint(args: &CheckpointArgs) -> Result<(), CliError> {
    let vkeys = parse_vkeys(&args.vkeys)?;
    let cp_bytes = read_bytes(&args.checkpoint, "checkpoint", MAX_NOTE_BYTES)?;
    let verified = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &RealSignatureOracle,
        &cp_bytes,
        args.origin.as_bytes(),
        &vkeys,
    )
    .map_err(|e| CliError::Verify(format!("checkpoint verification failed: {e:?}")))?;

    let origin = String::from_utf8_lossy(verified.origin());
    let root_hex = hex_hash(verified.root_hash());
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

fn cmd_inclusion(args: &InclusionArgs) -> Result<(), CliError> {
    let vkeys = parse_vkeys(&args.vkeys)?;
    let cp_bytes = read_bytes(&args.checkpoint, "checkpoint", MAX_NOTE_BYTES)?;
    let verified = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &RealSignatureOracle,
        &cp_bytes,
        args.origin.as_bytes(),
        &vkeys,
    )
    .map_err(|e| CliError::Verify(format!("checkpoint verification failed: {e:?}")))?;

    let entry_bytes = read_bytes(&args.entry, "entry", MAX_ENTRY_BYTES)?;
    let leaf_hash = VerifiedTlogCore::leaf_hash(&Sha256Oracle, &entry_bytes)
        .map_err(|e| CliError::Verify(format!("failed to hash entry: {e:?}")))?;

    let tiles_dir = resolve_tiles_dir(&args.tiles)?;
    let fs = RealFs::open_existing(&tiles_dir)
        .map_err(|e| CliError::Verify(format!("failed to open tiles dir '{tiles_dir}': {e}")))?;
    let proof = build_inclusion_proof_from_tiles(
        &fs,
        &Sha256Oracle,
        &tiles_dir,
        verified.tree_size(),
        args.index,
    )
    .map_err(|e| CliError::Verify(format!("failed to build inclusion proof from tiles: {e}")))?;

    VerifiedTlogCore::verify_inclusion(
        &Sha256Oracle,
        args.index,
        verified.tree_size(),
        leaf_hash,
        &proof,
        verified.root_hash(),
    )
    .map_err(|e| CliError::Verify(format!("inclusion proof verification failed: {e:?}")))?;

    println!(
        "OK inclusion index={} tree_size={} proof_len={}",
        args.index,
        verified.tree_size(),
        proof.len()
    );
    Ok(())
}

fn cmd_consistency(args: &ConsistencyArgs) -> Result<(), CliError> {
    let vkeys = parse_vkeys(&args.vkeys)?;
    let old_bytes = read_bytes(&args.old_checkpoint, "old checkpoint", MAX_NOTE_BYTES)?;
    let new_bytes = read_bytes(&args.new_checkpoint, "new checkpoint", MAX_NOTE_BYTES)?;

    let old_cp = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &RealSignatureOracle,
        &old_bytes,
        args.origin.as_bytes(),
        &vkeys,
    )
    .map_err(|e| CliError::Verify(format!("old checkpoint verification failed: {e:?}")))?;

    let new_cp = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &RealSignatureOracle,
        &new_bytes,
        args.origin.as_bytes(),
        &vkeys,
    )
    .map_err(|e| CliError::Verify(format!("new checkpoint verification failed: {e:?}")))?;

    let mut witness = VerifiedTlogCore::witness_init(
        &Sha256Oracle,
        &RealSignatureOracle,
        args.origin.as_bytes(),
        &vkeys,
    );
    VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &old_cp, &[])
        .map_err(|e| CliError::Verify(format!("witness rejected old checkpoint: {e:?}")))?;

    let old_size = old_cp.tree_size();
    let new_size = new_cp.tree_size();
    let proof = if old_size > 0 && old_size < new_size {
        let tiles_dir = resolve_tiles_dir(&args.tiles)?;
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

fn cmd_audit_dir(args: &AuditDirArgs) -> Result<(), CliError> {
    let vkeys = parse_vkeys(&args.vkeys)?;
    let public_dir = resolve_public_dir(&args.log_dir)?;
    let fs = RealFs::open_existing(&public_dir)
        .map_err(|e| CliError::Verify(format!("failed to open public dir '{public_dir}': {e}")))?;
    let summary = audit_log_dir(
        &fs,
        &Sha256Oracle,
        &RealSignatureOracle,
        &public_dir,
        args.origin.as_bytes(),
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
