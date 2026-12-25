//! Command-line tool that logs hashes of documents and gets witnesses to sign for them.
//!
//! Exit codes:
//! - `0`: Published, and the proof passed the check that readers make.
//! - `1`: Failed. Running the same command again is safe.
//! - `2`: Invalid CLI arguments or usage error.

use std::fs::{self, File};
use std::io::{self, ErrorKind, Read, Write};
use std::path::Path;
use std::process::ExitCode;

use tempfile::Builder;
use tlog_core::spec::Hash32;
use tlog_publish::{unix_time, HttpWitness, LogKey, PublishError, Publisher};
use verify_proof::cli::{self, CliError, Flags};
use verify_proof::{hash_document, proof_path, Policy, TlogProof};
use zeroize::Zeroizing;

const USAGE: &str = "\
Usage:
  tlog-publish new-key    --origin <origin> --key <new file>
  tlog-publish public-key --origin <origin> --key <file>
  tlog-publish commitment --policy <file> --key <file> --log <dir> --commitment <document>
  tlog-publish result     --policy <file> --key <file> --log <dir> --commitment <document> --result <document>
  tlog-publish --help | -h

Notes:
  new-key writes a secret key. Both key commands print its public keys, as lines for the policy file.
  The policy file also names the witnesses and their URLs (c2sp.org/tlog-policy).
  Only the SHA-256 of a document is logged. Its proof is written to <document>.tlog-proof.
  Exit 0 = published, 1 = failed and safe to run again, 2 = CLI usage error.";

fn main() -> ExitCode {
    cli::main(USAGE, |command, args| match command {
        "new-key" => cmd_new_key(args),
        "public-key" => cmd_public_key(args),
        "commitment" => cmd_commitment(args),
        "result" => cmd_result(args),
        other => Err(CliError::Usage(format!("unknown subcommand '{other}'"))),
    })
}

fn failed(error: impl ToString) -> CliError {
    CliError::Failed(error.to_string())
}

fn at(path: &Path) -> impl FnOnce(io::Error) -> CliError + '_ {
    move |e| CliError::Failed(format!("'{}': {e}", path.display()))
}

/// Writes a file that must not exist yet. It appears whole or not at all, even if the process is
/// killed or the power fails.
fn write_new(path: &Path, temporary: &Builder, data: &[u8]) -> Result<(), CliError> {
    let folder = match path.parent() {
        Some(folder) if folder != Path::new("") => folder,
        _ => Path::new("."),
    };
    let write = || {
        let mut file = temporary.tempfile_in(folder)?;
        file.write_all(data)?;
        file.as_file().sync_all()?;
        file.persist_noclobber(path)?;
        File::open(folder)?.sync_all()
    };
    write().map_err(at(path))
}

/// A key file is 64 random bytes: the seeds of the Ed25519 key and of the ML-DSA-44 key.
type Seeds = Zeroizing<[[u8; 32]; 2]>;

fn cmd_new_key(args: &[String]) -> Result<String, CliError> {
    let flags = Flags::parse(args, &["--origin", "--key"])?;
    let (origin, path) = (flags.one("--origin")?, flags.one("--key")?);

    let mut seeds = Seeds::default();
    getrandom::fill(seeds.as_flattened_mut()).map_err(failed)?;
    let key = LogKey::from_seeds(origin.as_bytes(), &seeds).map_err(failed)?;
    // Temporary files are private, and stay so when they get their name.
    write_new(Path::new(path), &Builder::new(), seeds.as_flattened())?;
    Ok(key.policy_lines())
}

fn cmd_public_key(args: &[String]) -> Result<String, CliError> {
    let flags = Flags::parse(args, &["--origin", "--key"])?;
    let (origin, path) = (flags.one("--origin")?, flags.one("--key")?);
    Ok(read_key(Path::new(path), origin.as_bytes())?.policy_lines())
}

fn read_key(path: &Path, origin: &[u8]) -> Result<LogKey, CliError> {
    let mut seeds = Seeds::default();
    let mut file = File::open(path).map_err(at(path))?;
    let len = file.metadata().map_err(at(path))?.len();
    if len != 64 {
        return Err(CliError::Failed(format!(
            "'{}' is not a key file: it has {len} bytes instead of 64",
            path.display()
        )));
    }
    file.read_exact(seeds.as_flattened_mut())
        .map_err(at(path))?;
    LogKey::from_seeds(origin, &seeds).map_err(failed)
}

fn cmd_commitment(args: &[String]) -> Result<String, CliError> {
    let flags = Flags::parse(args, &["--policy", "--key", "--log", "--commitment"])?;
    let document = Path::new(flags.one("--commitment")?);
    publish(&flags, document, |publisher, hash, now| {
        publisher.commitment(hash, now)
    })
}

fn cmd_result(args: &[String]) -> Result<String, CliError> {
    let known = ["--policy", "--key", "--log", "--commitment", "--result"];
    let flags = Flags::parse(args, &known)?;
    let commitment = Path::new(flags.one("--commitment")?);
    let document = Path::new(flags.one("--result")?);
    let committed = hash_document(commitment).map_err(failed)?;
    let commitment_proof = TlogProof::read_for(commitment).map_err(failed)?;
    publish(&flags, document, |publisher, hash, now| {
        publisher.result((committed, &commitment_proof), hash, now)
    })
}

/// Opens the log, publishes `document` with `add`, and writes the proof next to the document.
fn publish(
    flags: &Flags,
    document: &Path,
    add: impl FnOnce(&mut Publisher<HttpWitness>, Hash32, u64) -> Result<TlogProof, PublishError>,
) -> Result<String, CliError> {
    let (policy, key) = (flags.one("--policy")?, flags.one("--key")?);
    let log_dir = Path::new(flags.one("--log")?);

    let proof_path = proof_path(document);
    // Also `Ok` for a link to nowhere, which the proof could not replace either.
    match fs::symlink_metadata(&proof_path) {
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => return Err(at(&proof_path)(e)),
        Ok(_) => {
            return Err(CliError::Failed(format!(
                "'{}' exists, and is not replaced. If it is the proof of this document, keep it: a later one shows less",
                proof_path.display()
            )))
        }
    }
    let hash = hash_document(document).map_err(failed)?;
    let policy = Policy::read(Path::new(policy)).map_err(failed)?;
    let key = read_key(Path::new(key), policy.origin())?;
    let mut witnesses = Vec::new();
    for witness in policy.witnesses() {
        let Some(url) = &witness.url else {
            return Err(CliError::Failed(format!(
                "the policy has no URL for the witness {}",
                String::from_utf8_lossy(&witness.key.key_name)
            )));
        };
        witnesses.push(HttpWitness::new(witness.key.clone(), url));
    }

    let now = unix_time();
    let mut publisher = Publisher::open(log_dir, key, policy, witnesses, now).map_err(failed)?;
    let size = publisher.tree_size();
    let proof = add(&mut publisher, hash, now).map_err(|e| {
        let mut message = e.to_string();
        if publisher.tree_size() > size {
            message += ". The document is in the log now, but has no proof yet: run this again before you change it";
        }
        CliError::Failed(message)
    })?;
    if hash_document(document).map_err(failed)? != hash {
        return Err(CliError::Failed(format!(
            "'{}' was changed in the meantime. Entry {} of the log is what it said before",
            document.display(),
            proof.index
        )));
    }
    let mut public = Builder::new();
    #[cfg(unix)]
    public.permissions(std::os::unix::fs::PermissionsExt::from_mode(0o666));
    write_new(&proof_path, &public, &proof.to_bytes())?;
    Ok(format!(
        "OK entry {} of the log. The proof is in '{}'\n",
        proof.index,
        proof_path.display()
    ))
}
