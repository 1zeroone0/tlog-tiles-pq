//! What the command-line tools `verify-proof` and `tlog-publish` share.

use std::env;
use std::ffi::OsString;
use std::io::{self, Write};
use std::process::ExitCode;

/// Why a command stopped.
#[derive(Debug)]
pub enum CliError {
    /// The command line makes no sense. Exit code 2.
    Usage(String),
    /// The command was understood, but the answer is no. Exit code 1.
    Failed(String),
}

/// Runs a tool: `run` gets the subcommand and the arguments after it, and returns what to print.
pub fn main(
    usage: &str,
    run: impl FnOnce(&str, &[String]) -> Result<String, CliError>,
) -> ExitCode {
    let args: Result<Vec<String>, OsString> =
        env::args_os().skip(1).map(OsString::into_string).collect();
    let result = match args.as_deref() {
        Err(_) => Err(CliError::Usage(
            "command-line arguments must be valid UTF-8".to_string(),
        )),
        Ok([]) => Err(CliError::Usage("missing subcommand".to_string())),
        // Messages repeat the names of files, and a name could write a line of its own.
        Ok(args) if args.iter().any(|arg| arg.contains(char::is_control)) => Err(CliError::Usage(
            "command-line arguments must not contain control characters".to_string(),
        )),
        // Only the first two can ask for help. A later one may be the name of a file.
        Ok(args)
            if args[0] == "help"
                || args
                    .iter()
                    .take(2)
                    .any(|arg| arg == "-h" || arg == "--help") =>
        {
            Ok(format!("{usage}\n"))
        }
        Ok([command, rest @ ..]) => run(command, rest),
    };
    let printed = result.and_then(|answer| {
        let mut stdout = io::stdout();
        stdout
            .write_all(answer.as_bytes())
            .and_then(|()| stdout.flush())
            .map_err(|e| CliError::Failed(format!("failed to print the answer: {e}")))
    });
    let (code, message) = match printed {
        Ok(()) => return ExitCode::SUCCESS,
        Err(CliError::Usage(msg)) => (2, format!("{msg}\n\n{usage}")),
        Err(CliError::Failed(msg)) => (1, msg),
    };
    // If this cannot be printed either, the exit code still tells.
    let _ = writeln!(io::stderr(), "error: {message}");
    ExitCode::from(code)
}

/// The `--flag value` and `--flag=value` arguments of one subcommand.
pub struct Flags(Vec<(String, String)>);

impl Flags {
    pub fn parse(args: &[String], known: &[&str]) -> Result<Self, CliError> {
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
    pub fn all(&self, flag: &str) -> Result<Vec<&str>, CliError> {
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
    pub fn one(&self, flag: &str) -> Result<&str, CliError> {
        match self.all(flag)?[..] {
            [value] => Ok(value),
            _ => Err(CliError::Usage(format!("duplicate flag {flag}"))),
        }
    }
}
