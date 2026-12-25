//! What the command-line tools `verify-proof` and `tlog-publish` share.

use std::env;
use std::ffi::OsString;
use std::process::ExitCode;

/// Why a command stopped.
#[derive(Debug)]
pub enum CliError {
    /// The command line makes no sense. Exit code 2.
    Usage(String),
    /// The command was understood, but the answer is no. Exit code 1.
    Failed(String),
}

/// Runs a tool: `run` gets the subcommand and the arguments after it.
pub fn main(usage: &str, run: impl FnOnce(&str, &[String]) -> Result<(), CliError>) -> ExitCode {
    let args: Result<Vec<String>, OsString> =
        env::args_os().skip(1).map(OsString::into_string).collect();
    let result = match args.as_deref() {
        Err(_) => Err(CliError::Usage(
            "command-line arguments must be valid UTF-8".to_string(),
        )),
        Ok([]) => Err(CliError::Usage("missing subcommand".to_string())),
        Ok(args) if args[0] == "help" || args.iter().any(|arg| arg == "-h" || arg == "--help") => {
            println!("{usage}");
            Ok(())
        }
        Ok([command, rest @ ..]) => run(command, rest),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(CliError::Usage(msg)) => {
            eprintln!("error: {msg}\n\n{usage}");
            ExitCode::from(2)
        }
        Err(CliError::Failed(msg)) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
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
