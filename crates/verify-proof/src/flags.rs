//! Command-line flags, shared by `verify-proof` and `tlog-publish`.

/// What is wrong with the command line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UsageError(pub String);

/// The `--flag value` and `--flag=value` arguments of one subcommand.
pub struct Flags(Vec<(String, String)>);

impl Flags {
    pub fn parse(args: &[String], known: &[&str]) -> Result<Self, UsageError> {
        let mut found = Vec::new();
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            let (flag, inline) = match arg.split_once('=') {
                Some((flag, value)) => (flag, Some(value.to_string())),
                None => (arg.as_str(), None),
            };
            if !known.contains(&flag) {
                return Err(UsageError(format!("unexpected argument '{arg}'")));
            }
            let value = inline
                .or_else(|| args.next().cloned())
                .ok_or_else(|| UsageError(format!("missing value for {flag}")))?;
            found.push((flag.to_string(), value));
        }
        Ok(Self(found))
    }

    /// Every value of a flag that must appear at least once.
    pub fn all(&self, flag: &str) -> Result<Vec<&str>, UsageError> {
        let values: Vec<&str> = self
            .0
            .iter()
            .filter(|(name, _)| name == flag)
            .map(|(_, value)| value.as_str())
            .collect();
        if values.is_empty() {
            return Err(UsageError(format!("missing required flag {flag}")));
        }
        Ok(values)
    }

    /// The value of a flag that must appear exactly once.
    pub fn one(&self, flag: &str) -> Result<&str, UsageError> {
        match self.all(flag)?[..] {
            [value] => Ok(value),
            _ => Err(UsageError(format!("duplicate flag {flag}"))),
        }
    }
}
