//! Witnesses: one over HTTP, and one in this process for tests and the demo.
//!
//! A witness remembers the last tree it signed for a log, and signs a new one only with a proof that
//! it contains the last. That is all it does. It never sees the entries.

use std::fmt;
use std::time::Duration;

use tlog_core::contract::{NoteError, PolicyAndWitnessContract};
use tlog_core::policy_witness::decode_dec_u64;
use tlog_core::spec::{Hash32, VerifierKey, WitnessState};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{
    encode_base64_bytes, signature_line, MlDsa44Key, RealSignatureOracle, Sha256Oracle,
};
use ureq::Agent;

/// Why a witness did not sign.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WitnessError {
    /// The last tree it signed has this size, and not the one that the request named.
    Conflict { size: u64 },
    /// It will not sign this checkpoint.
    Refused(String),
    /// It gave no usable answer. Asking again later may help.
    Unavailable(String),
}

impl fmt::Display for WitnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Conflict { size } => {
                write!(
                    f,
                    "did not sign, and says that its last tree has {size} entries"
                )
            }
            Self::Refused(why) => write!(f, "refused to sign: {why}"),
            Self::Unavailable(why) => write!(f, "gave no answer: {why}"),
        }
    }
}

/// Something that signs checkpoints as `add-checkpoint` in <https://c2sp.org/tlog-witness> says.
pub trait Witness {
    /// The key that its signatures must verify with.
    fn key(&self) -> &VerifierKey;

    /// Asks for signatures on `checkpoint`. `proof` shows that this tree contains the one of
    /// `old_size` entries, which must be the last that the witness signed.
    ///
    /// Returns signature lines. The caller must check them.
    fn add_checkpoint(
        &mut self,
        old_size: u64,
        proof: &[Hash32],
        checkpoint: &[u8],
    ) -> Result<Vec<u8>, WitnessError>;
}

impl<W: Witness> Witness for &mut W {
    fn key(&self) -> &VerifierKey {
        (**self).key()
    }

    fn add_checkpoint(
        &mut self,
        old_size: u64,
        proof: &[Hash32],
        checkpoint: &[u8],
    ) -> Result<Vec<u8>, WitnessError> {
        (**self).add_checkpoint(old_size, proof, checkpoint)
    }
}

/// A witness in this process, which forgets everything when it is dropped. The decision to sign is
/// made by the proven `witness_advance`.
pub struct LocalWitness {
    key: MlDsa44Key,
    state: WitnessState<Sha256Oracle, RealSignatureOracle>,
    /// Returns the Unix time to sign.
    pub clock: fn() -> u64,
}

impl LocalWitness {
    /// Watches the log `origin`, whose checkpoints must be signed by all of `log_keys`.
    #[must_use]
    pub fn new(key: MlDsa44Key, origin: &[u8], log_keys: &[VerifierKey]) -> Self {
        Self {
            key,
            state: VerifiedTlogCore::witness_init(
                &Sha256Oracle,
                &RealSignatureOracle,
                origin,
                log_keys,
            ),
            clock: crate::unix_time,
        }
    }
}

impl Witness for LocalWitness {
    fn key(&self) -> &VerifierKey {
        self.key.verifier_key()
    }

    fn add_checkpoint(
        &mut self,
        old_size: u64,
        proof: &[Hash32],
        checkpoint: &[u8],
    ) -> Result<Vec<u8>, WitnessError> {
        let tree = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            checkpoint,
            self.state.origin(),
            self.state.required_vkeys(),
        )
        .map_err(|e: NoteError| WitnessError::Refused(format!("{e:?}")))?;

        let size = self.state.last_tree_size();
        if old_size != size {
            return Err(WitnessError::Conflict { size });
        }
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut self.state, &tree, proof).map_err(
            |e| {
                let why = "this tree does not contain the last one it signed";
                WitnessError::Refused(format!("{why} ({e:?})"))
            },
        )?;

        let cosignature = self
            .key
            .sign_checkpoint_cosig(
                tree.origin(),
                tree.tree_size(),
                tree.root_hash(),
                (self.clock)(),
            )
            .map_err(|e| WitnessError::Unavailable(e.to_string()))?;
        Ok(signature_line(self.key(), &cosignature))
    }
}

/// A witness that is reached over HTTP, such as `litewitness` or one of the public witnesses.
pub struct HttpWitness {
    key: VerifierKey,
    url: String,
    agent: Agent,
}

impl HttpWitness {
    /// Far more than any answer needs: a signature line has about 3.3 KB.
    const MAX_REPLY_BYTES: u64 = 64 * 1024;

    /// `url` is what the standard calls the submission prefix.
    #[must_use]
    pub fn new(key: VerifierKey, url: &str) -> Self {
        let config = Agent::config_builder()
            .http_status_as_error(false)
            // A client that follows a redirect may turn the POST into a GET.
            .max_redirects(0)
            .timeout_global(Some(Duration::from_secs(30)))
            .user_agent("tlog-publish")
            .build();
        Self {
            key,
            url: format!("{}/add-checkpoint", url.trim_end_matches('/')),
            agent: config.into(),
        }
    }
}

impl Witness for HttpWitness {
    fn key(&self) -> &VerifierKey {
        &self.key
    }

    fn add_checkpoint(
        &mut self,
        old_size: u64,
        proof: &[Hash32],
        checkpoint: &[u8],
    ) -> Result<Vec<u8>, WitnessError> {
        let mut request = format!("old {old_size}\n").into_bytes();
        for hash in proof {
            request.extend(encode_base64_bytes(&hash.0));
            request.push(b'\n');
        }
        request.push(b'\n');
        request.extend(checkpoint);

        let unavailable = |e: ureq::Error| WitnessError::Unavailable(format!("{}: {e}", self.url));
        let mut response = self
            .agent
            .post(&self.url)
            .send(request)
            .map_err(unavailable)?;
        let reply = response
            .body_mut()
            .with_config()
            .limit(Self::MAX_REPLY_BYTES)
            .read_to_vec()
            .map_err(unavailable)?;

        let status = response.status();
        // A witness can send anything, and this may end up on a terminal.
        let text = String::from_utf8_lossy(&reply);
        let first_line = text.lines().next().unwrap_or_default().escape_debug();
        let answer = format!("{}: {status}: {first_line}", self.url);
        match status.as_u16() {
            200 => Ok(reply),
            409 => match decode_dec_u64(reply.strip_suffix(b"\n").unwrap_or(&reply)) {
                Ok(size) => Err(WitnessError::Conflict { size }),
                Err(_) => Err(WitnessError::Unavailable(answer)),
            },
            400..=499 => Err(WitnessError::Refused(answer)),
            _ => Err(WitnessError::Unavailable(answer)),
        }
    }
}
