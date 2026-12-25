//! Trusted cryptographic edge (`SHA-256`, `Ed25519` `0x01`, `ML-DSA-44` `0x06`).
//!
//! This crate bridges the pure, Verus-verified `tlog-core` contracts with real
//! cryptographic primitives:
//! - [`Sha256Oracle`]: FIPS 180-4 SHA-256 via `sha2`.
//! - [`RealSignatureOracle`]: cofactorless RFC 8032 Ed25519 (`0x01`) via `ed25519-dalek`
//!   and pure FIPS 204 ML-DSA-44 (`0x06`, empty context) via `fips204`.
//! - Deterministic seed-based signers [`Ed25519Key`], [`MlDsa44Key`], and
//!   [`HybridCheckpointSigner`] that self-verify every emitted checkpoint through
//!   `VerifiedTlogCore::verify_checkpoint_note`.
//!
//! # Secrets
//!
//! Both private key types erase their memory when dropped, and the build fails if a dependency
//! stops doing so. Seeds are taken by reference and never stored, so erasing them is up to the
//! caller. Copies that the compiler makes when it moves a key are not erased.
//!
//! Signing is deterministic for both algorithms: the same key and message give the same bytes. The
//! tests need that, to compare with Go and to replay crashes. FIPS 204 allows it but prefers fresh
//! randomness for ML-DSA, which protects a key on hardware that an attacker can glitch or measure.
//! For that, use [`MlDsa44Key::sign_raw_with_seed`].

use std::fmt;
use std::io;

use fips204::ml_dsa_44;
use fips204::traits::{
    KeyGen as FipsKeyGen, SerDes as FipsSerDes, Signer as FipsSigner, Verifier as FipsVerifier,
};
use sha2::{Digest, Sha256};
use tlog_core::contract::{HashOracle, NoteError, PolicyAndWitnessContract, SignatureOracle};
use tlog_core::spec::{
    Hash32, KeyId, SignatureType, VerifiedCheckpoint, VerifierKey, ED25519_PUBLIC_KEY_LEN,
    ED25519_SIGNATURE_LEN, KEY_ID_LEN, MAX_SIGNATURES, ML_DSA_44_COSIG_PAYLOAD_LEN,
    ML_DSA_44_PUBLIC_KEY_LEN, ML_DSA_44_SIGNATURE_LEN, SIGNATURE_LINE_PREFIX, SIG_TYPE_ED25519,
    SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
};
use tlog_core::VerifiedTlogCore;
use zeroize::ZeroizeOnDrop;

const _: () = {
    const fn erased_on_drop<T: ZeroizeOnDrop>() {}
    erased_on_drop::<ed25519_dalek::SigningKey>();
    erased_on_drop::<ml_dsa_44::PrivateKey>();
};

/// Errors returned by `tlog-crypto` key construction and checkpoint signing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CryptoError {
    /// Wire format or key/checkpoint validation error from `tlog-core`.
    Note(NoteError),
    /// Two signers share the same `(key_name, key_id)` identity.
    DuplicateKeyIdentity,
    /// Signer list must contain at least one signing key.
    EmptySigners,
    /// Underlying FIPS 204 ML-DSA-44 signing operation failed.
    MlDsaSigningFailed(&'static str),
    /// Emitted checkpoint failed self-verification through `VerifiedTlogCore`.
    SelfVerificationFailed(NoteError),
}

impl fmt::Display for CryptoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Note(err) => write!(f, "note/key validation error: {err:?}"),
            Self::DuplicateKeyIdentity => write!(f, "duplicate (key_name, key_id) among signers"),
            Self::EmptySigners => write!(f, "checkpoint signer requires at least one key"),
            Self::MlDsaSigningFailed(msg) => write!(f, "ML-DSA-44 signing failed: {msg}"),
            Self::SelfVerificationFailed(err) => {
                write!(f, "emitted checkpoint failed self-verification: {err:?}")
            }
        }
    }
}

impl std::error::Error for CryptoError {}

impl From<NoteError> for CryptoError {
    fn from(err: NoteError) -> Self {
        Self::Note(err)
    }
}

/// Real SHA-256 capability oracle implementing [`HashOracle`] via `sha2::Sha256`.
#[derive(Debug, Default, Clone, Copy)]
pub struct Sha256Oracle;

impl Sha256Oracle {
    /// Computes the SHA-256 digest of `data`.
    #[must_use]
    pub fn digest(data: &[u8]) -> Hash32 {
        Hash32(Sha256::digest(data).into())
    }

    /// Computes the SHA-256 digest of everything `reader` yields, without holding it in memory.
    pub fn digest_reader(mut reader: impl io::Read) -> io::Result<Hash32> {
        let mut hasher = Sha256::new();
        io::copy(&mut reader, &mut hasher)?;
        Ok(Hash32(hasher.finalize().into()))
    }
}

impl HashOracle for Sha256Oracle {
    fn sha256(&self, data: &[u8]) -> Hash32 {
        Self::digest(data)
    }
}

/// Real signature verification oracle implementing [`SignatureOracle`].
///
/// - [`SignatureType::Ed25519`]: cofactorless RFC 8032 verification via
///   `ed25519_dalek::VerifyingKey::from_bytes` + `ed25519_dalek::Verifier::verify`
///   (NOT `verify_strict`), matching Go `crypto/ed25519`.
/// - [`SignatureType::MlDsa44CheckpointCosig`]: pure FIPS 204 ML-DSA-44 verification
///   with an empty context (`&[]`) via `fips204::ml_dsa_44::PublicKey`.
#[derive(Debug, Default, Clone, Copy)]
pub struct RealSignatureOracle;

impl SignatureOracle for RealSignatureOracle {
    fn verify_signature(
        &self,
        sig_type: SignatureType,
        public_key: &[u8],
        message: &[u8],
        raw_signature: &[u8],
    ) -> bool {
        match sig_type {
            SignatureType::Ed25519 => {
                let Ok(pk_bytes): Result<[u8; ED25519_PUBLIC_KEY_LEN], _> = public_key.try_into()
                else {
                    return false;
                };
                let Ok(sig_bytes): Result<[u8; ED25519_SIGNATURE_LEN], _> =
                    raw_signature.try_into()
                else {
                    return false;
                };
                let Ok(vk) = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes) else {
                    return false;
                };
                let sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
                ed25519_dalek::Verifier::verify(&vk, message, &sig).is_ok()
            }
            SignatureType::MlDsa44CheckpointCosig => {
                let Ok(pk_bytes): Result<[u8; ML_DSA_44_PUBLIC_KEY_LEN], _> = public_key.try_into()
                else {
                    return false;
                };
                let Ok(sig_bytes): Result<[u8; ML_DSA_44_SIGNATURE_LEN], _> =
                    raw_signature.try_into()
                else {
                    return false;
                };
                let Ok(pk) = ml_dsa_44::PublicKey::try_from_bytes(pk_bytes) else {
                    return false;
                };
                pk.verify(message, &sig_bytes, &[])
            }
        }
    }
}

/// Returns the C2SP assigned signature type byte for `sig_type`.
#[must_use]
pub const fn sig_type_byte(sig_type: SignatureType) -> u8 {
    match sig_type {
        SignatureType::Ed25519 => SIG_TYPE_ED25519,
        SignatureType::MlDsa44CheckpointCosig => SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
    }
}

/// Computes the 4-byte C2SP signed-note key ID:
/// `SHA-256(key_name || 0x0A || sig_type_byte || public_key)[..4]`.
#[must_use]
pub fn compute_key_id(key_name: &[u8], sig_type: SignatureType, public_key: &[u8]) -> KeyId {
    let mut preimage = Vec::with_capacity(key_name.len() + 2 + public_key.len());
    preimage.extend_from_slice(key_name);
    preimage.push(0x0A);
    preimage.push(sig_type_byte(sig_type));
    preimage.extend_from_slice(public_key);
    let digest = Sha256Oracle::digest(&preimage);
    let mut id = [0u8; KEY_ID_LEN];
    id.copy_from_slice(&digest.0[..KEY_ID_LEN]);
    KeyId(id)
}

const B64_TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Encodes `bytes` using canonical RFC 4648 §4 standard Base64 with `=` padding.
#[must_use]
pub fn encode_base64_bytes(bytes: &[u8]) -> Vec<u8> {
    let out_len = bytes.len().div_ceil(3) * 4;
    let mut out = Vec::with_capacity(out_len);
    let (chunks, remainder) = bytes.as_chunks::<3>();
    for &[b0, b1, b2] in chunks {
        let b0 = usize::from(b0);
        let b1 = usize::from(b1);
        let b2 = usize::from(b2);
        out.push(B64_TABLE[b0 >> 2]);
        out.push(B64_TABLE[((b0 & 0x03) << 4) | (b1 >> 4)]);
        out.push(B64_TABLE[((b1 & 0x0F) << 2) | (b2 >> 6)]);
        out.push(B64_TABLE[b2 & 0x3F]);
    }
    match remainder {
        [] => {}
        [b0] => {
            let b0 = usize::from(*b0);
            out.push(B64_TABLE[b0 >> 2]);
            out.push(B64_TABLE[(b0 & 0x03) << 4]);
            out.push(b'=');
            out.push(b'=');
        }
        [b0, b1] => {
            let b0 = usize::from(*b0);
            let b1 = usize::from(*b1);
            out.push(B64_TABLE[b0 >> 2]);
            out.push(B64_TABLE[((b0 & 0x03) << 4) | (b1 >> 4)]);
            out.push(B64_TABLE[(b1 & 0x0F) << 2]);
            out.push(b'=');
        }
        _ => unreachable!(),
    }
    out
}

/// Formats one signed-note signature line: `— <name> <base64(key ID || payload)>` and a newline.
#[must_use]
pub fn signature_line(key: &VerifierKey, payload: &[u8]) -> Vec<u8> {
    let id_and_payload = [&key.key_id.0[..], payload].concat();
    [
        &SIGNATURE_LINE_PREFIX[..],
        &key.key_name,
        b" ",
        &encode_base64_bytes(&id_and_payload),
        b"\n",
    ]
    .concat()
}

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

fn format_vkey_bytes(vk: &VerifierKey) -> Vec<u8> {
    let mut type_and_pk = Vec::with_capacity(1 + vk.public_key.len());
    type_and_pk.push(sig_type_byte(vk.sig_type));
    type_and_pk.extend_from_slice(&vk.public_key);
    let b64 = encode_base64_bytes(&type_and_pk);

    let mut out = Vec::with_capacity(vk.key_name.len() + 1 + 8 + 1 + b64.len());
    out.extend_from_slice(&vk.key_name);
    out.push(b'+');
    for byte in vk.key_id.0 {
        out.push(HEX_LOWER[usize::from(byte >> 4)]);
        out.push(HEX_LOWER[usize::from(byte & 0x0F)]);
    }
    out.push(b'+');
    out.extend_from_slice(&b64);
    out
}

/// Formats a [`VerifierKey`] into its canonical C2SP vkey string:
/// `<name>+<hex8(id)>+<canonical_b64(type||pk)>`.
///
/// For any well-formed [`VerifierKey`], the returned string is guaranteed to parse
/// identically via `VerifiedTlogCore::parse_vkey(&Sha256Oracle, vkey.as_bytes())`.
#[must_use]
pub fn format_vkey(vk: &VerifierKey) -> String {
    String::from_utf8_lossy(&format_vkey_bytes(vk)).into_owned()
}

/// Ed25519 (`0x01`) note signing key with deterministic seed construction.
pub struct Ed25519Key {
    signing_key: Box<ed25519_dalek::SigningKey>,
    verifier_key: VerifierKey,
}

impl fmt::Debug for Ed25519Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ed25519Key")
            .field(
                "key_name",
                &String::from_utf8_lossy(&self.verifier_key.key_name),
            )
            .field("key_id", &self.verifier_key.key_id)
            .finish_non_exhaustive()
    }
}

impl Ed25519Key {
    /// Deterministically derives an Ed25519 (`0x01`) key pair from a 32-byte RFC 8032 seed.
    ///
    /// Validates `key_name` and the resulting vkey through `VerifiedTlogCore::parse_vkey`.
    pub fn from_seed(key_name: Vec<u8>, seed: &[u8; 32]) -> Result<Self, CryptoError> {
        let signing_key = ed25519_dalek::SigningKey::from_bytes(seed);
        let public_key = signing_key.verifying_key().to_bytes().to_vec();
        let key_id = compute_key_id(&key_name, SignatureType::Ed25519, &public_key);
        let candidate = VerifierKey {
            key_name,
            key_id,
            sig_type: SignatureType::Ed25519,
            public_key,
        };
        let raw_vkey = format_vkey_bytes(&candidate);
        let verifier_key = VerifiedTlogCore::parse_vkey(&Sha256Oracle, &raw_vkey)?;
        Ok(Self {
            signing_key: Box::new(signing_key),
            verifier_key,
        })
    }

    /// Returns the validated [`VerifierKey`].
    #[must_use]
    pub fn verifier_key(&self) -> &VerifierKey {
        &self.verifier_key
    }

    /// Returns the canonical C2SP vkey string.
    #[must_use]
    pub fn vkey(&self) -> String {
        format_vkey(&self.verifier_key)
    }

    /// Returns the raw key name bytes.
    #[must_use]
    pub fn key_name(&self) -> &[u8] {
        &self.verifier_key.key_name
    }

    /// Returns the 4-byte C2SP key ID.
    #[must_use]
    pub fn key_id(&self) -> KeyId {
        self.verifier_key.key_id
    }

    /// Produces a raw 64-byte RFC 8032 Ed25519 signature over `message`.
    #[must_use]
    pub fn sign_raw(&self, message: &[u8]) -> [u8; ED25519_SIGNATURE_LEN] {
        ed25519_dalek::Signer::sign(self.signing_key.as_ref(), message).to_bytes()
    }
}

/// ML-DSA-44 (`0x06`) checkpoint cosignature key with deterministic FIPS 204 keygen & signing.
pub struct MlDsa44Key {
    private_key: Box<ml_dsa_44::PrivateKey>,
    verifier_key: VerifierKey,
}

impl fmt::Debug for MlDsa44Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MlDsa44Key")
            .field(
                "cosigner_name",
                &String::from_utf8_lossy(&self.verifier_key.key_name),
            )
            .field("key_id", &self.verifier_key.key_id)
            .finish_non_exhaustive()
    }
}

impl MlDsa44Key {
    /// Deterministically derives an ML-DSA-44 (`0x06`) key pair from a 32-byte FIPS 204 seed `xi`.
    ///
    /// Validates `cosigner_name` (1..=255 UTF-8 bytes, no spaces/`+`/control chars) and the
    /// resulting vkey through `VerifiedTlogCore::parse_vkey`.
    pub fn from_seed(cosigner_name: Vec<u8>, seed: &[u8; 32]) -> Result<Self, CryptoError> {
        let (pk, private_key) = ml_dsa_44::KG::keygen_from_seed(seed);
        let public_key = pk.into_bytes().to_vec();
        let key_id = compute_key_id(
            &cosigner_name,
            SignatureType::MlDsa44CheckpointCosig,
            &public_key,
        );
        let candidate = VerifierKey {
            key_name: cosigner_name,
            key_id,
            sig_type: SignatureType::MlDsa44CheckpointCosig,
            public_key,
        };
        let raw_vkey = format_vkey_bytes(&candidate);
        let verifier_key = VerifiedTlogCore::parse_vkey(&Sha256Oracle, &raw_vkey)?;
        Ok(Self {
            private_key: Box::new(private_key),
            verifier_key,
        })
    }

    /// Returns the validated [`VerifierKey`].
    #[must_use]
    pub fn verifier_key(&self) -> &VerifierKey {
        &self.verifier_key
    }

    /// Returns the canonical C2SP `0x06` vkey string.
    #[must_use]
    pub fn vkey(&self) -> String {
        format_vkey(&self.verifier_key)
    }

    /// Returns the raw cosigner name bytes.
    #[must_use]
    pub fn cosigner_name(&self) -> &[u8] {
        &self.verifier_key.key_name
    }

    /// Returns the 4-byte C2SP key ID.
    #[must_use]
    pub fn key_id(&self) -> KeyId {
        self.verifier_key.key_id
    }

    /// Produces a deterministic pure FIPS 204 ML-DSA-44 signature (empty context, `rnd = 0^32`).
    pub fn sign_raw(&self, message: &[u8]) -> Result<[u8; ML_DSA_44_SIGNATURE_LEN], CryptoError> {
        self.sign_raw_with_seed(message, &[0u8; 32])
    }

    /// Produces a pure FIPS 204 ML-DSA-44 signature (empty context) using an explicit 32-byte `rnd`.
    pub fn sign_raw_with_seed(
        &self,
        message: &[u8],
        signing_seed: &[u8; 32],
    ) -> Result<[u8; ML_DSA_44_SIGNATURE_LEN], CryptoError> {
        self.private_key
            .try_sign_with_seed(signing_seed, message, &[])
            .map_err(CryptoError::MlDsaSigningFailed)
    }

    /// Signs a C2SP `tlog-cosignature` `0x06` checkpoint payload (`timestamp_be8 || ml_dsa_44_sig`).
    pub fn sign_checkpoint_cosig(
        &self,
        log_origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, CryptoError> {
        let msg = VerifiedTlogCore::encode_checkpoint_cosig_message(
            self.cosigner_name(),
            timestamp_unix_s,
            log_origin,
            tree_size,
            root_hash,
        )?;
        let raw_sig = self.sign_raw(&msg)?;
        let mut payload = Vec::with_capacity(ML_DSA_44_COSIG_PAYLOAD_LEN);
        payload.extend_from_slice(&timestamp_unix_s.to_be_bytes());
        payload.extend_from_slice(&raw_sig);
        Ok(payload)
    }
}

/// A single checkpoint signer key (`0x01` Ed25519 or `0x06` ML-DSA-44).
#[derive(Debug)]
pub enum CheckpointSignerKey {
    Ed25519(Ed25519Key),
    MlDsa44(MlDsa44Key),
}

impl CheckpointSignerKey {
    /// Returns the key's validated [`VerifierKey`].
    #[must_use]
    pub fn verifier_key(&self) -> &VerifierKey {
        match self {
            Self::Ed25519(k) => k.verifier_key(),
            Self::MlDsa44(k) => k.verifier_key(),
        }
    }

    /// Returns the key's canonical C2SP vkey string.
    #[must_use]
    pub fn vkey(&self) -> String {
        format_vkey(self.verifier_key())
    }
}

impl From<Ed25519Key> for CheckpointSignerKey {
    fn from(k: Ed25519Key) -> Self {
        Self::Ed25519(k)
    }
}

impl From<MlDsa44Key> for CheckpointSignerKey {
    fn from(k: MlDsa44Key) -> Self {
        Self::MlDsa44(k)
    }
}

/// Signs C2SP checkpoints with an optional `0x01` Ed25519 key plus a required `0x06`
/// ML-DSA-44 key (or an arbitrary ordered list of signer keys), rejecting duplicate
/// `(key_name, key_id)` identities at construction and self-verifying every emitted note
/// through `VerifiedTlogCore::verify_checkpoint_note` before returning.
#[derive(Debug)]
pub struct HybridCheckpointSigner {
    signers: Vec<CheckpointSignerKey>,
}

impl HybridCheckpointSigner {
    /// Constructs a hybrid (optional `0x01` Ed25519 + required `0x06` ML-DSA-44) signer.
    ///
    /// Signature lines are emitted in deterministic order: Ed25519 first (if present),
    /// then ML-DSA-44. Rejects `(key_name, key_id)` self-collision at construction.
    pub fn new(ed25519: Option<Ed25519Key>, ml_dsa_44: MlDsa44Key) -> Result<Self, CryptoError> {
        let mut signers = Vec::with_capacity(if ed25519.is_some() { 2 } else { 1 });
        if let Some(ed) = ed25519 {
            signers.push(CheckpointSignerKey::Ed25519(ed));
        }
        signers.push(CheckpointSignerKey::MlDsa44(ml_dsa_44));
        Self::from_signers(signers)
    }

    /// Constructs a signer from an ordered list of keys (e.g., hybrid log + witnesses).
    ///
    /// Rejects empty signer lists, lists exceeding [`MAX_SIGNATURES`], and any
    /// duplicate `(key_name, key_id)` pair.
    pub fn from_signers(signers: Vec<CheckpointSignerKey>) -> Result<Self, CryptoError> {
        if signers.is_empty() {
            return Err(CryptoError::EmptySigners);
        }
        if signers.len() > MAX_SIGNATURES {
            return Err(CryptoError::Note(NoteError::TooManySignatures));
        }
        for i in 0..signers.len() {
            let vi = signers[i].verifier_key();
            for signer_j in &signers[(i + 1)..] {
                let vj = signer_j.verifier_key();
                if vi.key_name == vj.key_name && vi.key_id == vj.key_id {
                    return Err(CryptoError::DuplicateKeyIdentity);
                }
            }
        }
        Ok(Self { signers })
    }

    /// Returns the ordered slice of configured signing keys.
    #[must_use]
    pub fn signers(&self) -> &[CheckpointSignerKey] {
        &self.signers
    }

    /// Returns the ordered [`VerifierKey`]s corresponding to all configured signers.
    #[must_use]
    pub fn verifier_keys(&self) -> Vec<VerifierKey> {
        self.signers
            .iter()
            .map(|s| s.verifier_key().clone())
            .collect()
    }

    /// Returns the canonical C2SP vkey strings for all configured signers in order.
    #[must_use]
    pub fn vkeys(&self) -> Vec<String> {
        self.signers.iter().map(CheckpointSignerKey::vkey).collect()
    }

    /// Signs a checkpoint and returns the verified canonical C2SP signed-note bytes.
    ///
    /// Requires `timestamp_unix_s > 0`, emits signature lines in deterministic signer order,
    /// and self-verifies the emitted note via `VerifiedTlogCore::verify_checkpoint_note`
    /// before returning.
    pub fn sign_checkpoint(
        &self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, CryptoError> {
        let (note, _) =
            self.sign_checkpoint_verified(origin, tree_size, root_hash, timestamp_unix_s)?;
        Ok(note)
    }

    /// Signs a checkpoint and returns both the canonical signed-note bytes and the
    /// [`VerifiedCheckpoint`] capability token obtained by self-verification.
    pub fn sign_checkpoint_verified(
        &self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<
        (
            Vec<u8>,
            VerifiedCheckpoint<Sha256Oracle, RealSignatureOracle>,
        ),
        CryptoError,
    > {
        if timestamp_unix_s == 0 {
            return Err(CryptoError::Note(NoteError::ZeroCosigTimestamp));
        }

        // Canonical 3-line checkpoint body (no extension lines).
        let root_b64 = encode_base64_bytes(&root_hash.0);
        let size_dec = tree_size.to_string();
        let mut body =
            Vec::with_capacity(origin.len() + 1 + size_dec.len() + 1 + root_b64.len() + 1);
        body.extend_from_slice(origin);
        body.push(b'\n');
        body.extend_from_slice(size_dec.as_bytes());
        body.push(b'\n');
        body.extend_from_slice(&root_b64);
        body.push(b'\n');

        let mut note = Vec::with_capacity(body.len() + 1 + self.signers.len() * 3500);
        note.extend_from_slice(&body);
        note.push(b'\n');

        for signer in &self.signers {
            let vk = signer.verifier_key();
            let payload: Vec<u8> = match signer {
                CheckpointSignerKey::Ed25519(k) => k.sign_raw(&body).to_vec(),
                CheckpointSignerKey::MlDsa44(k) => {
                    k.sign_checkpoint_cosig(origin, tree_size, root_hash, timestamp_unix_s)?
                }
            };

            note.extend_from_slice(&signature_line(vk, &payload));
        }

        let required_vkeys = self.verifier_keys();
        let verified = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            &note,
            origin,
            &required_vkeys,
        )
        .map_err(CryptoError::SelfVerificationFailed)?;

        Ok((note, verified))
    }
}
