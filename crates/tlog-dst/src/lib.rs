//! Deterministic Simulation Testing (`tlog-dst`) for `tlog-tiles-pq`.
//!
//! Provides:
//! - [`sim_disk::SimDisk`]: crash-consistent [`StoreFs`] simulator covering all 16 fault classes.
//! - [`SeededRng`]: deterministic SplitMix64 PRNG (zero external crates).
//! - [`SimClock`]: deterministic explicit wall-clock capability (supports `0`, rewind, far-future).
//! - [`RealHybridSigner`]: adapter wrapping `tlog-crypto`'s real `Ed25519` + `ML-DSA-44` (`0x06`) signer.
//! - [`FastMockSigner`] & [`FastMockVerifier`]: fast deterministic canonical C2SP note signer/verifier
//!   for high-seed and 65,536-leaf runs.
//! - [`RecordingSigner`] & [`SignerHistory`]: out-of-band ledger recording every `(tree_size, root_hash,
//!   checkpoint_bytes)` ever signed.
//! - [`check_signer_history_oracle`] & [`assert_signer_history_oracle`]: non-equivocation + durability
//!   oracle verified through `VerifiedTlogCore::verify_consistency` and `witness_advance`.
//! - [`RawMerkleProver`]: independent raw-leaf RFC 9162 prover for differential tile-proof verification.

pub mod sim_disk;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::rc::Rc;

use tlog_core::contract::{
    HashOracle, MerkleContract, PolicyAndWitnessContract, SignatureOracle, TileAndBundleContract,
    WitnessError,
};
use tlog_core::spec::{
    Hash32, SignatureType, TilePath, VerifiedCheckpoint, VerifierKey, ED25519_PUBLIC_KEY_LEN,
    ED25519_SIGNATURE_LEN, HASH_LEN, KEY_ID_LEN, MAX_BUNDLE_BYTES, MAX_NOTE_BYTES,
    ML_DSA_44_COSIG_PAYLOAD_LEN, ML_DSA_44_PUBLIC_KEY_LEN, ML_DSA_44_SIGNATURE_LEN,
    SIGNATURE_LINE_PREFIX, SIG_TYPE_ED25519, TILE_WIDTH,
};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{compute_key_id, Ed25519Key, HybridCheckpointSigner, MlDsa44Key, Sha256Oracle};
use tlog_store::{
    audit_log_dir, build_consistency_proof_from_tiles, CheckpointSigner, StoreError, StoreFs,
};

use crate::sim_disk::SimDiskReader;

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 PRNG & Explicit SimClock (zero external crates)
// ---------------------------------------------------------------------------

/// Deterministic SplitMix64 PRNG (zero ambient entropy, zero external crates).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SeededRng {
    state: u64,
}

impl SeededRng {
    /// Creates a new PRNG initialized from `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    /// Generates the next deterministic `u64`.
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Generates a uniform-ish `usize` in `0..bound` (panics if `bound == 0`).
    pub fn next_usize(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "SeededRng::next_usize requires bound > 0");
        (self.next_u64() as usize) % bound
    }

    /// Generates a `u64` in `lo..=hi` (inclusive).
    pub fn gen_range_inclusive(&mut self, lo: u64, hi: u64) -> u64 {
        assert!(lo <= hi, "invalid inclusive range");
        let span = hi - lo;
        if span == u64::MAX {
            self.next_u64()
        } else {
            lo + (self.next_u64() % (span + 1))
        }
    }

    /// Returns `true` with probability `num / den`.
    pub fn gen_ratio(&mut self, num: u64, den: u64) -> bool {
        assert!(den > 0, "denominator must be > 0");
        (self.next_u64() % den) < num
    }

    /// Fills `buf` with deterministic pseudorandom bytes.
    pub fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i < buf.len() {
            let word = self.next_u64().to_le_bytes();
            let take = (buf.len() - i).min(8);
            buf[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
    }
}

/// Deterministic wall-clock capability (supports `0`, backwards jumps, and far-future timestamps).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimClock {
    now_unix_s: u64,
}

impl SimClock {
    /// Creates a new `SimClock` at `initial_unix_s`.
    #[must_use]
    pub const fn new(initial_unix_s: u64) -> Self {
        Self {
            now_unix_s: initial_unix_s,
        }
    }

    /// Returns the current simulated Unix timestamp in seconds.
    #[must_use]
    pub const fn now(&self) -> u64 {
        self.now_unix_s
    }

    /// Sets the clock to an exact timestamp (including `0` or `u64::MAX`).
    pub fn set(&mut self, ts: u64) {
        self.now_unix_s = ts;
    }

    /// Advances the clock forward by `delta` seconds (saturating at `u64::MAX`).
    pub fn advance(&mut self, delta: u64) -> u64 {
        self.now_unix_s = self.now_unix_s.saturating_add(delta);
        self.now_unix_s
    }

    /// Moves the clock backwards by `delta` seconds (saturating at `0`).
    pub fn rewind(&mut self, delta: u64) -> u64 {
        self.now_unix_s = self.now_unix_s.saturating_sub(delta);
        self.now_unix_s
    }

    /// Advances by 1 second and returns the new timestamp.
    pub fn tick(&mut self) -> u64 {
        self.advance(1)
    }
}

// ---------------------------------------------------------------------------
// Real Hybrid Checkpoint Signer Adapter (Ed25519 0x01 + ML-DSA-44 0x06)
// ---------------------------------------------------------------------------

/// `CheckpointSigner` adapter backed by `tlog-crypto`'s real [`HybridCheckpointSigner`]
/// (`Ed25519` `0x01` + `ML-DSA-44` `0x06`).
#[derive(Clone)]
pub struct RealHybridSigner {
    inner: Rc<HybridCheckpointSigner>,
    vkeys: Vec<VerifierKey>,
}

impl RealHybridSigner {
    /// Deterministically derives an Ed25519 + ML-DSA-44 hybrid checkpoint signer from `seed`.
    pub fn from_seed(ed_name: &[u8], pq_name: &[u8], seed: u64) -> Self {
        let mut rng = SeededRng::new(seed ^ 0x4859_4252_4944_5349);
        let mut ed_seed = [0u8; 32];
        let mut pq_seed = [0u8; 32];
        rng.fill_bytes(&mut ed_seed);
        rng.fill_bytes(&mut pq_seed);

        let ed = Ed25519Key::from_seed(ed_name.to_vec(), &ed_seed).expect("valid Ed25519 key");
        let pq = MlDsa44Key::from_seed(pq_name.to_vec(), &pq_seed).expect("valid ML-DSA-44 key");
        let hybrid = HybridCheckpointSigner::new(Some(ed), pq).expect("valid hybrid signer");
        let vkeys = hybrid.verifier_keys();
        Self {
            inner: Rc::new(hybrid),
            vkeys,
        }
    }
}

impl CheckpointSigner for RealHybridSigner {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        self.inner
            .sign_checkpoint(origin, tree_size, root_hash, timestamp_unix_s)
            .map_err(|e| StoreError::SignerFailed(e.to_string()))
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        &self.vkeys
    }
}

// ---------------------------------------------------------------------------
// Fast Deterministic Canonical Signer & Verifier (for 256-seed & 65536-leaf runs)
// ---------------------------------------------------------------------------

const B64_TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// Canonical RFC 4648 §4 standard Base64 encoder with `=` padding.
#[must_use]
pub fn encode_base64(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len().div_ceil(3) * 4);
    let (chunks, rem) = bytes.as_chunks::<3>();
    for &[b0, b1, b2] in chunks {
        let b0 = usize::from(b0);
        let b1 = usize::from(b1);
        let b2 = usize::from(b2);
        out.push(B64_TABLE[b0 >> 2]);
        out.push(B64_TABLE[((b0 & 0x03) << 4) | (b1 >> 4)]);
        out.push(B64_TABLE[((b1 & 0x0F) << 2) | (b2 >> 6)]);
        out.push(B64_TABLE[b2 & 0x3F]);
    }
    match rem {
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

fn fast_mac32(domain: u8, pk: &[u8], msg: &[u8]) -> [u8; HASH_LEN] {
    let mut pre = Vec::with_capacity(1 + pk.len().min(64) + msg.len());
    pre.push(domain);
    pre.extend_from_slice(&pk[..pk.len().min(64)]);
    pre.extend_from_slice(msg);
    Sha256Oracle::digest(&pre).0
}

fn fast_ed25519_sig(pk: &[u8], msg: &[u8]) -> [u8; ED25519_SIGNATURE_LEN] {
    let mut sig = [0u8; ED25519_SIGNATURE_LEN];
    sig[..32].copy_from_slice(&fast_mac32(0x11, pk, msg));
    sig[32..].copy_from_slice(&fast_mac32(0x12, pk, msg));
    sig
}

fn fast_mldsa44_sig(pk: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut sig = vec![0x5Au8; ML_DSA_44_SIGNATURE_LEN];
    sig[..32].copy_from_slice(&fast_mac32(0x61, pk, msg));
    sig[32..64].copy_from_slice(&fast_mac32(0x62, pk, msg));
    sig
}

/// Fast deterministic [`HashOracle`] for huge-tree (`65535 -> 65536`) debug-mode DST runs.
///
/// All real-crypto tests (`0->1`, `255->256`, `256->257`, bitrot, clock, signer faults, 256-seed
/// randomized suite, and `1..=600` differential prover) use FIPS 180-4 [`Sha256Oracle`].
#[derive(Debug, Default, Clone, Copy)]
pub struct FastHasher;

impl HashOracle for FastHasher {
    fn sha256(&self, data: &[u8]) -> Hash32 {
        let mut s: [u64; 4] = [
            0x6a09_e667_f3bc_c908,
            0xbb67_ae85_84ca_a73b,
            0x3c6e_f372_fe94_f82b,
            0xa54f_f53a_5f1d_36f1,
        ];
        for (i, &b) in data.iter().enumerate() {
            let j = i & 3;
            s[j] = (s[j] ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
            s[j] = s[j].rotate_left(23) ^ s[(j + 1) & 3];
        }
        let len = data.len() as u64;
        let mut out = [0u8; HASH_LEN];
        for (idx, lane) in s.iter_mut().enumerate() {
            *lane = (*lane ^ len ^ (idx as u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            *lane ^= *lane >> 29;
            *lane = lane.wrapping_mul(0xbf58_476d_1ce4_e5b9);
            *lane ^= *lane >> 31;
            out[idx * 8..(idx + 1) * 8].copy_from_slice(&lane.to_be_bytes());
        }
        Hash32(out)
    }
}

/// Fast deterministic [`SignatureOracle`] verifying signatures emitted by [`FastMockSigner`].
///
/// Checks EVERY byte of both `0x01` Ed25519 and `0x06` ML-DSA-44 payloads so single-bit bitrot
/// anywhere in a signature is guaranteed to fail verification.
#[derive(Debug, Default, Clone, Copy)]
pub struct FastMockVerifier;

impl SignatureOracle for FastMockVerifier {
    fn verify_signature(
        &self,
        sig_type: SignatureType,
        public_key: &[u8],
        message: &[u8],
        raw_signature: &[u8],
    ) -> bool {
        match sig_type {
            SignatureType::Ed25519 => {
                public_key.len() == ED25519_PUBLIC_KEY_LEN
                    && raw_signature.len() == ED25519_SIGNATURE_LEN
                    && raw_signature == fast_ed25519_sig(public_key, message).as_slice()
            }
            SignatureType::MlDsa44CheckpointCosig => {
                if public_key.len() != ML_DSA_44_PUBLIC_KEY_LEN
                    || raw_signature.len() != ML_DSA_44_SIGNATURE_LEN
                {
                    return false;
                }
                raw_signature[..32] == fast_mac32(0x61, public_key, message)
                    && raw_signature[32..64] == fast_mac32(0x62, public_key, message)
                    && raw_signature[64..].iter().all(|&b| b == 0x5A)
            }
        }
    }
}

/// Fast deterministic canonical C2SP checkpoint signer for high-seed and 65,536-leaf DST suites.
#[derive(Debug, Clone)]
pub struct FastMockSigner {
    vkeys: Vec<VerifierKey>,
}

impl FastMockSigner {
    /// Creates a fast hybrid signer (`0x01` Ed25519 + `0x06` ML-DSA-44 cosigner) using real C2SP
    /// wire formats and `CosignedSubtree` message encoding.
    #[must_use]
    pub fn new_hybrid(ed_name: &[u8], pq_name: &[u8], seed: u64) -> Self {
        let mut rng = SeededRng::new(seed ^ 0xFA57_516E_E200_0001);
        let mut ed_pk = vec![0u8; ED25519_PUBLIC_KEY_LEN];
        let mut pq_pk = vec![0u8; ML_DSA_44_PUBLIC_KEY_LEN];
        rng.fill_bytes(&mut ed_pk);
        rng.fill_bytes(&mut pq_pk);

        let ed_id = compute_key_id(ed_name, SignatureType::Ed25519, &ed_pk);
        let pq_id = compute_key_id(pq_name, SignatureType::MlDsa44CheckpointCosig, &pq_pk);

        Self {
            vkeys: vec![
                VerifierKey {
                    key_name: ed_name.to_vec(),
                    key_id: ed_id,
                    sig_type: SignatureType::Ed25519,
                    public_key: ed_pk,
                },
                VerifierKey {
                    key_name: pq_name.to_vec(),
                    key_id: pq_id,
                    sig_type: SignatureType::MlDsa44CheckpointCosig,
                    public_key: pq_pk,
                },
            ],
        }
    }

    /// Creates a fast Ed25519-only (`0x01`) signer (compact ~160B checkpoints) using `Sha256Oracle`
    /// for C2SP key-ID derivation.
    #[must_use]
    pub fn new_ed25519_only(ed_name: &[u8], seed: u64) -> Self {
        Self::new_ed25519_with_hasher(&Sha256Oracle, ed_name, seed)
    }

    /// Creates a fast Ed25519-only (`0x01`) signer deriving its C2SP key ID with `hasher`.
    #[must_use]
    pub fn new_ed25519_with_hasher<H: HashOracle>(hasher: &H, ed_name: &[u8], seed: u64) -> Self {
        let mut rng = SeededRng::new(seed ^ 0xFA57_516E_E200_0002);
        let mut ed_pk = vec![0u8; ED25519_PUBLIC_KEY_LEN];
        rng.fill_bytes(&mut ed_pk);
        let mut pre = Vec::with_capacity(ed_name.len() + 2 + ed_pk.len());
        pre.extend_from_slice(ed_name);
        pre.push(0x0A);
        pre.push(SIG_TYPE_ED25519);
        pre.extend_from_slice(&ed_pk);
        let digest = hasher.sha256(&pre);
        let ed_id = tlog_core::spec::KeyId([digest.0[0], digest.0[1], digest.0[2], digest.0[3]]);
        Self {
            vkeys: vec![VerifierKey {
                key_name: ed_name.to_vec(),
                key_id: ed_id,
                sig_type: SignatureType::Ed25519,
                public_key: ed_pk,
            }],
        }
    }
}

impl CheckpointSigner for FastMockSigner {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        if timestamp_unix_s == 0 {
            return Err(StoreError::InvalidTimestamp);
        }
        let root_b64 = encode_base64(&root_hash.0);
        let size_dec = tree_size.to_string();
        let mut body =
            Vec::with_capacity(origin.len() + 1 + size_dec.len() + 1 + root_b64.len() + 1);
        body.extend_from_slice(origin);
        body.push(b'\n');
        body.extend_from_slice(size_dec.as_bytes());
        body.push(b'\n');
        body.extend_from_slice(&root_b64);
        body.push(b'\n');

        let mut note = Vec::with_capacity(body.len() + 1 + self.vkeys.len() * 3400);
        note.extend_from_slice(&body);
        note.push(b'\n');

        for vk in &self.vkeys {
            let payload = match vk.sig_type {
                SignatureType::Ed25519 => fast_ed25519_sig(&vk.public_key, &body).to_vec(),
                SignatureType::MlDsa44CheckpointCosig => {
                    let msg = VerifiedTlogCore::encode_checkpoint_cosig_message(
                        &vk.key_name,
                        timestamp_unix_s,
                        origin,
                        tree_size,
                        root_hash,
                    )?;
                    let sig = fast_mldsa44_sig(&vk.public_key, &msg);
                    let mut p = Vec::with_capacity(ML_DSA_44_COSIG_PAYLOAD_LEN);
                    p.extend_from_slice(&timestamp_unix_s.to_be_bytes());
                    p.extend_from_slice(&sig);
                    p
                }
            };
            let mut blob = Vec::with_capacity(KEY_ID_LEN + payload.len());
            blob.extend_from_slice(&vk.key_id.0);
            blob.extend_from_slice(&payload);
            let b64 = encode_base64(&blob);

            note.extend_from_slice(&SIGNATURE_LINE_PREFIX);
            note.extend_from_slice(&vk.key_name);
            note.push(b' ');
            note.extend_from_slice(&b64);
            note.push(b'\n');
        }

        let _ = SIG_TYPE_ED25519; // keep import documentation clear
        Ok(note)
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        &self.vkeys
    }
}

// ---------------------------------------------------------------------------
// RecordingSigner + Out-of-Band SignerHistory Ledger + Fault Class 16
// ---------------------------------------------------------------------------

/// Single immutable record in the out-of-band signer ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedRecord {
    pub origin: Vec<u8>,
    pub tree_size: u64,
    pub root_hash: Hash32,
    pub timestamp_unix_s: u64,
    pub checkpoint_bytes: Vec<u8>,
}

/// Shared out-of-band ledger recording every `(tree_size, root_hash, checkpoint_bytes)` ever signed
/// across crashes, reboots, and reopens.
#[derive(Debug, Default, Clone)]
pub struct SignerHistory {
    records: Rc<RefCell<Vec<SignedRecord>>>,
}

impl SignerHistory {
    /// Creates an empty ledger.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Deep-clones the ledger into an independent `SignerHistory` (for exhaustive crash branching).
    #[must_use]
    pub fn fork_independent(&self) -> Self {
        Self {
            records: Rc::new(RefCell::new(self.records.borrow().clone())),
        }
    }

    /// Appends a signed record to the ledger.
    pub fn push(&self, record: SignedRecord) {
        self.records.borrow_mut().push(record);
    }

    /// Returns a snapshot of all recorded signed checkpoints in chronological signing order.
    #[must_use]
    pub fn records(&self) -> Vec<SignedRecord> {
        self.records.borrow().clone()
    }

    /// Number of signed checkpoints recorded so far.
    #[must_use]
    pub fn len(&self) -> usize {
        self.records.borrow().len()
    }

    /// Returns `true` if no checkpoints have been signed yet.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.records.borrow().is_empty()
    }
}

/// One-shot signer fault for Fault Class 16 (signer error / invalid signature / wrong body).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SignerFault {
    /// Return `Err(StoreError::SignerFailed(...))`.
    ReturnError,
    /// Corrupt a signature byte in the emitted note (must be rejected by self-verify before publish!).
    CorruptSignature,
    /// Emit a validly-signed checkpoint for `tree_size + 1` instead of `tree_size` (must be rejected!).
    WrongTreeSize,
    /// Emit a validly-signed checkpoint for a flipped `root_hash` (must be rejected!).
    WrongRootHash,
}

/// Wrapper implementing [`CheckpointSigner`] that records every signed checkpoint into an
/// out-of-band [`SignerHistory`] and supports injecting [`SignerFault`]s.
#[derive(Clone)]
pub struct RecordingSigner<S: CheckpointSigner> {
    inner: S,
    history: SignerHistory,
    faults: Rc<RefCell<VecDeque<SignerFault>>>,
}

impl<S: CheckpointSigner> RecordingSigner<S> {
    /// Wraps `inner` with the given out-of-band [`SignerHistory`].
    #[must_use]
    pub fn new(inner: S, history: SignerHistory) -> Self {
        Self {
            inner,
            history,
            faults: Rc::new(RefCell::new(VecDeque::new())),
        }
    }

    /// Queues a one-shot [`SignerFault`] to trigger on the next `sign_checkpoint` call.
    pub fn inject_fault(&self, fault: SignerFault) {
        self.faults.borrow_mut().push_back(fault);
    }

    /// Clears all queued signer faults.
    pub fn clear_faults(&self) {
        self.faults.borrow_mut().clear();
    }

    /// Returns a handle to the shared out-of-band [`SignerHistory`].
    #[must_use]
    pub fn history(&self) -> SignerHistory {
        self.history.clone()
    }
}

impl<S: CheckpointSigner> CheckpointSigner for RecordingSigner<S> {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        if let Some(fault) = self.faults.borrow_mut().pop_front() {
            match fault {
                SignerFault::ReturnError => {
                    return Err(StoreError::SignerFailed(
                        "injected signer error".to_string(),
                    ));
                }
                SignerFault::CorruptSignature => {
                    let mut note = self.inner.sign_checkpoint(
                        origin,
                        tree_size,
                        root_hash,
                        timestamp_unix_s,
                    )?;
                    // Corrupt a base64 character inside the last signature line without breaking
                    // UTF-8 or base64 alphabet so verification fails cryptographically.
                    if let Some(pos) = note.len().checked_sub(6) {
                        note[pos] = if note[pos] == b'A' { b'B' } else { b'A' };
                    }
                    // Not recorded as a valid signature in the honest history because the
                    // signature itself is invalid and must never verify.
                    return Ok(note);
                }
                SignerFault::WrongTreeSize => {
                    return self.inner.sign_checkpoint(
                        origin,
                        tree_size.saturating_add(1),
                        root_hash,
                        timestamp_unix_s,
                    );
                }
                SignerFault::WrongRootHash => {
                    let mut bad_root = root_hash;
                    bad_root.0[0] ^= 0xFF;
                    return self.inner.sign_checkpoint(
                        origin,
                        tree_size,
                        bad_root,
                        timestamp_unix_s,
                    );
                }
            }
        }

        let checkpoint_bytes =
            self.inner
                .sign_checkpoint(origin, tree_size, root_hash, timestamp_unix_s)?;
        self.history.push(SignedRecord {
            origin: origin.to_vec(),
            tree_size,
            root_hash,
            timestamp_unix_s,
            checkpoint_bytes: checkpoint_bytes.clone(),
        });
        Ok(checkpoint_bytes)
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        self.inner.required_vkeys()
    }
}

// ---------------------------------------------------------------------------
// Independent Raw-Leaf RFC 9162 Prover (zero tile logic)
// ---------------------------------------------------------------------------

fn raw_lp2(n: usize) -> usize {
    debug_assert!(n >= 2);
    1usize << (usize::BITS - 1 - (n - 1).leading_zeros())
}

fn raw_node_hash<H: HashOracle>(hasher: &H, left: Hash32, right: Hash32) -> Hash32 {
    let mut buf = [0u8; 1 + 2 * HASH_LEN];
    buf[0] = 1u8;
    buf[1..1 + HASH_LEN].copy_from_slice(&left.0);
    buf[1 + HASH_LEN..].copy_from_slice(&right.0);
    hasher.sha256(&buf)
}

/// Independent textbook RFC 9162 §2.1 Merkle Tree Hash, `PATH`, and `SUBPROOF` prover
/// operating directly over raw leaf hashes (no C2SP tile coordinate arithmetic).
pub struct RawMerkleProver<H: HashOracle> {
    hasher: H,
    leaves: Vec<Hash32>,
    /// Memoized `MTH(leaves[lo..hi])` for aligned power-of-two ranges (immutable under append).
    pow2_cache: HashMap<(usize, usize), Hash32>,
}

impl<H: HashOracle> RawMerkleProver<H> {
    /// Creates an empty raw-leaf prover.
    #[must_use]
    pub fn new(hasher: H) -> Self {
        Self {
            hasher,
            leaves: Vec::new(),
            pow2_cache: HashMap::new(),
        }
    }

    /// Creates a raw-leaf prover initialized with `leaves`.
    #[must_use]
    pub fn from_leaves(hasher: H, leaves: Vec<Hash32>) -> Self {
        Self {
            hasher,
            leaves,
            pow2_cache: HashMap::new(),
        }
    }

    /// Appends a single raw entry (`0x00 || entry`) and returns its leaf hash.
    pub fn push_entry(&mut self, entry: &[u8]) -> Hash32 {
        let lh = VerifiedTlogCore::leaf_hash(&self.hasher, entry).expect("valid entry");
        self.leaves.push(lh);
        lh
    }

    /// Returns the number of leaves currently stored.
    #[must_use]
    pub fn len(&self) -> usize {
        self.leaves.len()
    }

    /// Returns `true` if there are no leaves.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    /// Returns the leaf hash at `index`.
    #[must_use]
    pub fn leaf_hash(&self, index: usize) -> Hash32 {
        self.leaves[index]
    }

    /// Computes RFC 9162 `MTH(leaves[lo..hi])`.
    pub fn mth(&mut self, lo: usize, hi: usize) -> Hash32 {
        let n = hi - lo;
        if n == 0 {
            return self.hasher.sha256(&[]);
        }
        if n == 1 {
            return self.leaves[lo];
        }
        if n.is_power_of_two() && lo.is_multiple_of(n) {
            if let Some(&cached) = self.pow2_cache.get(&(lo, hi)) {
                return cached;
            }
            let k = n / 2;
            let l = self.mth(lo, lo + k);
            let r = self.mth(lo + k, hi);
            let h = raw_node_hash(&self.hasher, l, r);
            self.pow2_cache.insert((lo, hi), h);
            return h;
        }
        let k = raw_lp2(n);
        let l = self.mth(lo, lo + k);
        let r = self.mth(lo + k, hi);
        raw_node_hash(&self.hasher, l, r)
    }

    /// Computes the RFC 9162 root hash of `leaves[0..tree_size]`.
    pub fn root(&mut self, tree_size: usize) -> Hash32 {
        self.mth(0, tree_size)
    }

    /// Computes RFC 9162 §2.1.3 inclusion proof `PATH(index, leaves[0..tree_size])`.
    pub fn inclusion_proof(&mut self, tree_size: usize, index: usize) -> Vec<Hash32> {
        assert!(index < tree_size && tree_size <= self.leaves.len());
        let mut out = Vec::new();
        self.inclusion_rec(0, tree_size, index, &mut out);
        out
    }

    fn inclusion_rec(&mut self, lo: usize, hi: usize, index: usize, out: &mut Vec<Hash32>) {
        let n = hi - lo;
        if n <= 1 {
            return;
        }
        let k = raw_lp2(n);
        if index < lo + k {
            self.inclusion_rec(lo, lo + k, index, out);
            out.push(self.mth(lo + k, hi));
        } else {
            self.inclusion_rec(lo + k, hi, index, out);
            out.push(self.mth(lo, lo + k));
        }
    }

    /// Computes RFC 9162 §2.1.4 consistency proof `PROOF(old_size, leaves[0..new_size])`.
    pub fn consistency_proof(&mut self, old_size: usize, new_size: usize) -> Vec<Hash32> {
        assert!(old_size > 0 && old_size <= new_size && new_size <= self.leaves.len());
        let mut out = Vec::new();
        self.consistency_rec(0, new_size, old_size, true, &mut out);
        out
    }

    fn consistency_rec(
        &mut self,
        lo: usize,
        hi: usize,
        m: usize,
        is_complete_old: bool,
        out: &mut Vec<Hash32>,
    ) {
        let n = hi - lo;
        if m == n {
            if !is_complete_old {
                out.push(self.mth(lo, hi));
            }
            return;
        }
        let k = raw_lp2(n);
        if m <= k {
            self.consistency_rec(lo, lo + k, m, is_complete_old, out);
            out.push(self.mth(lo + k, hi));
        } else {
            self.consistency_rec(lo + k, hi, m - k, false, out);
            out.push(self.mth(lo, lo + k));
        }
    }
}

// ---------------------------------------------------------------------------
// Durable Entry Bundle Reader & Concurrent-Reader Public Invariant Checker
// ---------------------------------------------------------------------------

/// Reads all entries `0..tree_size` from canonical C2SP entry bundles under `public_dir`.
pub fn read_all_entries_from_public<F: StoreFs>(
    fs: &F,
    public_dir: &str,
    tree_size: u64,
) -> Result<Vec<Vec<u8>>, String> {
    let mut entries = Vec::with_capacity(tree_size as usize);
    let full = VerifiedTlogCore::tile_full_count(tree_size, 0);
    let partial = VerifiedTlogCore::tile_partial_width(tree_size, 0);

    for idx in 0..full {
        let rel = String::from_utf8(
            VerifiedTlogCore::encode_tile_path(TilePath::EntryBundle {
                index: idx,
                partial_width: None,
            })
            .map_err(|e| format!("encode full bundle path {idx}: {e:?}"))?,
        )
        .map_err(|e| format!("utf8 bundle path: {e}"))?;
        let raw = fs
            .read_file(&format!("{public_dir}/{rel}"), MAX_BUNDLE_BYTES)
            .map_err(|e| format!("read full bundle {rel}: {e}"))?;
        let decoded = VerifiedTlogCore::decode_entry_bundle(&raw, TILE_WIDTH)
            .map_err(|e| format!("decode full bundle {rel}: {e:?}"))?;
        entries.extend(decoded);
    }

    if partial > 0 {
        let rel = String::from_utf8(
            VerifiedTlogCore::encode_tile_path(TilePath::EntryBundle {
                index: full,
                partial_width: Some(partial),
            })
            .map_err(|e| format!("encode partial bundle path {full}.p/{partial}: {e:?}"))?,
        )
        .map_err(|e| format!("utf8 partial bundle path: {e}"))?;
        let raw = fs
            .read_file(&format!("{public_dir}/{rel}"), MAX_BUNDLE_BYTES)
            .map_err(|e| format!("read partial bundle {rel}: {e}"))?;
        let decoded = VerifiedTlogCore::decode_entry_bundle(&raw, usize::from(partial))
            .map_err(|e| format!("decode partial bundle {rel}: {e:?}"))?;
        entries.extend(decoded);
    }

    Ok(entries)
}

/// Checks concurrent-reader safety on `public_dir`:
/// 1. No `.tmp` or `staging` files EVER appear inside `public_dir`.
/// 2. If `public/checkpoint` exists, it verifies cryptographically AND either passes full
///    `audit_log_dir` (when `full_audit == true`) or verifies all right-edge tiles cover
///    `checkpoint.tree_size()` without any missing/corrupt files.
pub fn check_concurrent_reader_public<H: HashOracle, V: SignatureOracle>(
    reader: &SimDiskReader,
    hasher: &H,
    verifier: &V,
    public_dir: &str,
    origin: &[u8],
    required_vkeys: &[VerifierKey],
    full_audit: bool,
) -> Result<(), String> {
    // 1. Ensure staging never leaks into public/.
    let pub_files = reader.list_all_files_under(public_dir);
    for path in pub_files.keys() {
        if path.ends_with(".tmp") || path.contains("/staging/") {
            return Err(format!("staging/temp file leaked into public/: '{path}'"));
        }
    }

    // 2. If public/checkpoint exists, every tile/bundle it references must exist & verify cleanly.
    let cp_path = format!("{public_dir}/checkpoint");
    if reader
        .exists(&cp_path)
        .map_err(|e| format!("exists checkpoint: {e}"))?
    {
        if full_audit {
            audit_log_dir(reader, hasher, verifier, public_dir, origin, required_vkeys)
                .map_err(|e| format!("concurrent reader audit_log_dir failed: {e}"))?;
        } else {
            let raw_cp = reader
                .read_file(&cp_path, MAX_NOTE_BYTES)
                .map_err(|e| format!("read checkpoint: {e}"))?;
            let vc = VerifiedTlogCore::verify_checkpoint_note(
                hasher,
                verifier,
                &raw_cp,
                origin,
                required_vkeys,
            )
            .map_err(|e| format!("concurrent reader verify_checkpoint_note failed: {e:?}"))?;
            let (sz, root) = (vc.tree_size(), vc.root_hash());
            if sz > 0 {
                // Verify an inclusion proof for the rightmost leaf `sz - 1` and leaf `0` from tiles!
                tlog_store::build_inclusion_proof_from_tiles(
                    reader, hasher, public_dir, sz, root, 0,
                )
                .map_err(|e| format!("concurrent reader inclusion(0, {sz}) failed: {e}"))?;
                tlog_store::build_inclusion_proof_from_tiles(
                    reader,
                    hasher,
                    public_dir,
                    sz,
                    root,
                    sz - 1,
                )
                .map_err(|e| {
                    format!("concurrent reader inclusion({}, {sz}) failed: {e}", sz - 1)
                })?;
            }
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Signer-History Non-Equivocation & Durability Oracle
// ---------------------------------------------------------------------------

/// Verifies all 3 signer-history oracle invariants against the recovered `public_dir`:
/// 1. Every `(tree_size, root_hash)` ever recorded in `history` verifies cleanly and forms
///    **one single prefix chain** (verified via `VerifiedTlogCore::verify_consistency` +
///    `VerifiedTlogCore::witness_advance` — zero equivocation!).
/// 2. Every acknowledged append `(index, bytes)` is present at its exact index with identical bytes.
/// 3. Every unacknowledged append `(index, bytes)` is either absent or present at its exact assigned
///    index, unaltered.
#[allow(clippy::too_many_arguments)]
pub fn check_signer_history_oracle<F: StoreFs, H: HashOracle, V: SignatureOracle>(
    fs: &F,
    hasher: &H,
    verifier: &V,
    public_dir: &str,
    origin: &[u8],
    required_vkeys: &[VerifierKey],
    history: &[SignedRecord],
    acked_entries: &[(u64, Vec<u8>)],
    unacked_entries: &[(u64, Vec<u8>)],
) -> Result<(), String> {
    // 1. Verify every checkpoint ever signed and detect equal-size equivocation via witness_advance.
    let mut by_size: BTreeMap<u64, VerifiedCheckpoint<H, V>> = BTreeMap::new();
    for (idx, rec) in history.iter().enumerate() {
        let vc = VerifiedTlogCore::verify_checkpoint_note(
            hasher,
            verifier,
            &rec.checkpoint_bytes,
            origin,
            required_vkeys,
        )
        .map_err(|e| format!("history[{idx}] failed verify_checkpoint_note: {e:?}"))?;
        if vc.tree_size() != rec.tree_size || vc.root_hash() != rec.root_hash {
            return Err(format!(
                "history[{idx}] body mismatch: recorded ({}, {:?}), parsed ({}, {:?})",
                rec.tree_size,
                rec.root_hash,
                vc.tree_size(),
                vc.root_hash()
            ));
        }

        if let Some(existing) = by_size.get(&vc.tree_size()) {
            if existing.root_hash() != vc.root_hash() {
                // Confirm VerifiedTlogCore::witness_advance reports RootMismatchAtEqualSize!
                let mut w =
                    VerifiedTlogCore::witness_init(hasher, verifier, origin, required_vkeys);
                VerifiedTlogCore::witness_advance(hasher, &mut w, existing, &[])
                    .map_err(|e| format!("witness_advance(existing) unexpected err: {e:?}"))?;
                let eq_err = VerifiedTlogCore::witness_advance(hasher, &mut w, &vc, &[]);
                return Err(format!(
                    "EQUIVOCATION at tree_size={}: witness_advance={eq_err:?}",
                    vc.tree_size()
                ));
            }
        } else {
            by_size.insert(vc.tree_size(), vc);
        }
    }

    // 2. Inspect public/checkpoint on recovered disk.
    let cp_path = format!("{public_dir}/checkpoint");
    let cp_exists = fs
        .exists(&cp_path)
        .map_err(|e| format!("exists({cp_path}): {e}"))?;

    let (disk_size, disk_root) = if cp_exists {
        let raw = fs
            .read_file(&cp_path, MAX_NOTE_BYTES)
            .map_err(|e| format!("read({cp_path}): {e}"))?;
        let vc = VerifiedTlogCore::verify_checkpoint_note(
            hasher,
            verifier,
            &raw,
            origin,
            required_vkeys,
        )
        .map_err(|e| format!("public/checkpoint failed verification: {e:?}"))?;
        (vc.tree_size(), vc.root_hash())
    } else {
        (0, hasher.sha256(&[]))
    };

    if let Some((&max_signed_size, max_vc)) = by_size.iter().next_back() {
        if disk_size < max_signed_size {
            return Err(format!(
                "recovered disk tree_size={disk_size} is behind signed history max_size={max_signed_size} (rollback / lost durability!)"
            ));
        }
        if disk_size == max_signed_size && disk_root != max_vc.root_hash() {
            return Err(format!(
                "recovered disk root at tree_size={disk_size} disagrees with signed history root!"
            ));
        }
    } else if cp_exists && disk_size > 0 {
        return Err(format!(
            "public/checkpoint exists at tree_size={disk_size} with empty signer history"
        ));
    }

    // 3. Load all durable entries `0..disk_size`, build raw-leaf prover, and verify single prefix chain!
    let durable_entries = read_all_entries_from_public(fs, public_dir, disk_size)?;
    let mut prover = RawMerkleProver::new(Sha256OracleAdapter(hasher));
    for entry in &durable_entries {
        prover.push_entry(entry);
    }
    if prover.root(disk_size as usize) != disk_root {
        return Err(format!(
            "durable entry bundles root disagrees with public/checkpoint root at tree_size={disk_size}"
        ));
    }

    // Step VerifiedTlogCore::witness_advance sequentially across EVERY unique signed checkpoint!
    let mut witness = VerifiedTlogCore::witness_init(hasher, verifier, origin, required_vkeys);
    for (&sz, vc) in &by_size {
        if sz > disk_size {
            return Err(format!(
                "signed checkpoint size={sz} exceeds recovered disk_size={disk_size}"
            ));
        }
        if witness.last_tree_size() == 0 {
            if sz > 0 && prover.root(sz as usize) != vc.root_hash() {
                return Err(format!(
                    "signed checkpoint at tree_size={sz} disagrees with durable prefix root"
                ));
            }
            VerifiedTlogCore::witness_advance(hasher, &mut witness, vc, &[])
                .map_err(|e| format!("witness_advance(0 -> {sz}) failed: {e:?}"))?;
        } else {
            let proof = prover.consistency_proof(witness.last_tree_size() as usize, sz as usize);
            VerifiedTlogCore::verify_consistency(
                hasher,
                witness.last_tree_size(),
                sz,
                witness.last_root_hash(),
                vc.root_hash(),
                &proof,
            )
            .map_err(|e| {
                format!(
                    "verify_consistency({} -> {sz}) failed: {e:?}",
                    witness.last_tree_size()
                )
            })?;
            VerifiedTlogCore::witness_advance(hasher, &mut witness, vc, &proof).map_err(|e| {
                format!(
                    "witness_advance({} -> {sz}) failed: {e:?}",
                    witness.last_tree_size()
                )
            })?;
        }

        // Also verify tile-based consistency proof from `(sz, vc.root_hash())` to `(disk_size, disk_root)`.
        if sz > 0 && disk_size > 0 {
            let tile_proof = build_consistency_proof_from_tiles(
                fs,
                hasher,
                public_dir,
                sz,
                disk_size,
                vc.root_hash(),
                disk_root,
            )
            .map_err(|e| {
                format!("build_consistency_proof_from_tiles({sz} -> {disk_size}) failed: {e}")
            })?;
            VerifiedTlogCore::verify_consistency(
                hasher,
                sz,
                disk_size,
                vc.root_hash(),
                disk_root,
                &tile_proof,
            )
            .map_err(|e| format!("tile verify_consistency({sz} -> {disk_size}) failed: {e:?}"))?;
        }
    }

    // 4. Every acknowledged append must be present at its exact index with identical bytes.
    for (idx, expected) in acked_entries {
        let Some(actual) = durable_entries.get(*idx as usize) else {
            return Err(format!(
                "acknowledged entry at index {idx} is MISSING (recovered disk_size={disk_size})"
            ));
        };
        if actual != expected {
            return Err(format!(
                "acknowledged entry at index {idx} was ALTERED (expected {}B, got {}B)",
                expected.len(),
                actual.len()
            ));
        }
    }

    // 5. Every unacknowledged append is either absent or present at its exact assigned index, unaltered.
    for (idx, expected) in unacked_entries {
        if let Some(actual) = durable_entries.get(*idx as usize) {
            if actual != expected {
                return Err(format!(
                    "unacknowledged entry at index {idx} was CORRUPTED/ALTERED"
                ));
            }
        }
    }

    let _ = WitnessError::RootMismatchAtEqualSize;
    Ok(())
}

/// Panicking wrapper around [`check_signer_history_oracle`].
#[allow(clippy::too_many_arguments)]
pub fn assert_signer_history_oracle<F: StoreFs, H: HashOracle, V: SignatureOracle>(
    fs: &F,
    hasher: &H,
    verifier: &V,
    public_dir: &str,
    origin: &[u8],
    required_vkeys: &[VerifierKey],
    history: &[SignedRecord],
    acked_entries: &[(u64, Vec<u8>)],
    unacked_entries: &[(u64, Vec<u8>)],
) {
    if let Err(msg) = check_signer_history_oracle(
        fs,
        hasher,
        verifier,
        public_dir,
        origin,
        required_vkeys,
        history,
        acked_entries,
        unacked_entries,
    ) {
        panic!("signer-history oracle FAILED: {msg}");
    }
}

struct Sha256OracleAdapter<'a, H: HashOracle>(&'a H);

impl<H: HashOracle> HashOracle for Sha256OracleAdapter<'_, H> {
    fn sha256(&self, data: &[u8]) -> Hash32 {
        self.0.sha256(data)
    }
}
