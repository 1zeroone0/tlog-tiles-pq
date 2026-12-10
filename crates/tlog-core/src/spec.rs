//! Locked mathematical specification for `tlog-tiles-pq`.
//!
//! Inherited vocabulary:
//! - C2SP `tlog-tiles`, `signed-note`, `tlog-checkpoint`, `tlog-cosignature`
//! - RFC 9162 §2.1 (Merkle Tree Hash, inclusion & consistency proofs)
//! - FIPS 204 (ML-DSA-44 `0x06`) & RFC 8032 (Ed25519 `0x01`)
//!
//! Zero axioms: cryptographic soundness is stated by finite-set collision extraction
//! (`spec_collision_between`), preventing vacuous pigeonhole discharges.

use core::marker::PhantomData;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Wire Constants (C2SP / RFC 9162 / FIPS 204 / RFC 8032)
// ---------------------------------------------------------------------------

pub const TILE_WIDTH: usize = 256;
pub const HASH_LEN: usize = 32;
pub const KEY_ID_LEN: usize = 4;
pub const FULL_HASH_TILE_BYTES: usize = 256 * 32;

/// Maximum syntactically valid `<L>` in `tile/<L>/<N>[.p/<W>]` (c2sp.org/tlog-tiles).
pub const MAX_TILE_LEVEL_SYNTAX: u8 = 63;

/// Maximum tile level that can exist for any `u64` tree size (`256^8 == 2^64`).
pub const MAX_TILE_LEVEL_U64: u8 = 7;

/// Maximum single entry length in a `u16` big-endian entry bundle.
pub const MAX_ENTRY_BYTES: usize = 65_535;

/// Maximum byte size of a full 256-entry bundle (`256 * (2 + 65_535)`).
pub const MAX_BUNDLE_BYTES: usize = 256 * (2 + 65_535);

/// Maximum signed-note size and signature count (reject above cap, never truncate).
pub const MAX_NOTE_BYTES: usize = 256 * 1024;
pub const MAX_SIGNATURES: usize = 64;

/// Maximum byte length of a C2SP log origin or cosigner name (`opaque<1..2^8-1>`).
pub const MAX_ORIGIN_OR_COSIGNER_NAME_BYTES: usize = 255;

/// C2SP assigned signature type identifier bytes supported in v0.1.
pub const SIG_TYPE_ED25519: u8 = 0x01;
pub const SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG: u8 = 0x06;

pub const ED25519_PUBLIC_KEY_LEN: usize = 32;
pub const ED25519_SIGNATURE_LEN: usize = 64;

pub const ML_DSA_44_PUBLIC_KEY_LEN: usize = 1312;
pub const ML_DSA_44_SIGNATURE_LEN: usize = 2420;
pub const ML_DSA_44_TIMESTAMP_LEN: usize = 8;
pub const ML_DSA_44_COSIG_PAYLOAD_LEN: usize = 8 + 2420;

/// Fixed 12-byte domain label for `CosignedSubtree` (`"subtree/v1\n\0"`).
pub const COSIGNED_SUBTREE_LABEL: [u8; 12] = [
    b's', b'u', b'b', b't', b'r', b'e', b'e', b'/', b'v', b'1', b'\n', 0u8,
];

/// UTF-8 em-dash `U+2014` followed by ASCII space (`"— "`).
pub const SIGNATURE_LINE_PREFIX: [u8; 4] = [0xE2, 0x80, 0x94, 0x20];

// ---------------------------------------------------------------------------
// Boundary Types (Public Wire & State Vocabulary)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Hash32(pub [u8; 32]);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KeyId(pub [u8; 4]);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SignatureType {
    Ed25519,
    MlDsa44CheckpointCosig,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TilePath {
    HashTile {
        level: u8,
        index: u64,
        partial_width: Option<u8>,
    },
    EntryBundle {
        index: u64,
        partial_width: Option<u8>,
    },
}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckpointBody {
    pub origin: Vec<u8>,
    pub tree_size: u64,
    pub root_hash: Hash32,
    pub extension_lines: Vec<Vec<u8>>,
}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignatureLine {
    pub key_name: Vec<u8>,
    pub key_id: KeyId,
    pub payload: Vec<u8>,
}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedCheckpoint {
    pub body: CheckpointBody,
    pub signatures: Vec<SignatureLine>,
}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifierKey {
    pub key_name: Vec<u8>,
    pub key_id: KeyId,
    pub sig_type: SignatureType,
    pub public_key: Vec<u8>,
}

/// Extensional (value-level) equality on `VerifierKey` (ignoring `Vec` capacity).
pub open spec fn spec_vkey_eq(a: VerifierKey, b: VerifierKey) -> bool {
    a.key_name@ == b.key_name@
        && a.key_id == b.key_id
        && a.sig_type == b.sig_type
        && a.public_key@ == b.public_key@
}

/// Extensional (value-level) equality on sequences of `VerifierKey`.
pub open spec fn spec_vkeys_eq(a: Seq<VerifierKey>, b: Seq<VerifierKey>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> spec_vkey_eq(a[i], b[i])
}

/// Sealed capability token: can only be constructed inside `tlog-core` after policy verification
/// under the exact `(H, S)` hash and signature oracle types and `verified_vkeys` policy.
pub struct VerifiedCheckpoint<H, S> {
    origin: Vec<u8>,
    verified_vkeys: Vec<VerifierKey>,
    tree_size: u64,
    root_hash: Hash32,
    min_cosig_timestamp: Option<u64>,
    _oracles: PhantomData<(H, S)>,
}

impl<H, S> VerifiedCheckpoint<H, S> {
    #[allow(dead_code)]
    pub(crate) fn new_verified(
        origin: Vec<u8>,
        verified_vkeys: Vec<VerifierKey>,
        tree_size: u64,
        root_hash: Hash32,
        min_cosig_timestamp: Option<u64>,
    ) -> (out: Self)
        ensures
            out.spec_origin() == origin@,
            out.spec_verified_vkeys() == verified_vkeys@,
            out.spec_tree_size() == tree_size,
            out.spec_root_hash() == root_hash,
            out.spec_min_cosig_timestamp() == min_cosig_timestamp,
    {
        VerifiedCheckpoint {
            origin,
            verified_vkeys,
            tree_size,
            root_hash,
            min_cosig_timestamp,
            _oracles: PhantomData,
        }
    }

    pub closed spec fn spec_origin(&self) -> Seq<u8> {
        self.origin@
    }

    pub closed spec fn spec_verified_vkeys(&self) -> Seq<VerifierKey> {
        self.verified_vkeys@
    }

    pub closed spec fn spec_tree_size(&self) -> u64 {
        self.tree_size
    }

    pub closed spec fn spec_root_hash(&self) -> Hash32 {
        self.root_hash
    }

    pub closed spec fn spec_min_cosig_timestamp(&self) -> Option<u64> {
        self.min_cosig_timestamp
    }

    pub fn origin(&self) -> (out: &[u8])
        ensures
            out@ == self.spec_origin(),
    {
        self.origin.as_slice()
    }

    pub fn verified_vkeys(&self) -> (out: &[VerifierKey])
        ensures
            out@ == self.spec_verified_vkeys(),
    {
        self.verified_vkeys.as_slice()
    }

    pub fn tree_size(&self) -> (out: u64)
        ensures
            out == self.spec_tree_size(),
    {
        self.tree_size
    }

    pub fn root_hash(&self) -> (out: Hash32)
        ensures
            out == self.spec_root_hash(),
    {
        self.root_hash
    }

    pub fn min_cosig_timestamp(&self) -> (out: Option<u64>)
        ensures
            out == self.spec_min_cosig_timestamp(),
    {
        self.min_cosig_timestamp
    }
}

/// Sealed monotonic non-equivocation state for one `(witness, log_origin, required_vkeys, H, S)`.
pub struct WitnessState<H, S> {
    origin: Vec<u8>,
    required_vkeys: Vec<VerifierKey>,
    last_tree_size: u64,
    last_root_hash: Hash32,
    _oracles: PhantomData<(H, S)>,
}

impl<H, S> WitnessState<H, S> {
    #[allow(dead_code)]
    pub(crate) fn new_state(
        origin: Vec<u8>,
        required_vkeys: Vec<VerifierKey>,
        last_tree_size: u64,
        last_root_hash: Hash32,
    ) -> (out: Self)
        ensures
            out.spec_origin() == origin@,
            out.spec_required_vkeys() == required_vkeys@,
            out.spec_last_tree_size() == last_tree_size,
            out.spec_last_root_hash() == last_root_hash,
    {
        WitnessState {
            origin,
            required_vkeys,
            last_tree_size,
            last_root_hash,
            _oracles: PhantomData,
        }
    }

    #[allow(dead_code)]
    pub(crate) fn set_tip(&mut self, tree_size: u64, root_hash: Hash32)
        ensures
            final(self).spec_origin() == old(self).spec_origin(),
            final(self).spec_required_vkeys() == old(self).spec_required_vkeys(),
            final(self).spec_last_tree_size() == tree_size,
            final(self).spec_last_root_hash() == root_hash,
    {
        self.last_tree_size = tree_size;
        self.last_root_hash = root_hash;
    }

    pub closed spec fn spec_origin(&self) -> Seq<u8> {
        self.origin@
    }

    pub closed spec fn spec_required_vkeys(&self) -> Seq<VerifierKey> {
        self.required_vkeys@
    }

    pub closed spec fn spec_last_tree_size(&self) -> u64 {
        self.last_tree_size
    }

    pub closed spec fn spec_last_root_hash(&self) -> Hash32 {
        self.last_root_hash
    }

    pub fn origin(&self) -> (out: &[u8])
        ensures
            out@ == self.spec_origin(),
    {
        self.origin.as_slice()
    }

    pub fn required_vkeys(&self) -> (out: &[VerifierKey])
        ensures
            out@ == self.spec_required_vkeys(),
    {
        self.required_vkeys.as_slice()
    }

    pub fn last_tree_size(&self) -> (out: u64)
        ensures
            out == self.spec_last_tree_size(),
    {
        self.last_tree_size
    }

    pub fn last_root_hash(&self) -> (out: Hash32)
        ensures
            out == self.spec_last_root_hash(),
    {
        self.last_root_hash
    }
}

/// Compact O(log n) right-edge Merkle frontier (canonical power-of-two subtree peaks, <= 64).
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Frontier {
    pub tree_size: u64,
    pub hashes: Vec<Hash32>,
}

// ---------------------------------------------------------------------------
// Cryptographic Abstraction (Uninterpreted Oracles + Finite Collision Sets)
// ---------------------------------------------------------------------------

/// Uninterpreted SHA-256 oracle. Real `tlog-crypto` instantiates this with FIPS 180-4 SHA-256.
pub uninterp spec fn spec_sha256(data: Seq<u8>) -> Hash32;

/// Uninterpreted signature verification oracle over exact signature type, public key, and message bytes.
pub uninterp spec fn spec_sig_valid(
    sig_type: SignatureType,
    public_key: Seq<u8>,
    message: Seq<u8>,
    raw_signature: Seq<u8>,
) -> bool;

/// Collision restricted to two finite, input-determined preimage sets (immune to pigeonhole cheats).
pub open spec fn spec_collision_between(a: Set<Seq<u8>>, b: Set<Seq<u8>>) -> bool {
    exists|x: Seq<u8>, y: Seq<u8>|
        a.contains(x) && b.contains(y) && x != y && spec_sha256(x) == spec_sha256(y)
}

/// RFC 9162 §2.1 empty tree hash: `SHA-256("")`.
pub open spec fn spec_empty_root() -> Hash32 {
    spec_sha256(Seq::<u8>::empty())
}

/// RFC 9162 §2.1 leaf hash preimage & digest: `0x00 || entry`.
pub open spec fn spec_leaf_preimage(entry: Seq<u8>) -> Seq<u8> {
    seq![0u8] + entry
}

pub open spec fn spec_leaf_hash(entry: Seq<u8>) -> Hash32 {
    spec_sha256(spec_leaf_preimage(entry))
}

/// RFC 9162 §2.1 interior node preimage & digest: `0x01 || left || right`.
pub open spec fn spec_node_preimage(left: Hash32, right: Hash32) -> Seq<u8> {
    seq![1u8] + left.0@ + right.0@
}

pub open spec fn spec_node_hash(left: Hash32, right: Hash32) -> Hash32 {
    spec_sha256(spec_node_preimage(left, right))
}

// ---------------------------------------------------------------------------
// RFC 9162 Merkle Tree Hash, Ghost Provers, Verifiers, Frontier & Tiles
// ---------------------------------------------------------------------------

pub open spec fn spec_is_pow2(n: nat) -> bool
    decreases n,
{
    if n == 0 {
        false
    } else if n == 1 {
        true
    } else if n % 2 == 0 {
        spec_is_pow2((n / 2) as nat)
    } else {
        false
    }
}

/// Largest power of two strictly less than `n` (defined for `n >= 2`; returns `1` for `n <= 2`).
pub open spec fn spec_lp2(n: nat) -> nat
    decreases n,
{
    if n <= 2 {
        1
    } else {
        2 * spec_lp2(((n + 1) / 2) as nat)
    }
}

/// RFC 9162 Merkle Tree Hash over `leaf_hashes[lo..hi]` (index-range form avoids slice extensionality).
pub open spec fn spec_mth(leaf_hashes: Seq<Hash32>, lo: nat, hi: nat) -> Hash32
    decreases hi - lo,
{
    if lo >= hi || hi > leaf_hashes.len() {
        spec_empty_root()
    } else if hi - lo == 1 {
        leaf_hashes[lo as int]
    } else {
        let k = spec_lp2((hi - lo) as nat);
        if k == 0 || k >= hi - lo {
            spec_empty_root()
        } else {
            spec_node_hash(
                spec_mth(leaf_hashes, lo, lo + k),
                spec_mth(leaf_hashes, lo + k, hi),
            )
        }
    }
}

pub open spec fn spec_root(leaf_hashes: Seq<Hash32>) -> Hash32 {
    spec_mth(leaf_hashes, 0, leaf_hashes.len())
}

/// Finite set of interior-node preimages computed in the honest tree `leaf_hashes[lo..hi]`.
pub open spec fn spec_tree_preimages(leaf_hashes: Seq<Hash32>, lo: nat, hi: nat) -> Set<Seq<u8>>
    decreases hi - lo,
{
    if lo >= hi || hi > leaf_hashes.len() || hi - lo == 1 {
        Set::empty()
    } else {
        let k = spec_lp2((hi - lo) as nat);
        if k == 0 || k >= hi - lo {
            Set::empty()
        } else {
            let l = spec_mth(leaf_hashes, lo, lo + k);
            let r = spec_mth(leaf_hashes, lo + k, hi);
            spec_tree_preimages(leaf_hashes, lo, lo + k)
                .union(spec_tree_preimages(leaf_hashes, lo + k, hi))
                .insert(spec_node_preimage(l, r))
        }
    }
}

/// RFC 9162 §2.1.3 ghost inclusion prover (`PATH`).
pub open spec fn spec_incl_path(leaf_hashes: Seq<Hash32>, lo: nat, hi: nat, index: nat) -> Seq<Hash32>
    decreases hi - lo,
{
    if lo >= hi || hi > leaf_hashes.len() || index < lo || index >= hi || hi - lo == 1 {
        Seq::empty()
    } else {
        let k = spec_lp2((hi - lo) as nat);
        if k == 0 || k >= hi - lo {
            Seq::empty()
        } else if index < lo + k {
            spec_incl_path(leaf_hashes, lo, lo + k, index).push(spec_mth(leaf_hashes, lo + k, hi))
        } else {
            spec_incl_path(leaf_hashes, lo + k, hi, index).push(spec_mth(leaf_hashes, lo, lo + k))
        }
    }
}

/// RFC 9162 §2.1.3 recursive inclusion-proof root reconstruction.
pub open spec fn spec_inclusion_root(
    index: nat,
    tree_size: nat,
    leaf_hash: Hash32,
    proof: Seq<Hash32>,
) -> Option<Hash32>
    decreases tree_size,
{
    if tree_size == 0 || index >= tree_size {
        None
    } else if tree_size == 1 {
        if proof.len() == 0 {
            Some(leaf_hash)
        } else {
            None
        }
    } else if proof.len() == 0 {
        None
    } else {
        let k = spec_lp2(tree_size);
        if k == 0 || k >= tree_size {
            None
        } else {
            let sibling = proof.last();
            let rest = proof.drop_last();
            if index < k {
                match spec_inclusion_root(index, k, leaf_hash, rest) {
                    Some(left_hash) => Some(spec_node_hash(left_hash, sibling)),
                    None => None,
                }
            } else {
                match spec_inclusion_root((index - k) as nat, (tree_size - k) as nat, leaf_hash, rest) {
                    Some(right_hash) => Some(spec_node_hash(sibling, right_hash)),
                    None => None,
                }
            }
        }
    }
}

/// Finite set of interior-node preimages computed while verifying an inclusion proof.
pub open spec fn spec_inclusion_preimages(
    index: nat,
    tree_size: nat,
    leaf_hash: Hash32,
    proof: Seq<Hash32>,
) -> Set<Seq<u8>>
    decreases tree_size,
{
    if tree_size <= 1 || index >= tree_size || proof.len() == 0 {
        Set::empty()
    } else {
        let k = spec_lp2(tree_size);
        if k == 0 || k >= tree_size {
            Set::empty()
        } else {
            let sibling = proof.last();
            let rest = proof.drop_last();
            if index < k {
                let sub = spec_inclusion_preimages(index, k, leaf_hash, rest);
                match spec_inclusion_root(index, k, leaf_hash, rest) {
                    Some(left_hash) => sub.insert(spec_node_preimage(left_hash, sibling)),
                    None => sub,
                }
            } else {
                let sub = spec_inclusion_preimages((index - k) as nat, (tree_size - k) as nat, leaf_hash, rest);
                match spec_inclusion_root((index - k) as nat, (tree_size - k) as nat, leaf_hash, rest) {
                    Some(right_hash) => sub.insert(spec_node_preimage(sibling, right_hash)),
                    None => sub,
                }
            }
        }
    }
}

/// RFC 9162 §2.1.4 ghost consistency prover (`SUBPROOF`).
pub open spec fn spec_cons_proof(
    leaf_hashes: Seq<Hash32>,
    lo: nat,
    hi: nat,
    m: nat,
    is_complete_old: bool,
) -> Seq<Hash32>
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if lo >= hi || hi > leaf_hashes.len() || m == 0 || m > n {
        Seq::empty()
    } else if m == n {
        if is_complete_old {
            Seq::empty()
        } else {
            seq![spec_mth(leaf_hashes, lo, hi)]
        }
    } else {
        let k = spec_lp2(n);
        if k == 0 || k >= n {
            Seq::empty()
        } else if m <= k {
            spec_cons_proof(leaf_hashes, lo, lo + k, m, is_complete_old)
                .push(spec_mth(leaf_hashes, lo + k, hi))
        } else {
            spec_cons_proof(leaf_hashes, lo + k, hi, (m - k) as nat, false)
                .push(spec_mth(leaf_hashes, lo, lo + k))
        }
    }
}

/// RFC 9162 §2.1.4 recursive consistency-proof reconstruction (`SUBPROOF`).
pub open spec fn spec_consistency_sub(
    old_size: nat,
    new_size: nat,
    is_complete_old: bool,
    known_old_root: Hash32,
    proof: Seq<Hash32>,
) -> Option<(Hash32, Hash32)>
    decreases new_size,
{
    if old_size == 0 || old_size > new_size {
        None
    } else if old_size == new_size {
        if is_complete_old {
            if proof.len() == 0 {
                Some((known_old_root, known_old_root))
            } else {
                None
            }
        } else if proof.len() == 1 {
            Some((proof[0], proof[0]))
        } else {
            None
        }
    } else if proof.len() == 0 {
        None
    } else {
        let k = spec_lp2(new_size);
        if k == 0 || k >= new_size {
            None
        } else {
            let sibling = proof.last();
            let rest = proof.drop_last();
            if old_size <= k {
                match spec_consistency_sub(old_size, k, is_complete_old, known_old_root, rest) {
                    Some((o, l)) => Some((o, spec_node_hash(l, sibling))),
                    None => None,
                }
            } else {
                match spec_consistency_sub(
                    (old_size - k) as nat,
                    (new_size - k) as nat,
                    false,
                    known_old_root,
                    rest,
                ) {
                    Some((o_r, r)) => Some((spec_node_hash(sibling, o_r), spec_node_hash(sibling, r))),
                    None => None,
                }
            }
        }
    }
}

/// Finite set of interior-node preimages computed while verifying a consistency proof.
pub open spec fn spec_consistency_preimages(
    old_size: nat,
    new_size: nat,
    is_complete_old: bool,
    known_old_root: Hash32,
    proof: Seq<Hash32>,
) -> Set<Seq<u8>>
    decreases new_size,
{
    if old_size == 0 || old_size >= new_size || proof.len() == 0 {
        Set::empty()
    } else {
        let k = spec_lp2(new_size);
        if k == 0 || k >= new_size {
            Set::empty()
        } else {
            let sibling = proof.last();
            let rest = proof.drop_last();
            if old_size <= k {
                let sub = spec_consistency_preimages(old_size, k, is_complete_old, known_old_root, rest);
                match spec_consistency_sub(old_size, k, is_complete_old, known_old_root, rest) {
                    Some((_, l)) => sub.insert(spec_node_preimage(l, sibling)),
                    None => sub,
                }
            } else {
                let sub = spec_consistency_preimages(
                    (old_size - k) as nat,
                    (new_size - k) as nat,
                    false,
                    known_old_root,
                    rest,
                );
                match spec_consistency_sub(
                    (old_size - k) as nat,
                    (new_size - k) as nat,
                    false,
                    known_old_root,
                    rest,
                ) {
                    Some((o_r, r)) => sub
                        .insert(spec_node_preimage(sibling, o_r))
                        .insert(spec_node_preimage(sibling, r)),
                    None => sub,
                }
            }
        }
    }
}

pub open spec fn spec_consistency_valid(
    old_size: nat,
    new_size: nat,
    old_root: Hash32,
    new_root: Hash32,
    proof: Seq<Hash32>,
) -> bool {
    0 < old_size && old_size <= new_size
        && spec_consistency_sub(old_size, new_size, true, old_root, proof)
            == Some((old_root, new_root))
}

/// Canonical power-of-two subtree peaks of `leaf_hashes[lo..hi]` (leftmost largest peak first).
pub open spec fn spec_frontier(leaf_hashes: Seq<Hash32>, lo: nat, hi: nat) -> Seq<Hash32>
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if lo >= hi || hi > leaf_hashes.len() {
        Seq::empty()
    } else if spec_is_pow2(n) {
        seq![spec_mth(leaf_hashes, lo, hi)]
    } else {
        let k = spec_lp2(n);
        if k == 0 || k >= n {
            Seq::empty()
        } else {
            seq![spec_mth(leaf_hashes, lo, lo + k)] + spec_frontier(leaf_hashes, lo + k, hi)
        }
    }
}

/// Folds canonical peaks right-to-left (`node(h0, node(h1, ...))`), matching `spec_mth`.
pub open spec fn spec_frontier_root(hashes: Seq<Hash32>) -> Hash32
    decreases hashes.len(),
{
    if hashes.len() == 0 {
        spec_empty_root()
    } else if hashes.len() == 1 {
        hashes[0]
    } else {
        spec_node_hash(hashes[0], spec_frontier_root(hashes.drop_first()))
    }
}

/// `256^level` in `nat` (no `u64` shift overflow).
pub open spec fn spec_pow256(level: nat) -> nat
    decreases level,
{
    if level == 0 {
        1
    } else {
        256 * spec_pow256((level - 1) as nat)
    }
}

/// Number of full 256-hash tiles at `level` for a tree of `tree_size` leaves.
pub open spec fn spec_tile_count(tree_size: nat, level: nat) -> nat {
    tree_size / spec_pow256(level + 1)
}

/// Width (`0..=255`) of the rightmost partial tile at `level` (`0` means no partial tile exists).
pub open spec fn spec_tile_width(tree_size: nat, level: nat) -> nat {
    (tree_size / spec_pow256(level)) % 256
}

/// Hash entry `entry_idx` (`0..256`) inside tile `(level, tile_index)`.
/// Returns `None` if the entry lies past `leaf_hashes.len()`.
pub open spec fn spec_tile_entry_hash(
    leaf_hashes: Seq<Hash32>,
    level: nat,
    tile_index: nat,
    entry_idx: nat,
) -> Option<Hash32> {
    let span = spec_pow256(level);
    let lo = (tile_index * 256 + entry_idx) * span;
    let hi = lo + span;
    if hi <= leaf_hashes.len() {
        Some(spec_mth(leaf_hashes, lo, hi))
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Canonical Encoders (Integer, Hex, Base64, Tile Paths, Entry Bundles, Notes)
// ---------------------------------------------------------------------------

/// Big-endian 8-byte encoding using `/ 256 % 256` (avoids bit-vector solver friction).
pub open spec fn spec_u64_be(x: u64) -> Seq<u8> {
    let n = x as nat;
    seq![
        ((n / 0x100_0000_0000_0000) % 256) as u8,
        ((n / 0x1_0000_0000_0000) % 256) as u8,
        ((n / 0x100_0000_0000) % 256) as u8,
        ((n / 0x1_0000_0000) % 256) as u8,
        ((n / 0x100_0000) % 256) as u8,
        ((n / 0x1_0000) % 256) as u8,
        ((n / 256) % 256) as u8,
        (n % 256) as u8,
    ]
}

/// Canonical ASCII decimal encoding (`0` -> `"0"`, no leading zeros, no `+`).
pub open spec fn spec_dec_nat(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(b'0' as nat + n) as u8]
    } else {
        spec_dec_nat((n / 10) as nat).push((b'0' as nat + (n % 10)) as u8)
    }
}

/// 3-digit zero-padded ASCII decimal (`0..1000`).
pub open spec fn spec_dec3(n: nat) -> Seq<u8> {
    seq![
        (b'0' as nat + ((n / 100) % 10)) as u8,
        (b'0' as nat + ((n / 10) % 10)) as u8,
        (b'0' as nat + (n % 10)) as u8,
    ]
}

/// Canonical C2SP `x`-prefixed base-1000 tile index path (`0` -> `"000"`, `1234067` -> `"x001/x234/067"`).
pub open spec fn spec_encode_tile_index_prefix(n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        spec_encode_tile_index_prefix((n / 1000) as nat) + seq![b'x'] + spec_dec3(n % 1000) + seq![b'/']
    }
}

pub open spec fn spec_encode_tile_index(n: u64) -> Seq<u8> {
    spec_encode_tile_index_prefix((n as nat) / 1000) + spec_dec3((n as nat) % 1000)
}

pub open spec fn spec_tile_path_valid(p: TilePath) -> bool {
    match p {
        TilePath::HashTile { level, partial_width, .. } => {
            level <= MAX_TILE_LEVEL_SYNTAX
                && match partial_width {
                    Some(w) => 1 <= w && w <= 255,
                    None => true,
                }
        },
        TilePath::EntryBundle { partial_width, .. } => {
            match partial_width {
                Some(w) => 1 <= w && w <= 255,
                None => true,
            }
        },
    }
}

pub open spec fn spec_encode_partial_suffix(pw: Option<u8>) -> Seq<u8> {
    match pw {
        None => Seq::empty(),
        Some(w) => seq![b'.', b'p', b'/'] + spec_dec_nat(w as nat),
    }
}

/// Canonical C2SP `tile/<L>/<N>[.p/<W>]` or `tile/entries/<N>[.p/<W>]` byte encoding.
pub open spec fn spec_encode_tile_path(p: TilePath) -> Seq<u8> {
    match p {
        TilePath::HashTile { level, index, partial_width } => {
            seq![b't', b'i', b'l', b'e', b'/']
                + spec_dec_nat(level as nat)
                + seq![b'/']
                + spec_encode_tile_index(index)
                + spec_encode_partial_suffix(partial_width)
        },
        TilePath::EntryBundle { index, partial_width } => {
            seq![b't', b'i', b'l', b'e', b'/', b'e', b'n', b't', b'r', b'i', b'e', b's', b'/']
                + spec_encode_tile_index(index)
                + spec_encode_partial_suffix(partial_width)
        },
    }
}

pub open spec fn spec_bundle_valid(entries: Seq<Seq<u8>>) -> bool {
    1 <= entries.len() && entries.len() <= TILE_WIDTH
        && forall|i: int| 0 <= i < entries.len() ==> entries[i].len() <= MAX_ENTRY_BYTES
}

/// Canonical entry bundle encoding: concatenation of `[len: u16 BE][entry]` frames.
pub open spec fn spec_encode_entry_bundle(entries: Seq<Seq<u8>>) -> Seq<u8>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Seq::<u8>::empty()
    } else {
        let head = entries[0];
        let len_hi = ((head.len() / 256) % 256) as u8;
        let len_lo = (head.len() % 256) as u8;
        seq![len_hi, len_lo] + head + spec_encode_entry_bundle(entries.drop_first())
    }
}

// Lowercase hex digit (`0..16`).
pub open spec fn spec_hex_nibble(v: nat) -> u8 {
    if v < 10 {
        (b'0' as nat + v) as u8
    } else {
        (b'a' as nat + (v - 10)) as u8
    }
}

pub open spec fn spec_hex_key_id(id: KeyId) -> Seq<u8> {
    seq![
        spec_hex_nibble((id.0[0] as nat) / 16),
        spec_hex_nibble((id.0[0] as nat) % 16),
        spec_hex_nibble((id.0[1] as nat) / 16),
        spec_hex_nibble((id.0[1] as nat) % 16),
        spec_hex_nibble((id.0[2] as nat) / 16),
        spec_hex_nibble((id.0[2] as nat) % 16),
        spec_hex_nibble((id.0[3] as nat) / 16),
        spec_hex_nibble((id.0[3] as nat) % 16),
    ]
}

// RFC 4648 §4 standard Base64 alphabet (`0..64`).
pub open spec fn spec_b64_char(v: nat) -> u8 {
    if v < 26 {
        (b'A' as nat + v) as u8
    } else if v < 52 {
        (b'a' as nat + (v - 26)) as u8
    } else if v < 62 {
        (b'0' as nat + (v - 52)) as u8
    } else if v == 62 {
        b'+'
    } else {
        b'/'
    }
}

/// Canonical RFC 4648 §3.5 standard Base64 with `=` padding (zero trailing bits enforced by construction).
pub open spec fn spec_b64_encode(bytes: Seq<u8>) -> Seq<u8>
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        Seq::empty()
    } else if bytes.len() == 1 {
        let b0 = bytes[0] as nat;
        seq![
            spec_b64_char(b0 / 4),
            spec_b64_char((b0 % 4) * 16),
            b'=',
            b'=',
        ]
    } else if bytes.len() == 2 {
        let b0 = bytes[0] as nat;
        let b1 = bytes[1] as nat;
        seq![
            spec_b64_char(b0 / 4),
            spec_b64_char((b0 % 4) * 16 + b1 / 16),
            spec_b64_char((b1 % 16) * 4),
            b'=',
        ]
    } else {
        let b0 = bytes[0] as nat;
        let b1 = bytes[1] as nat;
        let b2 = bytes[2] as nat;
        seq![
            spec_b64_char(b0 / 4),
            spec_b64_char((b0 % 4) * 16 + b1 / 16),
            spec_b64_char((b1 % 16) * 4 + b2 / 64),
            spec_b64_char(b2 % 64),
        ] + spec_b64_encode(bytes.subrange(3, bytes.len() as int))
    }
}

// ---------------------------------------------------------------------------
// UTF-8, Name Rules (Go `unicode.IsSpace` pinned), Signed-Note & Policy Specs
// ---------------------------------------------------------------------------

/// Decodes valid UTF-8 bytes into Unicode scalar values (`None` on invalid/overlong/surrogate UTF-8).
pub open spec fn spec_utf8_chars(bytes: Seq<u8>) -> Option<Seq<u32>>
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        Some(Seq::empty())
    } else {
        let b0 = bytes[0] as u32;
        if b0 < 0x80 {
            match spec_utf8_chars(bytes.drop_first()) {
                Some(rest) => Some(seq![b0] + rest),
                None => None,
            }
        } else if 0xC2 <= b0 && b0 <= 0xDF && bytes.len() >= 2 {
            let b1 = bytes[1] as u32;
            if 0x80 <= b1 && b1 <= 0xBF {
                let cp = ((b0 - 0xC0) * 64 + (b1 - 0x80)) as u32;
                match spec_utf8_chars(bytes.subrange(2, bytes.len() as int)) {
                    Some(rest) => Some(seq![cp] + rest),
                    None => None,
                }
            } else {
                None
            }
        } else if 0xE0 <= b0 && b0 <= 0xEF && bytes.len() >= 3 {
            let b1 = bytes[1] as u32;
            let b2 = bytes[2] as u32;
            let valid_b1 = if b0 == 0xE0 {
                0xA0 <= b1 && b1 <= 0xBF
            } else if b0 == 0xED {
                0x80 <= b1 && b1 <= 0x9F
            } else {
                0x80 <= b1 && b1 <= 0xBF
            };
            if valid_b1 && 0x80 <= b2 && b2 <= 0xBF {
                let cp = ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) as u32;
                match spec_utf8_chars(bytes.subrange(3, bytes.len() as int)) {
                    Some(rest) => Some(seq![cp] + rest),
                    None => None,
                }
            } else {
                None
            }
        } else if 0xF0 <= b0 && b0 <= 0xF4 && bytes.len() >= 4 {
            let b1 = bytes[1] as u32;
            let b2 = bytes[2] as u32;
            let b3 = bytes[3] as u32;
            let valid_b1 = if b0 == 0xF0 {
                0x90 <= b1 && b1 <= 0xBF
            } else if b0 == 0xF4 {
                0x80 <= b1 && b1 <= 0x8F
            } else {
                0x80 <= b1 && b1 <= 0xBF
            };
            if valid_b1 && 0x80 <= b2 && b2 <= 0xBF && 0x80 <= b3 && b3 <= 0xBF {
                let cp = ((b0 - 0xF0) * 262_144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) as u32;
                match spec_utf8_chars(bytes.subrange(4, bytes.len() as int)) {
                    Some(rest) => Some(seq![cp] + rest),
                    None => None,
                }
            } else {
                None
            }
        } else {
            None
        }
    }
}

/// Pinned Unicode White_Space table (matching Go `unicode.IsSpace` / `sumdb/note`).
pub open spec fn spec_unicode_is_space(cp: u32) -> bool {
    cp == 0x0009 || cp == 0x000A || cp == 0x000B || cp == 0x000C || cp == 0x000D
        || cp == 0x0020 || cp == 0x0085 || cp == 0x00A0 || cp == 0x1680
        || (0x2000 <= cp && cp <= 0x200A)
        || cp == 0x2028 || cp == 0x2029 || cp == 0x202F || cp == 0x205F || cp == 0x3000
}

/// General C2SP signed-note key name (no 255-byte cap on unknown lines; no spaces, `+`, or `< 0x20`).
pub open spec fn spec_valid_note_key_name(name: Seq<u8>) -> bool {
    name.len() >= 1 && match spec_utf8_chars(name) {
        Some(chars) => forall|i: int|
            0 <= i < chars.len() ==> (chars[i] >= 0x20 && chars[i] != 0x2B && !spec_unicode_is_space(chars[i])),
        None => false,
    }
}

/// C2SP log origin / `0x06` cosigner name: valid note key name AND `<= 255` UTF-8 bytes.
pub open spec fn spec_valid_origin_or_cosigner_name(name: Seq<u8>) -> bool {
    spec_valid_note_key_name(name) && name.len() <= MAX_ORIGIN_OR_COSIGNER_NAME_BYTES
}

/// Valid single non-empty checkpoint extension line: valid UTF-8, `len >= 1`, no ASCII control chars `< 0x20`.
pub open spec fn spec_valid_extension_line(line: Seq<u8>) -> bool {
    line.len() >= 1 && match spec_utf8_chars(line) {
        Some(chars) => forall|i: int| 0 <= i < chars.len() ==> chars[i] >= 0x20,
        None => false,
    }
}

pub open spec fn spec_sig_type_byte(t: SignatureType) -> u8 {
    match t {
        SignatureType::Ed25519 => SIG_TYPE_ED25519,
        SignatureType::MlDsa44CheckpointCosig => SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
    }
}

/// `key_id = SHA-256(key_name || 0x0A || sig_type_byte || public_key)[:4]`.
pub open spec fn spec_key_id(key_name: Seq<u8>, sig_type: SignatureType, public_key: Seq<u8>) -> KeyId {
    let digest = spec_sha256(key_name + seq![0x0Au8, spec_sig_type_byte(sig_type)] + public_key);
    KeyId([digest.0[0], digest.0[1], digest.0[2], digest.0[3]])
}

pub open spec fn spec_vkey_wf(vk: VerifierKey) -> bool {
    vk.key_id == spec_key_id(vk.key_name@, vk.sig_type, vk.public_key@)
        && match vk.sig_type {
            SignatureType::Ed25519 => {
                spec_valid_note_key_name(vk.key_name@) && vk.public_key.len() == ED25519_PUBLIC_KEY_LEN
            },
            SignatureType::MlDsa44CheckpointCosig => {
                spec_valid_origin_or_cosigner_name(vk.key_name@)
                    && vk.public_key.len() == ML_DSA_44_PUBLIC_KEY_LEN
            },
        }
}

/// Canonical C2SP verifier key encoding: `<name>+<hex8(id)>+<b64(type || pk)>`.
pub open spec fn spec_encode_vkey(vk: VerifierKey) -> Seq<u8> {
    vk.key_name@
        + seq![b'+']
        + spec_hex_key_id(vk.key_id)
        + seq![b'+']
        + spec_b64_encode(seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@)
}

/// C2SP `tlog-cosignature` ML-DSA-44 checkpoint signing message (`CosignedSubtree`, `start == 0`, `timestamp > 0`).
pub open spec fn spec_cosigned_checkpoint_bytes(
    cosigner_name: Seq<u8>,
    timestamp: u64,
    log_origin: Seq<u8>,
    tree_size: u64,
    root_hash: Hash32,
) -> Seq<u8>
    recommends
        1 <= cosigner_name.len() && cosigner_name.len() <= MAX_ORIGIN_OR_COSIGNER_NAME_BYTES,
        1 <= log_origin.len() && log_origin.len() <= MAX_ORIGIN_OR_COSIGNER_NAME_BYTES,
        timestamp > 0,
{
    COSIGNED_SUBTREE_LABEL@
        + seq![cosigner_name.len() as u8]
        + cosigner_name
        + spec_u64_be(timestamp)
        + seq![log_origin.len() as u8]
        + log_origin
        + spec_u64_be(0u64)
        + spec_u64_be(tree_size)
        + root_hash.0@
}

pub open spec fn spec_encode_extension_lines(lines: Seq<Seq<u8>>) -> Seq<u8>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        lines[0] + seq![b'\n'] + spec_encode_extension_lines(lines.drop_first())
    }
}

pub open spec fn spec_checkpoint_text(body: CheckpointBody) -> Seq<u8> {
    body.origin@
        + seq![b'\n']
        + spec_dec_nat(body.tree_size as nat)
        + seq![b'\n']
        + spec_b64_encode(body.root_hash.0@)
        + seq![b'\n']
        + spec_encode_extension_lines(body.extension_lines@.map_values(|l: Vec<u8>| l@))
}

pub open spec fn spec_encode_signature_line(sig: SignatureLine) -> Seq<u8> {
    SIGNATURE_LINE_PREFIX@
        + sig.key_name@
        + seq![b' ']
        + spec_b64_encode(sig.key_id.0@ + sig.payload@)
        + seq![b'\n']
}

pub open spec fn spec_encode_signature_lines(sigs: Seq<SignatureLine>) -> Seq<u8>
    decreases sigs.len(),
{
    if sigs.len() == 0 {
        Seq::empty()
    } else {
        spec_encode_signature_line(sigs[0]) + spec_encode_signature_lines(sigs.drop_first())
    }
}

pub open spec fn spec_note_bytes(cp: SignedCheckpoint) -> Seq<u8> {
    spec_checkpoint_text(cp.body) + seq![b'\n'] + spec_encode_signature_lines(cp.signatures@)
}

pub open spec fn spec_note_wf(cp: SignedCheckpoint) -> bool {
    spec_valid_origin_or_cosigner_name(cp.body.origin@)
        && (forall|i: int|
            0 <= i < cp.body.extension_lines.len() ==> spec_valid_extension_line(cp.body.extension_lines[i]@))
        && 1 <= cp.signatures.len() && cp.signatures.len() <= MAX_SIGNATURES
        && (forall|i: int|
            0 <= i < cp.signatures.len() ==> spec_valid_note_key_name(cp.signatures[i].key_name@))
        && (forall|i: int, j: int|
            0 <= i < j < cp.signatures.len()
                ==> !(cp.signatures[i].key_name@ == cp.signatures[j].key_name@
                    && cp.signatures[i].key_id == cp.signatures[j].key_id))
        && spec_note_bytes(cp).len() <= MAX_NOTE_BYTES
}

pub open spec fn spec_be_u64_of_prefix(bytes: Seq<u8>) -> u64 {
    ((((((((bytes[0] as u64) * 256 + bytes[1] as u64) * 256 + bytes[2] as u64) * 256
        + bytes[3] as u64) * 256 + bytes[4] as u64) * 256 + bytes[5] as u64) * 256
        + bytes[6] as u64) * 256 + bytes[7] as u64) as u64
}

pub open spec fn spec_line_matches_vkey(sig: SignatureLine, vk: VerifierKey) -> bool {
    sig.key_name@ == vk.key_name@ && sig.key_id == vk.key_id
}

pub open spec fn spec_line_verifies_vkey(
    cp: SignedCheckpoint,
    sig: SignatureLine,
    vk: VerifierKey,
) -> bool {
    match vk.sig_type {
        SignatureType::Ed25519 => {
            sig.payload.len() == ED25519_SIGNATURE_LEN
                && spec_sig_valid(
                    SignatureType::Ed25519,
                    vk.public_key@,
                    spec_checkpoint_text(cp.body),
                    sig.payload@,
                )
        },
        SignatureType::MlDsa44CheckpointCosig => {
            if sig.payload.len() == ML_DSA_44_COSIG_PAYLOAD_LEN {
                let ts = spec_be_u64_of_prefix(sig.payload@);
                ts > 0
                    && spec_sig_valid(
                        SignatureType::MlDsa44CheckpointCosig,
                        vk.public_key@,
                        spec_cosigned_checkpoint_bytes(
                            vk.key_name@,
                            ts,
                            cp.body.origin@,
                            cp.body.tree_size,
                            cp.body.root_hash,
                        ),
                        sig.payload@.subrange(ML_DSA_44_TIMESTAMP_LEN as int, ML_DSA_44_COSIG_PAYLOAD_LEN as int),
                    )
            } else {
                false
            }
        },
    }
}

pub open spec fn spec_policy_vkeys_wf(vkeys: Seq<VerifierKey>) -> bool {
    vkeys.len() >= 1
        && (forall|i: int| 0 <= i < vkeys.len() ==> spec_vkey_wf(vkeys[i]))
        && (forall|i: int, j: int|
            0 <= i < j < vkeys.len()
                ==> !(vkeys[i].key_name@ == vkeys[j].key_name@ && vkeys[i].key_id == vkeys[j].key_id))
}

pub open spec fn spec_vkey_satisfied(cp: SignedCheckpoint, vk: VerifierKey) -> bool {
    exists|s: int|
        0 <= s < cp.signatures.len()
            && #[trigger] spec_line_matches_vkey(cp.signatures[s], vk)
            && spec_line_verifies_vkey(cp, cp.signatures[s], vk)
}

pub open spec fn spec_policy_accepts(
    cp: SignedCheckpoint,
    expected_origin: Seq<u8>,
    required_vkeys: Seq<VerifierKey>,
) -> bool {
    spec_policy_vkeys_wf(required_vkeys)
        && cp.body.origin@ == expected_origin
        // Extension lines require at least one verified text-covering (`0x01`) key.
        && (cp.body.extension_lines.len() == 0
            || exists|k: int|
                0 <= k < required_vkeys.len()
                    && (#[trigger] required_vkeys[k]).sig_type == SignatureType::Ed25519)
        // Every required key has a matching signature line and that line verifies.
        && (forall|k: int|
            0 <= k < required_vkeys.len() ==> spec_vkey_satisfied(cp, #[trigger] required_vkeys[k]))
}

/// Minimum verified `0x06` cosignature timestamp across `required_vkeys` (or `None` if no `0x06` key required).
pub open spec fn spec_min_cosig_ts_aux(
    cp: SignedCheckpoint,
    vkeys: Seq<VerifierKey>,
    idx: nat,
) -> Option<u64>
    decreases vkeys.len() - idx,
{
    if idx >= vkeys.len() {
        None
    } else {
        let rest = spec_min_cosig_ts_aux(cp, vkeys, idx + 1);
        let vk = vkeys[idx as int];
        match vk.sig_type {
            SignatureType::Ed25519 => rest,
            SignatureType::MlDsa44CheckpointCosig => {
                if exists|s: int|
                    0 <= s < cp.signatures.len()
                        && spec_line_matches_vkey(cp.signatures[s], vk)
                        && cp.signatures[s].payload.len() == ML_DSA_44_COSIG_PAYLOAD_LEN
                {
                    let s = choose|s: int|
                        0 <= s < cp.signatures.len()
                            && spec_line_matches_vkey(cp.signatures[s], vk)
                            && cp.signatures[s].payload.len() == ML_DSA_44_COSIG_PAYLOAD_LEN;
                    let ts = spec_be_u64_of_prefix(cp.signatures[s].payload@);
                    match rest {
                        None => Some(ts),
                        Some(r) => Some(if ts < r { ts } else { r }),
                    }
                } else {
                    rest
                }
            },
        }
    }
}

pub open spec fn spec_min_cosig_ts(cp: SignedCheckpoint, vkeys: Seq<VerifierKey>) -> Option<u64> {
    spec_min_cosig_ts_aux(cp, vkeys, 0)
}

} // verus!

impl<H, S> core::fmt::Debug for VerifiedCheckpoint<H, S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("VerifiedCheckpoint")
            .field("origin", &self.origin)
            .field("verified_vkeys", &self.verified_vkeys)
            .field("tree_size", &self.tree_size)
            .field("root_hash", &self.root_hash)
            .field("min_cosig_timestamp", &self.min_cosig_timestamp)
            .finish()
    }
}

impl<H, S> Clone for VerifiedCheckpoint<H, S> {
    fn clone(&self) -> Self {
        Self {
            origin: self.origin.clone(),
            verified_vkeys: self.verified_vkeys.clone(),
            tree_size: self.tree_size,
            root_hash: self.root_hash,
            min_cosig_timestamp: self.min_cosig_timestamp,
            _oracles: PhantomData,
        }
    }
}

impl<H, S> PartialEq for VerifiedCheckpoint<H, S> {
    fn eq(&self, other: &Self) -> bool {
        self.origin == other.origin
            && self.verified_vkeys == other.verified_vkeys
            && self.tree_size == other.tree_size
            && self.root_hash == other.root_hash
            && self.min_cosig_timestamp == other.min_cosig_timestamp
    }
}

impl<H, S> Eq for VerifiedCheckpoint<H, S> {}

impl<H, S> core::fmt::Debug for WitnessState<H, S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WitnessState")
            .field("origin", &self.origin)
            .field("required_vkeys", &self.required_vkeys)
            .field("last_tree_size", &self.last_tree_size)
            .field("last_root_hash", &self.last_root_hash)
            .finish()
    }
}

impl<H, S> Clone for WitnessState<H, S> {
    fn clone(&self) -> Self {
        Self {
            origin: self.origin.clone(),
            required_vkeys: self.required_vkeys.clone(),
            last_tree_size: self.last_tree_size,
            last_root_hash: self.last_root_hash,
            _oracles: PhantomData,
        }
    }
}

impl<H, S> PartialEq for WitnessState<H, S> {
    fn eq(&self, other: &Self) -> bool {
        self.origin == other.origin
            && self.required_vkeys == other.required_vkeys
            && self.last_tree_size == other.last_tree_size
            && self.last_root_hash == other.last_root_hash
    }
}

impl<H, S> Eq for WitnessState<H, S> {}
