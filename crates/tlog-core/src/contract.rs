//! Locked external-behavior contract for `tlog-core` (`T1..T10`).
//!
//! Boundary law (Bitter Lesson + Ocap + Adversarial-Cheater Hardened):
//! - Locks ONLY external types, error variants, and iff Verus `requires`/`ensures`.
//! - Every codec and verifier is locked in BOTH Ok and Err directions (no always-Err or unbound-Ok cheats).
//! - Soundness theorems use finite-set collision extraction (no pigeonhole cheats, zero crypto axioms).

use crate::spec::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Cold-Read Boundary Error Enums
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofError {
    EmptyTree,
    IndexOutOfBounds,
    InvalidRange,
    MalformedProofLength,
    RootMismatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TilePathError {
    MalformedSyntax,
    NonCanonicalInteger,
    NonCanonicalIndexGroup,
    LevelOutOfRange,
    InvalidPartialWidth,
    IndexOverflow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BundleError {
    EmptyBundle,
    TooManyEntries,
    EntryTooLarge,
    BundleTooLarge,
    TruncatedHeader,
    TruncatedEntry,
    EntryCountMismatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoteError {
    NoteTooLarge,
    InvalidUtf8,
    ControlCharacterForbidden,
    MissingSeparator,
    MalformedCheckpointBody,
    NonCanonicalInteger,
    NonCanonicalBase64,
    InvalidRootHashLength,
    InvalidOriginName,
    InvalidKeyName,
    CosignerNameTooLong,
    MalformedSignatureLine,
    TooManySignatures,
    DuplicateKeyIdentity,
    UnsupportedSignatureType,
    InvalidPublicKeyLength,
    InvalidSignatureLength,
    KeyIdMismatch,
    ZeroCosigTimestamp,
    UnauthenticatedExtensionLines,
    OriginMismatch,
    KnownKeySignatureInvalid,
    RequiredKeyMissing,
    DuplicatePolicyKey,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WitnessError {
    OriginMismatch,
    PolicyMismatch,
    StaleTreeSize,
    RootMismatchAtEqualSize,
    InvalidConsistencyProof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AppendError {
    TreeSizeOverflow,
    EntryTooLarge,
}

// ---------------------------------------------------------------------------
// Explicit Capability Oracles (Zero Ambient Crypto Inside Core)
// ---------------------------------------------------------------------------

/// Capability trait for SHA-256 (instantiated by `tlog-crypto` with FIPS 180-4 SHA-256).
pub trait HashOracle {
    fn sha256(&self, data: &[u8]) -> (out: Hash32)
        ensures
            out == spec_sha256(data@),
    ;
}

/// Capability trait for Ed25519 (`0x01`) and ML-DSA-44 (`0x06`) verification.
pub trait SignatureOracle {
    fn verify_signature(
        &self,
        sig_type: SignatureType,
        public_key: &[u8],
        message: &[u8],
        raw_signature: &[u8],
    ) -> (ok: bool)
        ensures
            ok == spec_sig_valid(sig_type, public_key@, message@, raw_signature@),
    ;
}

// ---------------------------------------------------------------------------
// Locked External Contracts (T1..T10)
// ---------------------------------------------------------------------------

/// Merkle verification, completeness (T2/T4), finite-set collision soundness (T3/T5),
/// canonical frontier append (T6), tile stability (T7), and `0x00`-prefixed leaf hashing.
pub trait MerkleContract {
    /// T1: `spec_lp2` characterization and uniqueness.
    proof fn theorem_lp2_characterization(n: nat, other: nat)
        requires
            n >= 2,
        ensures
            spec_is_pow2(spec_lp2(n)),
            spec_lp2(n) < n,
            n <= 2 * spec_lp2(n),
            (spec_is_pow2(other) && other < n && n <= 2 * other) ==> other == spec_lp2(n),
    ;

    /// T2: Inclusion proof completeness (RFC 9162 `PATH`).
    proof fn theorem_inclusion_completeness(leaf_hashes: Seq<Hash32>, index: nat)
        requires
            index < leaf_hashes.len(),
        ensures
            spec_inclusion_root(
                index,
                leaf_hashes.len(),
                leaf_hashes[index as int],
                spec_incl_path(leaf_hashes, 0, leaf_hashes.len(), index),
            ) == Some(spec_root(leaf_hashes)),
    ;

    /// T3: Inclusion proof soundness by finite-set collision extraction (zero axioms, pigeonhole-proof).
    proof fn theorem_inclusion_soundness(
        leaf_hashes: Seq<Hash32>,
        index: nat,
        leaf_hash: Hash32,
        proof: Seq<Hash32>,
    )
        requires
            leaf_hashes.len() <= u64::MAX as nat,
            index < leaf_hashes.len(),
            spec_inclusion_root(index, leaf_hashes.len(), leaf_hash, proof)
                == Some(spec_root(leaf_hashes)),
        ensures
            leaf_hash == leaf_hashes[index as int]
                || spec_collision_between(
                    spec_inclusion_preimages(index, leaf_hashes.len(), leaf_hash, proof),
                    spec_tree_preimages(leaf_hashes, 0, leaf_hashes.len()),
                ),
    ;

    /// T4: Consistency proof completeness (RFC 9162 `SUBPROOF`).
    proof fn theorem_consistency_completeness(leaf_hashes: Seq<Hash32>, old_size: nat)
        requires
            0 < old_size && old_size <= leaf_hashes.len(),
        ensures
            spec_consistency_valid(
                old_size,
                leaf_hashes.len(),
                spec_root(leaf_hashes.take(old_size as int)),
                spec_root(leaf_hashes),
                spec_cons_proof(leaf_hashes, 0, leaf_hashes.len(), old_size, true),
            ),
    ;

    /// T5: Consistency proof soundness by finite-set collision extraction (zero axioms, pigeonhole-proof).
    proof fn theorem_consistency_soundness(
        leaf_hashes: Seq<Hash32>,
        old_size: nat,
        old_root: Hash32,
        proof: Seq<Hash32>,
    )
        requires
            leaf_hashes.len() <= u64::MAX as nat,
            0 < old_size && old_size <= leaf_hashes.len(),
            spec_consistency_valid(
                old_size,
                leaf_hashes.len(),
                old_root,
                spec_root(leaf_hashes),
                proof,
            ),
        ensures
            old_root == spec_root(leaf_hashes.take(old_size as int))
                || spec_collision_between(
                    spec_consistency_preimages(old_size, leaf_hashes.len(), true, old_root, proof),
                    spec_tree_preimages(leaf_hashes, 0, leaf_hashes.len()),
                ),
    ;

    /// T6a: Canonical frontier fold equals `spec_root`, and peak count <= 64 for any `u64` size.
    proof fn theorem_frontier_fold_equals_root(leaf_hashes: Seq<Hash32>)
        requires
            leaf_hashes.len() <= u64::MAX as nat,
        ensures
            spec_frontier_root(spec_frontier(leaf_hashes, 0, leaf_hashes.len()))
                == spec_root(leaf_hashes),
            spec_frontier(leaf_hashes, 0, leaf_hashes.len()).len() <= 64,
    ;

    /// T7: Immutability of both full tiles and already-populated partial-tile prefix entries under append.
    proof fn theorem_tile_entries_immutable_on_append(
        leaf_hashes: Seq<Hash32>,
        new_leaf: Hash32,
        level: nat,
        tile_index: nat,
        entry_idx: nat,
    )
        requires
            entry_idx < TILE_WIDTH as nat,
            spec_tile_entry_hash(leaf_hashes, level, tile_index, entry_idx).is_some(),
        ensures
            spec_tile_entry_hash(leaf_hashes.push(new_leaf), level, tile_index, entry_idx)
                == spec_tile_entry_hash(leaf_hashes, level, tile_index, entry_idx),
    ;

    /// RFC 9162 `0x00`-prefixed leaf hashing with `u16::MAX` bundle size bound.
    fn leaf_hash<H: HashOracle>(hasher: &H, entry: &[u8]) -> (out: Result<Hash32, AppendError>)
        ensures
            entry@.len() <= MAX_ENTRY_BYTES ==> out == Ok(spec_leaf_hash(entry@)),
            entry@.len() > MAX_ENTRY_BYTES ==> out == Err(AppendError::EntryTooLarge),
    ;

    /// Exec RFC 9162 inclusion verifier refined to `spec_inclusion_root`.
    fn verify_inclusion<H: HashOracle>(
        hasher: &H,
        index: u64,
        tree_size: u64,
        leaf_hash: Hash32,
        proof: &[Hash32],
        expected_root: Hash32,
    ) -> (res: Result<(), ProofError>)
        ensures
            res.is_ok() <==> (spec_inclusion_root(index as nat, tree_size as nat, leaf_hash, proof@)
                == Some(expected_root)),
    ;

    /// Exec RFC 9162 consistency verifier refined to `spec_consistency_valid`.
    fn verify_consistency<H: HashOracle>(
        hasher: &H,
        old_size: u64,
        new_size: u64,
        old_root: Hash32,
        new_root: Hash32,
        proof: &[Hash32],
    ) -> (res: Result<(), ProofError>)
        ensures
            res.is_ok() <==> spec_consistency_valid(
                old_size as nat,
                new_size as nat,
                old_root,
                new_root,
                proof@,
            ),
    ;

    /// T6b: Exec O(log n) canonical frontier append refining `leaf_hashes.push(leaf_hash)`.
    fn frontier_append<H: HashOracle>(
        hasher: &H,
        frontier: &mut Frontier,
        leaf_hash: Hash32,
        Ghost(leaf_hashes): Ghost<Seq<Hash32>>,
    ) -> (res: Result<Hash32, AppendError>)
        requires
            old(frontier).tree_size as nat == leaf_hashes.len(),
            old(frontier).hashes@ == spec_frontier(leaf_hashes, 0, leaf_hashes.len()),
        ensures
            old(frontier).tree_size == u64::MAX ==> (
                res == Err(AppendError::TreeSizeOverflow)
                && *final(frontier) == *old(frontier)
            ),
            old(frontier).tree_size < u64::MAX ==> (
                res.is_ok()
                && final(frontier).tree_size == old(frontier).tree_size + 1
                && final(frontier).hashes@
                    == spec_frontier(leaf_hashes.push(leaf_hash), 0, leaf_hashes.len() + 1)
                && res.unwrap() == spec_root(leaf_hashes.push(leaf_hash))
            ),
            res.is_err() ==> *final(frontier) == *old(frontier),
    ;
}

/// C2SP tile coordinate addressing & entry bundle bijective codecs (T8 part 1).
pub trait TileAndBundleContract {
    /// Partial-tile width for a `u64` tree size (`0` for `level > 7` or exact multiple).
    fn tile_partial_width(tree_size: u64, level: u8) -> (w: u8)
        ensures
            level > MAX_TILE_LEVEL_U64 ==> w == 0,
            level <= MAX_TILE_LEVEL_U64 ==> w as nat == spec_tile_width(tree_size as nat, level as nat),
    ;

    /// Full-tile count for a `u64` tree size (`0` for `level >= 7`).
    fn tile_full_count(tree_size: u64, level: u8) -> (count: u64)
        ensures
            level >= MAX_TILE_LEVEL_U64 ==> count == 0,
            level < MAX_TILE_LEVEL_U64 ==> count as nat == spec_tile_count(tree_size as nat, level as nat),
    ;

    /// Bidirectional canonical `tile/<L>/<N>[.p/<W>]` or `tile/entries/<N>[.p/<W>]` encoder.
    fn encode_tile_path(path: TilePath) -> (out: Result<Vec<u8>, TilePathError>)
        ensures
            match out {
                Ok(b) => spec_tile_path_valid(path) && b@ == spec_encode_tile_path(path),
                Err(_) => !spec_tile_path_valid(path),
            },
    ;

    /// Bidirectional canonical tile path decoder (rejects `x000/...`, `L > 63`, `W == 0`, overflow).
    fn decode_tile_path(bytes: &[u8]) -> (out: Result<TilePath, TilePathError>)
        ensures
            match out {
                Ok(p) => spec_tile_path_valid(p) && bytes@ == spec_encode_tile_path(p),
                Err(_) => forall|p: TilePath|
                    spec_tile_path_valid(p) ==> bytes@ != spec_encode_tile_path(p),
            },
    ;

    /// Bidirectional entry bundle encoder (`1..=256` entries, each `<= 65,535` bytes).
    fn encode_entry_bundle(entries: &[Vec<u8>]) -> (out: Result<Vec<u8>, BundleError>)
        ensures
            match out {
                Ok(bytes) => {
                    let es = entries@.map_values(|v: Vec<u8>| v@);
                    spec_bundle_valid(es)
                        && bytes@.len() <= MAX_BUNDLE_BYTES
                        && bytes@ == spec_encode_entry_bundle(es)
                },
                Err(_) => !spec_bundle_valid(entries@.map_values(|v: Vec<u8>| v@)),
            },
    ;

    /// Bidirectional entry bundle decoder (exact `expected_count` in `1..=256`, no trailing/overrun bytes).
    fn decode_entry_bundle(bytes: &[u8], expected_count: usize) -> (out: Result<Vec<Vec<u8>>, BundleError>)
        ensures
            match out {
                Ok(entries) => {
                    let es = entries@.map_values(|v: Vec<u8>| v@);
                    spec_bundle_valid(es)
                        && entries.len() == expected_count
                        && bytes@ == spec_encode_entry_bundle(es)
                },
                Err(_) => forall|es: Seq<Seq<u8>>|
                    (spec_bundle_valid(es) && es.len() == expected_count as nat)
                        ==> bytes@ != spec_encode_entry_bundle(es),
            },
    ;
}

/// C2SP signed-note / checkpoint / vkey / `0x06` ML-DSA-44 policy & witness transition (T8 part 2, T9, T10).
pub trait PolicyAndWitnessContract {
    /// Parses a C2SP verifier key (`<name>+<hex8(id)>+<b64(type||pk)>`) iff canonical & key-ID valid.
    fn parse_vkey<H: HashOracle>(hasher: &H, raw: &[u8]) -> (out: Result<VerifierKey, NoteError>)
        ensures
            match out {
                Ok(vk) => spec_vkey_wf(vk) && raw@ == spec_encode_vkey(vk),
                Err(_) => forall|vk: VerifierKey| spec_vkey_wf(vk) ==> raw@ != spec_encode_vkey(vk),
            },
    ;

    /// Encodes the binary `CosignedSubtree` checkpoint message (enforces `start == 0 && timestamp > 0`).
    fn encode_checkpoint_cosig_message(
        cosigner_name: &[u8],
        timestamp: u64,
        log_origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
    ) -> (out: Result<Vec<u8>, NoteError>)
        ensures
            timestamp == 0 ==> out == Err(NoteError::ZeroCosigTimestamp),
            (timestamp > 0
                && spec_valid_origin_or_cosigner_name(cosigner_name@)
                && spec_valid_origin_or_cosigner_name(log_origin@)) <==> out.is_ok(),
            match out {
                Ok(bytes) => {
                    bytes@ == spec_cosigned_checkpoint_bytes(
                        cosigner_name@,
                        timestamp,
                        log_origin@,
                        tree_size,
                        root_hash,
                    )
                },
                Err(_) => true,
            },
    ;

    /// T9: Verifies a raw checkpoint note iff canonical C2SP note matching origin + all required vkeys.
    /// Returns a sealed `VerifiedCheckpoint<H, S>` bound to both the oracle types `(H, S)` and
    /// the exact verified `required_vkeys`.
    fn verify_checkpoint_note<H: HashOracle, S: SignatureOracle>(
        hasher: &H,
        verifier: &S,
        raw_note: &[u8],
        expected_origin: &[u8],
        required_vkeys: &[VerifierKey],
    ) -> (out: Result<VerifiedCheckpoint<H, S>, NoteError>)
        ensures
            match out {
                Ok(vc) => exists|cp: SignedCheckpoint|
                    raw_note@ == spec_note_bytes(cp)
                        && spec_note_wf(cp)
                        && spec_policy_accepts(cp, expected_origin@, required_vkeys@)
                        && vc.spec_origin() == cp.body.origin@
                        && spec_vkeys_eq(vc.spec_verified_vkeys(), required_vkeys@)
                        && vc.spec_tree_size() == cp.body.tree_size
                        && vc.spec_root_hash() == cp.body.root_hash
                        && vc.spec_min_cosig_timestamp()
                            == spec_min_cosig_ts(cp, required_vkeys@),
                Err(_) => forall|cp: SignedCheckpoint|
                    !(raw_note@ == spec_note_bytes(cp)
                        && spec_note_wf(cp)
                        && spec_policy_accepts(cp, expected_origin@, required_vkeys@)),
            },
    ;

    /// Initializes witness state at empty tree (`tree_size == 0`, `last_root_hash == SHA-256("")`),
    /// pinned to `(H, S, origin, required_vkeys)`.
    fn witness_init<H: HashOracle, S: SignatureOracle>(
        hasher: &H,
        verifier: &S,
        origin: &[u8],
        required_vkeys: &[VerifierKey],
    ) -> (state: WitnessState<H, S>)
        ensures
            state.spec_origin() == origin@,
            spec_vkeys_eq(state.spec_required_vkeys(), required_vkeys@),
            state.spec_last_tree_size() == 0,
            state.spec_last_root_hash() == spec_empty_root(),
    ;

    /// T10: Witness non-equivocation state transition (iff over consistency proof; enforces
    /// oracle-type parity via `(H, S)`, origin parity, and exact `required_vkeys` policy parity).
    fn witness_advance<H: HashOracle, S: SignatureOracle>(
        hasher: &H,
        state: &mut WitnessState<H, S>,
        candidate: &VerifiedCheckpoint<H, S>,
        consistency_proof: &[Hash32],
    ) -> (out: Result<(), WitnessError>)
        ensures
            candidate.spec_origin() != old(state).spec_origin() ==> (
                out == Err(WitnessError::OriginMismatch) && *final(state) == *old(state)
            ),
            (candidate.spec_origin() == old(state).spec_origin()
                && !spec_vkeys_eq(candidate.spec_verified_vkeys(), old(state).spec_required_vkeys())) ==> (
                out == Err(WitnessError::PolicyMismatch) && *final(state) == *old(state)
            ),
            (candidate.spec_origin() == old(state).spec_origin()
                && spec_vkeys_eq(candidate.spec_verified_vkeys(), old(state).spec_required_vkeys())
                && candidate.spec_tree_size() < old(state).spec_last_tree_size()) ==> (
                out == Err(WitnessError::StaleTreeSize) && *final(state) == *old(state)
            ),
            (candidate.spec_origin() == old(state).spec_origin()
                && spec_vkeys_eq(candidate.spec_verified_vkeys(), old(state).spec_required_vkeys())
                && candidate.spec_tree_size() == old(state).spec_last_tree_size()
                && candidate.spec_root_hash() != old(state).spec_last_root_hash()) ==> (
                out == Err(WitnessError::RootMismatchAtEqualSize) && *final(state) == *old(state)
            ),
            (candidate.spec_origin() == old(state).spec_origin()
                && spec_vkeys_eq(candidate.spec_verified_vkeys(), old(state).spec_required_vkeys())
                && candidate.spec_tree_size() >= old(state).spec_last_tree_size()
                && !(candidate.spec_tree_size() == old(state).spec_last_tree_size()
                    && candidate.spec_root_hash() != old(state).spec_last_root_hash())) ==> (
                out.is_ok() <==> (
                    if old(state).spec_last_tree_size() == 0 {
                        consistency_proof@.len() == 0
                    } else {
                        spec_consistency_valid(
                            old(state).spec_last_tree_size() as nat,
                            candidate.spec_tree_size() as nat,
                            old(state).spec_last_root_hash(),
                            candidate.spec_root_hash(),
                            consistency_proof@,
                        )
                    }
                )
            ),
            out.is_ok() ==> (
                final(state).spec_origin() == old(state).spec_origin()
                && final(state).spec_required_vkeys() == old(state).spec_required_vkeys()
                && final(state).spec_last_tree_size() == candidate.spec_tree_size()
                && final(state).spec_last_root_hash() == candidate.spec_root_hash()
            ),
            out.is_err() ==> *final(state) == *old(state),
    ;
}

} // verus!
