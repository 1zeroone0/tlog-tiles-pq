//! Untrusted C2SP tile-based RFC 9162 inclusion/consistency proof generators and offline auditor.
//!
//! Proof generators read ONLY the minimal C2SP hash tiles (`tile/<L>/<N>[.p/<W>]`) required, and
//! check every proof against the caller's root through `VerifiedTlogCore` before returning it.

use std::collections::hash_map::Entry;
use std::collections::HashMap;

use tlog_core::contract::{
    HashOracle, MerkleContract, PolicyAndWitnessContract, ProofError, SignatureOracle,
    TileAndBundleContract,
};
use tlog_core::frontier::VerifiedFrontier;
use tlog_core::spec::{
    Hash32, VerifiedCheckpoint, VerifierKey, MAX_NOTE_BYTES, MAX_TILE_LEVEL_U64, TILE_WIDTH,
};
use tlog_core::VerifiedTlogCore;

use crate::fs::{join_path, StoreFs};
use crate::store::{
    balanced_root, hash_node, lp2_u64, push_peaks, read_bundle, read_hash_tile, StoreError,
};

/// Result returned by [`audit_log_dir`] after end-to-end cryptographic verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuditSummary<H, V> {
    /// Verified tree size from `public/checkpoint`.
    pub tree_size: u64,
    /// Verified Merkle root hash from `public/checkpoint`.
    pub root_hash: Hash32,
    /// Sealed `VerifiedCheckpoint<H, V>` token from `tlog-core`.
    pub verified_checkpoint: VerifiedCheckpoint<H, V>,
    /// Total full + partial entry bundles verified against level-0 hash tiles.
    pub entry_bundles_checked: u64,
    /// Total full + partial hash tiles verified across levels `0..=7`.
    pub hash_tiles_checked: u64,
}

/// Build an RFC 9162 inclusion proof for leaf `index` in the tree `(tree_size, root_hash)` by reading
/// ONLY the needed C2SP hash tiles under `public_dir`, and check the result via
/// `VerifiedTlogCore::verify_inclusion`. The leaf hash comes from the tiles as well.
pub fn build_inclusion_proof_from_tiles<F: StoreFs, H: HashOracle>(
    fs: &F,
    hasher: &H,
    public_dir: &str,
    tree_size: u64,
    root_hash: Hash32,
    index: u64,
) -> Result<Vec<Hash32>, StoreError> {
    if tree_size == 0 {
        return Err(StoreError::Proof(ProofError::EmptyTree));
    }
    if index >= tree_size {
        return Err(StoreError::Proof(ProofError::IndexOutOfBounds));
    }

    let mut reader = TileReader::new(fs, hasher, public_dir, tree_size);
    let mut proof = Vec::new();
    build_inclusion_rec(&mut reader, 0, tree_size, index, &mut proof)?;

    let leaf_hash = reader.aligned_subtree_hash(index, 0)?;
    VerifiedTlogCore::verify_inclusion(hasher, index, tree_size, leaf_hash, &proof, root_hash)?;

    Ok(proof)
}

/// Build an RFC 9162 consistency proof between `(old_size, old_root)` and `(new_size, new_root)`
/// by reading ONLY the needed C2SP hash tiles at `new_size` under `public_dir`, and self-verify
/// the result via `VerifiedTlogCore::verify_consistency`.
pub fn build_consistency_proof_from_tiles<F: StoreFs, H: HashOracle>(
    fs: &F,
    hasher: &H,
    public_dir: &str,
    old_size: u64,
    new_size: u64,
    old_root: Hash32,
    new_root: Hash32,
) -> Result<Vec<Hash32>, StoreError> {
    if old_size == 0 {
        return Err(StoreError::Proof(ProofError::EmptyTree));
    }
    if old_size > new_size {
        return Err(StoreError::Proof(ProofError::InvalidRange));
    }

    let mut reader = TileReader::new(fs, hasher, public_dir, new_size);
    let mut proof = Vec::new();
    build_consistency_rec(&mut reader, 0, new_size, old_size, true, &mut proof)?;

    VerifiedTlogCore::verify_consistency(hasher, old_size, new_size, old_root, new_root, &proof)?;

    Ok(proof)
}

/// Root of the log when it had `size` entries, read from the tiles of its `tree_size`-entry tree.
pub fn root_from_tiles<F: StoreFs, H: HashOracle>(
    fs: &F,
    hasher: &H,
    public_dir: &str,
    tree_size: u64,
    size: u64,
) -> Result<Hash32, StoreError> {
    if size == 0 {
        return Ok(hasher.sha256(&[]));
    }
    TileReader::new(fs, hasher, public_dir, tree_size).subtree_hash(0, size)
}

/// Position of the first entry with this leaf hash, or `None` if the log has no such entry.
///
/// Reads every level-0 tile. The leaf hashes in them must give `root_hash`, so a damaged tile cannot
/// hide an entry.
pub fn find_leaf_in_tiles<F: StoreFs, H: HashOracle>(
    fs: &F,
    hasher: &H,
    public_dir: &str,
    tree_size: u64,
    root_hash: Hash32,
    leaf_hash: Hash32,
) -> Result<Option<u64>, StoreError> {
    let mut found = None;
    let mut frontier = VerifiedFrontier::empty();
    let mut root = frontier.root(hasher);
    while frontier.tree_size() < tree_size {
        let index = frontier.tree_size() / TILE_WIDTH as u64;
        let width = (tree_size - frontier.tree_size()).min(TILE_WIDTH as u64);
        for hash in read_hash_tile(fs, public_dir, 0, index, u8::try_from(width).ok())? {
            if hash == leaf_hash && found.is_none() {
                found = Some(frontier.tree_size());
            }
            root = frontier.append(hasher, hash)?;
        }
    }
    if root != root_hash {
        return Err(StoreError::Corruption(format!(
            "the level-0 tiles do not hash to the root of the {tree_size}-entry tree"
        )));
    }
    Ok(found)
}

/// Offline full-tree auditor for a published C2SP `tlog-tiles` directory (`public_dir`).
///
/// Verifies:
/// 1. `public/checkpoint` against `expected_origin` and `required_vkeys`.
/// 2. Every entry bundle covering `0..tree_size` decodes canonically and hashes entry-by-entry
///    to the corresponding level-0 hash tile.
/// 3. Every higher hash tile across levels `1..=7` matches the balanced Merkle roots of its
///    child full tiles and folds cleanly to `checkpoint.root_hash()`.
pub fn audit_log_dir<F: StoreFs, H: HashOracle, V: SignatureOracle>(
    fs: &F,
    hasher: &H,
    verifier: &V,
    public_dir: &str,
    expected_origin: &[u8],
    required_vkeys: &[VerifierKey],
) -> Result<AuditSummary<H, V>, StoreError> {
    let cp_path = join_path(public_dir, "checkpoint");
    let cp_bytes = fs.read_file(&cp_path, MAX_NOTE_BYTES)?;
    let verified = VerifiedTlogCore::verify_checkpoint_note(
        hasher,
        verifier,
        &cp_bytes,
        expected_origin,
        required_vkeys,
    )?;

    let tree_size = verified.tree_size();
    let expected_root = verified.root_hash();

    let mut entry_bundles_checked: u64 = 0;
    let mut hash_tiles_checked: u64 = 0;
    let mut right_edge_partials: [Option<Vec<Hash32>>; (MAX_TILE_LEVEL_U64 as usize) + 1] =
        Default::default();

    // Level 0: verify every entry bundle against its level-0 hash tile.
    let full_l0 = VerifiedTlogCore::tile_full_count(tree_size, 0);
    let partial_l0 = VerifiedTlogCore::tile_partial_width(tree_size, 0);
    // Grows as tiles are read. A signed `tree_size` can still be absurd, so it never sizes a buffer.
    let mut prev_full_roots = Vec::new();

    for tile_idx in 0..full_l0 {
        let (_, hashes) = read_bundle(fs, hasher, public_dir, tile_idx, TILE_WIDTH, TILE_WIDTH)?;
        entry_bundles_checked += 1;
        hash_tiles_checked += 1;
        prev_full_roots.push(balanced_root(hasher, &hashes)?);
    }
    if partial_l0 > 0 {
        let width = usize::from(partial_l0);
        let (_, hashes) = read_bundle(fs, hasher, public_dir, full_l0, width, width)?;
        entry_bundles_checked += 1;
        hash_tiles_checked += 1;
        right_edge_partials[0] = Some(hashes);
    }

    // Levels 1..=7: verify every tile matches the balanced roots of level (L - 1) full tiles.
    for level in 1..=MAX_TILE_LEVEL_U64 {
        let full_cnt = VerifiedTlogCore::tile_full_count(tree_size, level);
        let partial_w = VerifiedTlogCore::tile_partial_width(tree_size, level);
        if full_cnt == 0 && partial_w == 0 {
            if !prev_full_roots.is_empty() {
                return Err(StoreError::Corruption(format!(
                    "internal tile count mismatch at level {level}"
                )));
            }
            break;
        }

        let expected_entries = full_cnt
            .checked_mul(TILE_WIDTH as u64)
            .and_then(|v| v.checked_add(u64::from(partial_w)))
            .ok_or_else(|| StoreError::Corruption("tile entry count overflow".to_string()))?;
        if prev_full_roots.len() as u64 != expected_entries {
            return Err(StoreError::Corruption(format!(
                "level {level} expected {expected_entries} child roots, found {}",
                prev_full_roots.len()
            )));
        }

        let mut next_full_roots = Vec::with_capacity(full_cnt as usize);
        for tile_idx in 0..full_cnt {
            let tile_hashes = read_hash_tile(fs, public_dir, level, tile_idx, None)?;
            hash_tiles_checked += 1;
            let start = (tile_idx as usize) * TILE_WIDTH;
            let expected_slice = &prev_full_roots[start..start + TILE_WIDTH];
            if tile_hashes.as_slice() != expected_slice {
                return Err(StoreError::Corruption(format!(
                    "hash tile ({level}, {tile_idx}) disagrees with level {} child tiles",
                    level - 1
                )));
            }
            next_full_roots.push(balanced_root(hasher, &tile_hashes)?);
        }

        if partial_w > 0 {
            let tile_hashes = read_hash_tile(fs, public_dir, level, full_cnt, Some(partial_w))?;
            hash_tiles_checked += 1;
            let start = (full_cnt as usize) * TILE_WIDTH;
            let expected_slice = &prev_full_roots[start..start + usize::from(partial_w)];
            if tile_hashes.as_slice() != expected_slice {
                return Err(StoreError::Corruption(format!(
                    "partial hash tile ({level}, {full_cnt}).p/{partial_w} disagrees with level {} child tiles",
                    level - 1
                )));
            }
            right_edge_partials[usize::from(level)] = Some(tile_hashes);
        }

        prev_full_roots = next_full_roots;
    }

    // The partial tiles on the right edge hold the frontier, which must hash to the signed root.
    let mut peaks = Vec::new();
    for tile in right_edge_partials.iter().rev().flatten() {
        push_peaks(hasher, tile, &mut peaks)?;
    }
    if VerifiedFrontier::resume(hasher, tree_size, peaks, expected_root).is_none() {
        return Err(StoreError::Corruption(format!(
            "audited tile root does not match checkpoint root at tree_size={tree_size}"
        )));
    }

    Ok(AuditSummary {
        tree_size,
        root_hash: expected_root,
        verified_checkpoint: verified,
        entry_bundles_checked,
        hash_tiles_checked,
    })
}

// ---------------------------------------------------------------------------
// Minimal-read cached C2SP tile reader for RFC 9162 PATH & SUBPROOF
// ---------------------------------------------------------------------------

struct TileReader<'a, F: StoreFs, H: HashOracle> {
    fs: &'a F,
    hasher: &'a H,
    public_dir: &'a str,
    tree_size: u64,
    cache: HashMap<(u8, u64), Vec<Hash32>>,
}

impl<'a, F: StoreFs, H: HashOracle> TileReader<'a, F, H> {
    fn new(fs: &'a F, hasher: &'a H, public_dir: &'a str, tree_size: u64) -> Self {
        Self {
            fs,
            hasher,
            public_dir,
            tree_size,
            cache: HashMap::new(),
        }
    }

    fn load_tile<'c>(
        fs: &F,
        public_dir: &str,
        tree_size: u64,
        cache: &'c mut HashMap<(u8, u64), Vec<Hash32>>,
        level: u8,
        tile_idx: u64,
    ) -> Result<&'c [Hash32], StoreError> {
        if let Entry::Vacant(slot) = cache.entry((level, tile_idx)) {
            let full_cnt = VerifiedTlogCore::tile_full_count(tree_size, level);
            let partial_width = if tile_idx < full_cnt {
                None
            } else if tile_idx == full_cnt {
                let w = VerifiedTlogCore::tile_partial_width(tree_size, level);
                if w == 0 {
                    return Err(StoreError::Corruption(format!(
                        "tile ({level}, {tile_idx}) out of bounds for tree_size={tree_size}"
                    )));
                }
                Some(w)
            } else {
                return Err(StoreError::Corruption(format!(
                    "tile ({level}, {tile_idx}) out of bounds for tree_size={tree_size}"
                )));
            };
            let hashes = match read_hash_tile(fs, public_dir, level, tile_idx, partial_width) {
                Ok(h) => h,
                Err(StoreError::Fs(crate::fs::FsError::NotFound(_))) => match partial_width {
                    Some(w) => {
                        let mut full = read_hash_tile(fs, public_dir, level, tile_idx, None)?;
                        full.truncate(w as usize);
                        full
                    }
                    None => {
                        return Err(StoreError::Fs(crate::fs::FsError::NotFound(format!(
                            "missing full hash tile ({level}, {tile_idx})"
                        ))));
                    }
                },
                Err(e) => return Err(e),
            };
            slot.insert(hashes);
        }
        Ok(cache[&(level, tile_idx)].as_slice())
    }

    /// Compute `MTH(leaves[lo .. lo + 2^height_bits])` for an aligned power-of-two subtree.
    fn aligned_subtree_hash(&mut self, lo: u64, height_bits: u32) -> Result<Hash32, StoreError> {
        let level = (height_bits / 8) as u8;
        let chunk = 1usize << (height_bits % 8);
        let global_entry = lo >> (8 * u32::from(level));
        let tile_idx = global_entry / (TILE_WIDTH as u64);
        let offset = (global_entry % (TILE_WIDTH as u64)) as usize;

        let tile = Self::load_tile(
            self.fs,
            self.public_dir,
            self.tree_size,
            &mut self.cache,
            level,
            tile_idx,
        )?;
        if offset + chunk > tile.len() {
            return Err(StoreError::Corruption(format!(
                "tile ({level}, {tile_idx}) length {} too short for slice {}..{}",
                tile.len(),
                offset,
                offset + chunk
            )));
        }
        balanced_root(self.hasher, &tile[offset..offset + chunk])
    }

    /// Compute `MTH(leaves[lo..hi])` for any RFC 9162 split-aligned range `0 <= lo < hi <= tree_size`.
    fn subtree_hash(&mut self, lo: u64, hi: u64) -> Result<Hash32, StoreError> {
        if lo >= hi || hi > self.tree_size {
            return Err(StoreError::Corruption(format!(
                "invalid subtree range [{lo}, {hi}) for tree_size={}",
                self.tree_size
            )));
        }

        let mut peaks = Vec::new();
        let mut cur = lo;
        let mut rem = hi - lo;
        while rem > 0 {
            let bit = 63 - rem.leading_zeros();
            let span = 1u64 << bit;
            peaks.push(self.aligned_subtree_hash(cur, bit)?);
            cur += span;
            rem -= span;
        }

        let mut i = peaks.len() - 1;
        let mut acc = peaks[i];
        while i > 0 {
            i -= 1;
            acc = hash_node(self.hasher, &peaks[i], &acc);
        }
        Ok(acc)
    }
}

fn build_inclusion_rec<F: StoreFs, H: HashOracle>(
    reader: &mut TileReader<'_, F, H>,
    lo: u64,
    hi: u64,
    index: u64,
    out: &mut Vec<Hash32>,
) -> Result<(), StoreError> {
    let n = hi - lo;
    if n <= 1 {
        return Ok(());
    }
    let k = lp2_u64(n);
    if index < lo + k {
        build_inclusion_rec(reader, lo, lo + k, index, out)?;
        out.push(reader.subtree_hash(lo + k, hi)?);
    } else {
        build_inclusion_rec(reader, lo + k, hi, index, out)?;
        out.push(reader.subtree_hash(lo, lo + k)?);
    }
    Ok(())
}

fn build_consistency_rec<F: StoreFs, H: HashOracle>(
    reader: &mut TileReader<'_, F, H>,
    lo: u64,
    hi: u64,
    m: u64,
    is_complete_old: bool,
    out: &mut Vec<Hash32>,
) -> Result<(), StoreError> {
    let n = hi - lo;
    if m == n {
        if !is_complete_old {
            out.push(reader.subtree_hash(lo, hi)?);
        }
        return Ok(());
    }
    let k = lp2_u64(n);
    if m <= k {
        build_consistency_rec(reader, lo, lo + k, m, is_complete_old, out)?;
        out.push(reader.subtree_hash(lo + k, hi)?);
    } else {
        build_consistency_rec(reader, lo + k, hi, m - k, false, out)?;
        out.push(reader.subtree_hash(lo, lo + k)?);
    }
    Ok(())
}
