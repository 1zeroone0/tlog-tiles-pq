//! Roll-forward crash-consistent C2SP `tlog-tiles` store ([`LogStore`]).
//!
//! Directory layout under `<root>`:
//! - `<root>/staging/` — private staging directory (never served; wiped on [`LogStore::open`]).
//! - `<root>/public/checkpoint` — single atomic commit point.
//! - `<root>/public/tile/<L>/<N>[.p/<W>]` — immutable C2SP hash tiles (`L in 0..=7`).
//! - `<root>/public/tile/entries/<N>[.p/<W>]` — immutable C2SP entry bundles (the de facto WAL).

use std::fmt;

use tlog_core::contract::{
    AppendError, BundleError, HashOracle, MerkleContract, NoteError, PolicyAndWitnessContract,
    ProofError, SignatureOracle, TileAndBundleContract, TilePathError,
};
use tlog_core::policy_witness::validate_origin_or_cosigner_name;
use tlog_core::spec::{
    Frontier, Hash32, TilePath, VerifierKey, HASH_LEN, MAX_BUNDLE_BYTES, MAX_NOTE_BYTES,
    MAX_TILE_LEVEL_U64, TILE_WIDTH,
};
use tlog_core::VerifiedTlogCore;
use vstd::prelude::Ghost;

use crate::fs::{join_path, parent_dir, trim_trailing_slashes, FsError, StoreFs};
use crate::proofs::verify_entry_bundle_against_l0_tile;

/// Errors produced by [`LogStore`], proof builders, and offline auditors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoreError {
    Fs(FsError),
    Proof(ProofError),
    TilePath(TilePathError),
    Bundle(BundleError),
    Note(NoteError),
    Append(AppendError),
    /// Store encountered an I/O or fork failure and is permanently fail-stopped.
    Poisoned,
    /// Process PID changed since [`LogStore::open`] (post-`fork` write prevented).
    ForkDetected {
        expected_pid: u32,
        actual_pid: u32,
    },
    /// `append_batch` was called with zero entries.
    EmptyBatch,
    /// Timestamp must be strictly greater than zero (`> 0`).
    InvalidTimestamp,
    /// Timestamp is earlier than the last checkpoint's.
    ///
    /// A cosignature says "as of this time, this is the largest tree I have seen", so signing a
    /// larger tree with an earlier time would contradict the previous signature.
    TimestampWentBack {
        last: u64,
        given: u64,
    },
    /// Origin breaks the C2SP rule: 1 to 255 bytes of UTF-8 with no spaces, `+` or control characters.
    InvalidOrigin,
    /// Checkpoint signer returned an error.
    SignerFailed(String),
    /// Signer produced a valid note whose `tree_size` or `root_hash` disagreed with the batch.
    CheckpointMismatch(String),
    /// On-disk tiles, bundles, or checkpoint failed integrity verification.
    Corruption(String),
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fs(e) => write!(f, "filesystem error: {e}"),
            Self::Proof(e) => write!(f, "proof error: {e:?}"),
            Self::TilePath(e) => write!(f, "tile path error: {e:?}"),
            Self::Bundle(e) => write!(f, "entry bundle error: {e:?}"),
            Self::Note(e) => write!(f, "signed note error: {e:?}"),
            Self::Append(e) => write!(f, "append error: {e:?}"),
            Self::Poisoned => write!(f, "store is permanently poisoned after a prior error"),
            Self::ForkDetected {
                expected_pid,
                actual_pid,
            } => write!(
                f,
                "fork detected: store opened by pid {expected_pid}, write attempted by pid {actual_pid}"
            ),
            Self::EmptyBatch => write!(f, "cannot append an empty batch"),
            Self::InvalidTimestamp => write!(f, "checkpoint timestamp must be > 0"),
            Self::TimestampWentBack { last, given } => write!(
                f,
                "timestamp {given} is earlier than the last checkpoint's ({last}); check the clock"
            ),
            Self::InvalidOrigin => write!(f, "invalid C2SP log origin"),
            Self::SignerFailed(msg) => write!(f, "checkpoint signer failed: {msg}"),
            Self::CheckpointMismatch(msg) => write!(f, "signed checkpoint mismatch: {msg}"),
            Self::Corruption(msg) => write!(f, "on-disk log corruption: {msg}"),
        }
    }
}

impl std::error::Error for StoreError {}

impl From<FsError> for StoreError {
    fn from(e: FsError) -> Self {
        Self::Fs(e)
    }
}

impl From<ProofError> for StoreError {
    fn from(e: ProofError) -> Self {
        Self::Proof(e)
    }
}

impl From<TilePathError> for StoreError {
    fn from(e: TilePathError) -> Self {
        Self::TilePath(e)
    }
}

impl From<BundleError> for StoreError {
    fn from(e: BundleError) -> Self {
        Self::Bundle(e)
    }
}

impl From<NoteError> for StoreError {
    fn from(e: NoteError) -> Self {
        Self::Note(e)
    }
}

impl From<AppendError> for StoreError {
    fn from(e: AppendError) -> Self {
        Self::Append(e)
    }
}

/// Explicit signing capability invoked strictly AFTER all entry bundles and hash tiles are synced.
pub trait CheckpointSigner {
    /// Produce a canonical C2SP signed-note checkpoint for `(origin, tree_size, root_hash, timestamp_unix_s)`.
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError>;

    /// Policy verifier keys that every published checkpoint must satisfy via `verify_checkpoint_note`.
    fn required_vkeys(&self) -> &[VerifierKey];
}

impl<S: CheckpointSigner + ?Sized> CheckpointSigner for &mut S {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        (**self).sign_checkpoint(origin, tree_size, root_hash, timestamp_unix_s)
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        (**self).required_vkeys()
    }
}

/// Receipt returned strictly after a batch is durably committed and published in `public/checkpoint`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BatchReceipt {
    /// Zero-based leaf index of the first entry in the committed batch.
    pub start_index: u64,
    /// New durable tree size (`start_index + batch.len()`).
    pub end_size: u64,
    /// New Merkle root hash committed in `public/checkpoint`.
    pub root_hash: Hash32,
    /// Exact signed checkpoint note bytes atomically published to `public/checkpoint`.
    pub checkpoint_bytes: Vec<u8>,
}

/// Roll-forward crash-consistent C2SP `tlog-tiles` store with zero ambient I/O or clocks.
pub struct LogStore<F: StoreFs, H: HashOracle, V: SignatureOracle, S: CheckpointSigner> {
    fs: F,
    _dir_lock: F::DirLock,
    hasher: H,
    verifier: V,
    signer: S,
    root_dir: String,
    public_dir: String,
    staging_dir: String,
    origin: Vec<u8>,
    owner_pid: u32,
    poisoned: bool,
    frontier: Frontier,
    root_hash: Hash32,
    checkpoint_bytes: Option<Vec<u8>>,
    last_timestamp: u64,
    staging_seq: u64,
}

impl<F: StoreFs, H: HashOracle, V: SignatureOracle, S: CheckpointSigner> LogStore<F, H, V, S> {
    /// Open or create the log at `root_dir`, finishing any append that a crash interrupted.
    ///
    /// An append writes its entries first, then their hash tiles, then the checkpoint. So entries
    /// past the checkpoint are an unfinished append, and opening hashes and signs them.
    ///
    /// Opening fails, and signs nothing, if:
    /// - another store holds the directory lock,
    /// - the checkpoint does not verify, or the tiles do not hash to its root,
    /// - the bundle holding the last committed entry does not match its level-0 tile,
    /// - an entry past the checkpoint does not match a tile that already covers it,
    /// - tiles cover entries that are missing, or
    /// - it would have to sign with an earlier time than the checkpoint's.
    ///
    /// Only the right edge is read, so opening stays fast. [`audit_log_dir`](crate::audit_log_dir)
    /// checks every entry. Neither can notice that the whole directory was replaced by an older
    /// copy: only someone who remembers the newer checkpoint, such as a witness, can.
    pub fn open(
        mut fs: F,
        hasher: H,
        verifier: V,
        signer: S,
        root_dir: impl Into<String>,
        origin: Vec<u8>,
        recovery_timestamp_unix_s: u64,
    ) -> Result<Self, StoreError> {
        if recovery_timestamp_unix_s == 0 {
            return Err(StoreError::InvalidTimestamp);
        }
        if validate_origin_or_cosigner_name(&origin, true).is_err() {
            return Err(StoreError::InvalidOrigin);
        }
        let raw_root = root_dir.into();
        let root_dir = trim_trailing_slashes(&raw_root).to_string();
        if root_dir.is_empty() {
            return Err(StoreError::Fs(FsError::InvalidPath(
                "empty root directory".to_string(),
            )));
        }

        // 1. Acquire exclusive directory-fd lock & capture owning PID.
        let dir_lock = fs.lock_dir_exclusive(&root_dir)?;
        let owner_pid = fs.current_pid();

        // 2. Ensure separated staging/ and public/ directories exist and are synced.
        ensure_dir_synced(&mut fs, &root_dir, "staging")?;
        ensure_dir_synced(&mut fs, &root_dir, "public")?;

        let staging_dir = join_path(&root_dir, "staging");
        let public_dir = join_path(&root_dir, "public");

        // 3. Clean any leftover temp files from staging/ (never served publicly).
        let leftover = fs.list_dir(&staging_dir)?;
        if !leftover.is_empty() {
            for name in leftover {
                let stale_path = join_path(&staging_dir, &name);
                fs.remove_file(&stale_path)?;
            }
            fs.sync_dir(&staging_dir)?;
        }

        // 4. Verify existing public/checkpoint (fail-stop on any corruption — NEVER re-sign over it).
        let checkpoint_path = join_path(&public_dir, "checkpoint");
        let (base_size, base_root, last_timestamp, checkpoint_bytes) =
            if fs.exists(&checkpoint_path)? {
                let raw_cp = fs.read_file(&checkpoint_path, MAX_NOTE_BYTES)?;
                let verified = VerifiedTlogCore::verify_checkpoint_note(
                    &hasher,
                    &verifier,
                    &raw_cp,
                    &origin,
                    signer.required_vkeys(),
                )?;
                (
                    verified.tree_size(),
                    verified.root_hash(),
                    verified.min_cosig_timestamp().unwrap_or(0),
                    Some(raw_cp),
                )
            } else {
                (0, hasher.sha256(&[]), 0, None)
            };

        // 5. Reconstruct compact O(log n) right-edge frontier at base_size & verify against base_root.
        let base_frontier = reconstruct_frontier_from_tiles(&fs, &hasher, &public_dir, base_size)?;
        let reconstructed_root = frontier_fold(&hasher, &base_frontier);
        if reconstructed_root != base_root {
            return Err(StoreError::Corruption(format!(
                "reconstructed right-edge frontier root does not match checkpoint root at tree_size={base_size}"
            )));
        }

        // 6. The bundle holding the last committed entry must match its level-0 tile.
        if base_size > 0 {
            let index = (base_size - 1) / TILE_WIDTH as u64;
            let width = base_size - index * TILE_WIDTH as u64;
            verify_entry_bundle_against_l0_tile(
                &fs,
                &hasher,
                &public_dir,
                index,
                partial_width(width as usize),
            )?;
        }

        // 7. Find an unfinished append. Tiles are written only once their entries are durable, so
        //    tiles that cover more than the entries mean that entries were lost.
        let entries_size = covered_size(&fs, &public_dir, entry_bundle, base_size)?;
        let hashed_size = covered_size(&fs, &public_dir, leaf_tile, base_size)?;
        if entries_size < base_size.max(hashed_size) {
            return Err(StoreError::Corruption(format!(
                "entries are missing: bundles cover {entries_size}, but the checkpoint covers {base_size} and the level-0 tiles cover {hashed_size}"
            )));
        }

        let mut store = Self {
            fs,
            _dir_lock: dir_lock,
            hasher,
            verifier,
            signer,
            root_dir,
            public_dir,
            staging_dir,
            origin,
            owner_pid,
            poisoned: false,
            frontier: base_frontier,
            root_hash: base_root,
            checkpoint_bytes,
            last_timestamp,
            staging_seq: 0,
        };

        if entries_size > base_size {
            store.check_timestamp(recovery_timestamp_unix_s)?;
            store.finish_append(hashed_size, entries_size, recovery_timestamp_unix_s)?;
        }

        Ok(store)
    }

    /// Append a non-empty batch of entries using the strict 6-step roll-forward commit protocol.
    ///
    /// On ANY error in Steps 1–5, the store permanently sets `poisoned = true` and returns `Err`
    /// without mutating in-memory `tree_size`, `frontier`, or `root_hash`.
    pub fn append_batch<E: AsRef<[u8]>>(
        &mut self,
        entries: &[E],
        timestamp_unix_s: u64,
    ) -> Result<BatchReceipt, StoreError> {
        if self.poisoned {
            return Err(StoreError::Poisoned);
        }
        let pid = self.fs.current_pid();
        if pid != self.owner_pid {
            self.poisoned = true;
            return Err(StoreError::ForkDetected {
                expected_pid: self.owner_pid,
                actual_pid: pid,
            });
        }
        if entries.is_empty() {
            return Err(StoreError::EmptyBatch);
        }
        self.check_timestamp(timestamp_unix_s)?;

        let old_size = self.frontier.tree_size;
        let new_size = old_size
            .checked_add(entries.len() as u64)
            .ok_or(StoreError::Append(AppendError::TreeSizeOverflow))?;

        // Validate every entry length <= MAX_ENTRY_BYTES and precompute leaf hashes before I/O.
        let mut new_leaf_hashes = Vec::with_capacity(entries.len());
        for entry in entries {
            let lh = VerifiedTlogCore::leaf_hash(&self.hasher, entry.as_ref())?;
            new_leaf_hashes.push(lh);
        }

        match self.append_batch_durable(
            entries,
            &new_leaf_hashes,
            old_size,
            new_size,
            timestamp_unix_s,
        ) {
            Ok(receipt) => Ok(receipt),
            Err(err) => {
                self.poisoned = true;
                Err(err)
            }
        }
    }

    /// The store has no clock, so a time far in the future is signed as given and then blocks every
    /// earlier one. Equal times are fine: two batches can land in the same second.
    fn check_timestamp(&self, given: u64) -> Result<(), StoreError> {
        if given == 0 {
            return Err(StoreError::InvalidTimestamp);
        }
        if given < self.last_timestamp {
            return Err(StoreError::TimestampWentBack {
                last: self.last_timestamp,
                given,
            });
        }
        Ok(())
    }

    /// Current durably committed tree size.
    pub fn tree_size(&self) -> u64 {
        self.frontier.tree_size
    }

    /// Current durably committed Merkle root hash.
    pub fn root_hash(&self) -> Hash32 {
        self.root_hash
    }

    /// Current compact O(log n) right-edge Merkle frontier (`<= 64` hashes).
    pub fn frontier(&self) -> &Frontier {
        &self.frontier
    }

    /// C2SP log origin bytes.
    pub fn origin(&self) -> &[u8] {
        &self.origin
    }

    /// Root store directory path (`<root>`).
    pub fn root_dir(&self) -> &str {
        &self.root_dir
    }

    /// Public serving directory path (`<root>/public`).
    pub fn public_dir(&self) -> &str {
        &self.public_dir
    }

    /// Private staging directory path (`<root>/staging`).
    pub fn staging_dir(&self) -> &str {
        &self.staging_dir
    }

    /// Returns `true` if the store has permanently fail-stopped after an I/O or fork error.
    pub fn is_poisoned(&self) -> bool {
        self.poisoned
    }

    /// Latest durably published signed checkpoint note bytes (`None` for an empty fresh log).
    pub fn checkpoint_bytes(&self) -> Option<&[u8]> {
        self.checkpoint_bytes.as_deref()
    }

    /// Timestamp of the newest checkpoint (0 if none). New checkpoints cannot be earlier.
    ///
    /// Only ML-DSA cosignatures carry a time, so an Ed25519-only log starts again from 0 on reopen.
    pub fn last_timestamp(&self) -> u64 {
        self.last_timestamp
    }

    /// Shared reference to the underlying [`StoreFs`] capability.
    pub fn fs(&self) -> &F {
        &self.fs
    }

    /// Shared reference to the [`HashOracle`].
    pub fn hasher(&self) -> &H {
        &self.hasher
    }

    /// Shared reference to the [`SignatureOracle`].
    pub fn verifier(&self) -> &V {
        &self.verifier
    }

    /// Close the store, releasing the directory lock before returning the [`StoreFs`] capability.
    pub fn into_fs(self) -> F {
        drop(self._dir_lock);
        self.fs
    }

    /// Steps 1–6 of the roll-forward commit protocol.
    /// Any error returned before Step 6 leaves in-memory state untouched and triggers poisoning.
    fn append_batch_durable<E: AsRef<[u8]>>(
        &mut self,
        entries: &[E],
        new_leaf_hashes: &[Hash32],
        old_size: u64,
        new_size: u64,
        timestamp_unix_s: u64,
    ) -> Result<BatchReceipt, StoreError> {
        // Step 1 (Entry bundles FIRST — the de facto WAL).
        let completed_bundles = self.write_entry_bundles(entries, old_size)?;

        // Step 2 (Hash tiles SECOND — levels 0..=7).
        let completed_tiles = self.write_hash_tiles(old_size, new_leaf_hashes)?;

        // Step 3 (Hard Gate): ALL file + directory syncs in Steps 1–2 have succeeded.
        let (candidate_frontier, candidate_root) =
            advance_frontier(&self.hasher, &self.frontier, new_leaf_hashes)?;

        // Step 4 (Sign + Self-Verify + Stage) & Step 5 (Atomic Publish + sync_dir).
        let cp_bytes =
            self.sign_and_publish_checkpoint(new_size, candidate_root, timestamp_unix_s)?;

        // Step 6 (Post-Commit Only): advance in-memory state, then best-effort GC superseded partials.
        self.frontier = candidate_frontier;
        self.root_hash = candidate_root;
        self.checkpoint_bytes = Some(cp_bytes.clone());
        self.last_timestamp = timestamp_unix_s;

        self.cleanup_superseded_partials(&completed_bundles, &completed_tiles);

        Ok(BatchReceipt {
            start_index: old_size,
            end_size: new_size,
            root_hash: candidate_root,
            checkpoint_bytes: cp_bytes,
        })
    }

    /// Finish an interrupted append: check, hash and sign the durable entries past the checkpoint.
    ///
    /// Level-0 tiles already cover the first `hashed_size` of the log's `entries_size` entries.
    fn finish_append(
        &mut self,
        hashed_size: u64,
        entries_size: u64,
        timestamp_unix_s: u64,
    ) -> Result<(), StoreError> {
        let base_size = self.tree_size();
        let tile_w = TILE_WIDTH as u64;
        let mut new_leaf_hashes = Vec::new();
        let mut completed_bundles = Vec::new();

        let mut next = base_size;
        while next < entries_size {
            let index = next / tile_w;
            let start = index * tile_w;
            let width = (entries_size - start).min(tile_w) as usize;
            let rel = encode_tile_path_str(entry_bundle(index, partial_width(width)))?;
            let raw = self
                .fs
                .read_file(&join_path(&self.public_dir, &rel), MAX_BUNDLE_BYTES)?;
            let mut hashes = Vec::with_capacity(width);
            for entry in VerifiedTlogCore::decode_entry_bundle(&raw, width)? {
                hashes.push(VerifiedTlogCore::leaf_hash(&self.hasher, &entry)?);
            }

            // If the checkpoint was lost, tiles are the only record of what it covered. Matching
            // them is what stops an entry edited since then from being signed as if it were new.
            let hashed = hashed_size.saturating_sub(start).min(width as u64) as usize;
            if hashed > 0 {
                let tile =
                    read_hash_tile(&self.fs, &self.public_dir, 0, index, partial_width(hashed))?;
                if hashes[..hashed] != tile {
                    return Err(StoreError::Corruption(format!(
                        "entry bundle '{rel}' does not match the level-0 tile that covers it"
                    )));
                }
            }

            // Write the same bytes again. A process killed between rename and directory sync leaves
            // a bundle that is visible now but would vanish if the power failed after signing.
            self.write_public_object_atomic(&rel, &raw)?;

            if width == TILE_WIDTH {
                completed_bundles.push(index);
            }
            new_leaf_hashes.extend_from_slice(&hashes[(next - start) as usize..]);
            next = start + width as u64;
        }

        // Step 2: regenerate and sync all affected right-edge hash tiles (levels 0..=7).
        let completed_tiles = self.write_hash_tiles(base_size, &new_leaf_hashes)?;

        // Advance frontier deterministically.
        let (candidate_frontier, candidate_root) =
            advance_frontier(&self.hasher, &self.frontier, &new_leaf_hashes)?;

        // Defense-in-depth: confirm on-disk right-edge tiles reconstruct candidate_root.
        let check_frontier = reconstruct_frontier_from_tiles(
            &self.fs,
            &self.hasher,
            &self.public_dir,
            entries_size,
        )?;
        if frontier_fold(&self.hasher, &check_frontier) != candidate_root {
            return Err(StoreError::Corruption(
                "regenerated right-edge tiles disagree with recovered root hash".to_string(),
            ));
        }

        // Steps 4–5: sign, self-verify, stage, rename, and sync public/.
        let cp_bytes =
            self.sign_and_publish_checkpoint(entries_size, candidate_root, timestamp_unix_s)?;

        // Step 6: update in-memory state and best-effort GC superseded partials.
        self.frontier = candidate_frontier;
        self.root_hash = candidate_root;
        self.checkpoint_bytes = Some(cp_bytes);
        self.last_timestamp = timestamp_unix_s;
        self.cleanup_superseded_partials(&completed_bundles, &completed_tiles);

        Ok(())
    }

    /// Step 1: Write all extended/new partial and full entry bundles in ascending index order.
    /// Returns the indices of bundles that transitioned from partial to full in this batch.
    fn write_entry_bundles<E: AsRef<[u8]>>(
        &mut self,
        entries: &[E],
        old_size: u64,
    ) -> Result<Vec<u64>, StoreError> {
        let mut completed_bundles = Vec::new();
        let mut bundle_idx = old_size / (TILE_WIDTH as u64);
        let old_rem = (old_size % (TILE_WIDTH as u64)) as usize;
        let mut cursor = 0usize;

        if old_rem > 0 {
            let existing_rel = encode_tile_path_str(TilePath::EntryBundle {
                index: bundle_idx,
                partial_width: Some(old_rem as u8),
            })?;
            let existing_raw = self.fs.read_file(
                &join_path(&self.public_dir, &existing_rel),
                MAX_BUNDLE_BYTES,
            )?;
            let mut bundle_entries = VerifiedTlogCore::decode_entry_bundle(&existing_raw, old_rem)?;
            let expected_hashes = read_hash_tile(
                &self.fs,
                &self.public_dir,
                0,
                bundle_idx,
                Some(old_rem as u8),
            )?;
            verify_prefix_hashes(&self.hasher, &bundle_entries, &expected_hashes)?;

            let take = (TILE_WIDTH - old_rem).min(entries.len());
            for entry in &entries[..take] {
                bundle_entries.push(entry.as_ref().to_vec());
            }

            let new_w = bundle_entries.len();
            let encoded = VerifiedTlogCore::encode_entry_bundle(&bundle_entries)?;
            let partial_width = if new_w == TILE_WIDTH {
                completed_bundles.push(bundle_idx);
                None
            } else {
                Some(new_w as u8)
            };
            let rel = encode_tile_path_str(TilePath::EntryBundle {
                index: bundle_idx,
                partial_width,
            })?;
            self.write_public_object_atomic(&rel, &encoded)?;

            cursor += take;
            bundle_idx += 1;
        }

        while cursor < entries.len() {
            let take = TILE_WIDTH.min(entries.len() - cursor);
            let bundle_entries: Vec<Vec<u8>> = entries[cursor..cursor + take]
                .iter()
                .map(|e| e.as_ref().to_vec())
                .collect();
            let encoded = VerifiedTlogCore::encode_entry_bundle(&bundle_entries)?;
            let partial_width = if take == TILE_WIDTH {
                None
            } else {
                Some(take as u8)
            };
            let rel = encode_tile_path_str(TilePath::EntryBundle {
                index: bundle_idx,
                partial_width,
            })?;
            self.write_public_object_atomic(&rel, &encoded)?;

            cursor += take;
            bundle_idx += 1;
        }

        Ok(completed_bundles)
    }

    /// Step 2: Compute and durably write all affected level `0..=7` full and partial hash tiles.
    /// Returns `(level, tile_idx)` pairs that transitioned from partial to full in this batch.
    fn write_hash_tiles(
        &mut self,
        old_size: u64,
        new_leaf_hashes: &[Hash32],
    ) -> Result<Vec<(u8, u64)>, StoreError> {
        let mut completed_tiles = Vec::new();
        let mut to_append: Vec<Hash32> = new_leaf_hashes.to_vec();

        for level in 0..=MAX_TILE_LEVEL_U64 {
            if to_append.is_empty() {
                break;
            }
            let old_count = old_size >> (8 * u32::from(level));
            let mut tile_idx = old_count / (TILE_WIDTH as u64);
            let old_rem = (old_count % (TILE_WIDTH as u64)) as usize;
            let mut cursor = 0usize;
            let mut next_level_hashes = Vec::new();

            if old_rem > 0 {
                let mut tile_hashes = read_hash_tile(
                    &self.fs,
                    &self.public_dir,
                    level,
                    tile_idx,
                    Some(old_rem as u8),
                )?;
                let take = (TILE_WIDTH - old_rem).min(to_append.len());
                tile_hashes.extend_from_slice(&to_append[..take]);

                let new_w = tile_hashes.len();
                let raw = serialize_hash_tile(&tile_hashes);
                let partial_width = if new_w == TILE_WIDTH {
                    completed_tiles.push((level, tile_idx));
                    next_level_hashes.push(balanced_root(&self.hasher, &tile_hashes)?);
                    None
                } else {
                    Some(new_w as u8)
                };
                let rel = encode_tile_path_str(TilePath::HashTile {
                    level,
                    index: tile_idx,
                    partial_width,
                })?;
                self.write_public_object_atomic(&rel, &raw)?;

                cursor += take;
                tile_idx += 1;
            }

            while cursor < to_append.len() {
                let take = TILE_WIDTH.min(to_append.len() - cursor);
                let slice = &to_append[cursor..cursor + take];
                let raw = serialize_hash_tile(slice);
                let partial_width = if take == TILE_WIDTH {
                    next_level_hashes.push(balanced_root(&self.hasher, slice)?);
                    None
                } else {
                    Some(take as u8)
                };
                let rel = encode_tile_path_str(TilePath::HashTile {
                    level,
                    index: tile_idx,
                    partial_width,
                })?;
                self.write_public_object_atomic(&rel, &raw)?;

                cursor += take;
                tile_idx += 1;
            }

            to_append = next_level_hashes;
        }

        Ok(completed_tiles)
    }

    /// Steps 4 & 5: Sign checkpoint, self-verify via `VerifiedTlogCore::verify_checkpoint_note`,
    /// write & sync `staging/checkpoint.tmp`, atomically rename to `public/checkpoint`, and sync `public/`.
    fn sign_and_publish_checkpoint(
        &mut self,
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        let cp_bytes =
            self.signer
                .sign_checkpoint(&self.origin, tree_size, root_hash, timestamp_unix_s)?;
        let verified = VerifiedTlogCore::verify_checkpoint_note(
            &self.hasher,
            &self.verifier,
            &cp_bytes,
            &self.origin,
            self.signer.required_vkeys(),
        )?;
        if verified.tree_size() != tree_size || verified.root_hash() != root_hash {
            return Err(StoreError::CheckpointMismatch(format!(
                "signer returned tree_size={}, expected {tree_size}",
                verified.tree_size()
            )));
        }

        let staging_cp = join_path(&self.staging_dir, "checkpoint.tmp");
        let public_cp = join_path(&self.public_dir, "checkpoint");
        self.fs.write_file_and_sync(&staging_cp, &cp_bytes)?;
        self.fs.rename(&staging_cp, &public_cp)?;
        self.fs.sync_dir(&self.public_dir)?;

        Ok(cp_bytes)
    }

    /// Stage `data` in `<root>/staging/`, sync it, create missing dirs under `public/`,
    /// atomically rename into `public/<rel_path>`, and sync the entire ancestor directory chain
    /// from the immediate parent up through `public/` (closing ProcessKill -> PowerLoss dcache holes).
    ///
    /// C2SP serves tiles and bundles as immutable, so writing different bytes over an existing one
    /// is refused. Only recovery ever writes a file twice, and it writes the same bytes.
    fn write_public_object_atomic(
        &mut self,
        rel_path: &str,
        data: &[u8],
    ) -> Result<(), StoreError> {
        let dst_path = join_path(&self.public_dir, rel_path);
        match self.fs.read_file(&dst_path, MAX_BUNDLE_BYTES) {
            Ok(existing) if existing != data => {
                return Err(StoreError::Corruption(format!(
                    "refusing to change published file '{rel_path}'"
                )));
            }
            Ok(_) | Err(FsError::NotFound(_)) => {}
            Err(e) => return Err(e.into()),
        }

        self.staging_seq = self.staging_seq.wrapping_add(1);
        let tmp_path = join_path(&self.staging_dir, &format!("obj-{}.tmp", self.staging_seq));

        self.fs.write_file_and_sync(&tmp_path, data)?;

        let rel_parent = parent_dir(rel_path).unwrap_or("");
        if !rel_parent.is_empty() {
            let _ = self
                .fs
                .mkdir_all_and_sync_new(&self.public_dir, rel_parent)?;
        }

        self.fs.rename(&tmp_path, &dst_path)?;

        sync_dir_chain(&mut self.fs, &self.public_dir, rel_parent)?;
        Ok(())
    }

    /// Step 6 best-effort GC: remove superseded partial files strictly covered by a now-durable
    /// full bundle/tile AND the already-durable checkpoint. Failures here never fail a committed batch.
    fn cleanup_superseded_partials(
        &mut self,
        completed_bundles: &[u64],
        completed_tiles: &[(u8, u64)],
    ) {
        for &index in completed_bundles {
            self.remove_partials(entry_bundle(index, None));
        }
        for &(level, index) in completed_tiles {
            self.remove_partials(TilePath::HashTile {
                level,
                index,
                partial_width: None,
            });
        }
    }

    fn remove_partials(&mut self, full: TilePath) {
        let (Ok(rel), Ok(widths)) = (
            encode_tile_path_str(full),
            partial_widths(&self.fs, &self.public_dir, full),
        ) else {
            return;
        };
        let partial_dir = join_path(&self.public_dir, &format!("{rel}.p"));
        let mut removed_any = false;
        for width in widths {
            removed_any |= self
                .fs
                .remove_file(&join_path(&partial_dir, &width.to_string()))
                .is_ok();
        }
        if removed_any {
            let _ = self.fs.sync_dir(&partial_dir);
        }
    }
}

// ---------------------------------------------------------------------------
// Shared internal helpers (used by `store.rs` and `proofs.rs`)
// ---------------------------------------------------------------------------

fn ensure_dir_synced<F: StoreFs>(fs: &mut F, root: &str, rel_dir: &str) -> Result<(), StoreError> {
    let _ = fs.mkdir_all_and_sync_new(root, rel_dir)?;
    sync_dir_chain(fs, root, rel_dir)
}

/// Syncs every directory from `root/rel_dir` upward through `root` (inclusive) so that
/// directory entries created before a `ProcessKill` are guaranteed durable before `PowerLoss`.
fn sync_dir_chain<F: StoreFs>(fs: &mut F, root: &str, rel_dir: &str) -> Result<(), StoreError> {
    let mut dirs = Vec::new();
    let mut cur = root.trim_end_matches('/').to_string();
    dirs.push(cur.clone());
    for comp in rel_dir.split('/').filter(|c| !c.is_empty()) {
        cur = join_path(&cur, comp);
        dirs.push(cur.clone());
    }
    for dir in dirs.iter().rev() {
        fs.sync_dir(dir)?;
    }
    Ok(())
}

fn verify_prefix_hashes<H: HashOracle>(
    hasher: &H,
    entries: &[Vec<u8>],
    expected_hashes: &[Hash32],
) -> Result<(), StoreError> {
    if entries.len() != expected_hashes.len() {
        return Err(StoreError::Corruption(format!(
            "entry bundle prefix length {} disagrees with committed tile width {}",
            entries.len(),
            expected_hashes.len()
        )));
    }
    for (i, (entry, expected)) in entries.iter().zip(expected_hashes.iter()).enumerate() {
        let actual = VerifiedTlogCore::leaf_hash(hasher, entry)?;
        if actual != *expected {
            return Err(StoreError::Corruption(format!(
                "durable entry bundle disagrees with committed leaf hash at offset {i}"
            )));
        }
    }
    Ok(())
}

/// Path of the entry bundle at `index`.
fn entry_bundle(index: u64, partial_width: Option<u8>) -> TilePath {
    TilePath::EntryBundle {
        index,
        partial_width,
    }
}

/// Path of the level-0 hash tile at `index`, which holds the leaf hashes of the same entries.
fn leaf_tile(index: u64, partial_width: Option<u8>) -> TilePath {
    TilePath::HashTile {
        level: 0,
        index,
        partial_width,
    }
}

/// C2SP names a full file (256 items) without a width, and a partial one with it.
fn partial_width(width: usize) -> Option<u8> {
    debug_assert!((1..=TILE_WIDTH).contains(&width));
    u8::try_from(width).ok()
}

/// How many entries the files named by `path` cover, looking from entry `from` onwards: every full
/// file in a row, then the widest partial file after them.
fn covered_size<F: StoreFs>(
    fs: &F,
    public_dir: &str,
    path: fn(u64, Option<u8>) -> TilePath,
    from: u64,
) -> Result<u64, StoreError> {
    let mut index = from / TILE_WIDTH as u64;
    while fs.exists(&join_path(
        public_dir,
        &encode_tile_path_str(path(index, None))?,
    ))? {
        index += 1;
    }
    let widest = partial_widths(fs, public_dir, path(index, None))?
        .into_iter()
        .max()
        .unwrap_or(0);
    index
        .checked_mul(TILE_WIDTH as u64)
        .and_then(|n| n.checked_add(u64::from(widest)))
        .ok_or(StoreError::Append(AppendError::TreeSizeOverflow))
}

/// Widths of the partial files `<full>.p/<width>`.
///
/// Dotfiles are skipped, because macOS leaves a `.DS_Store` in any folder opened in Finder and no
/// C2SP name starts with a dot. Any other stray name is an error, since the store never writes one.
fn partial_widths<F: StoreFs>(
    fs: &F,
    public_dir: &str,
    full: TilePath,
) -> Result<Vec<u8>, StoreError> {
    let dir_rel = format!("{}.p", encode_tile_path_str(full)?);
    let dir = join_path(public_dir, &dir_rel);
    let mut widths = Vec::new();
    if !fs.exists(&dir)? {
        return Ok(widths);
    }
    for name in fs.list_dir(&dir)? {
        if name.starts_with('.') {
            continue;
        }
        match VerifiedTlogCore::decode_tile_path(format!("{dir_rel}/{name}").as_bytes()) {
            Ok(
                TilePath::EntryBundle {
                    partial_width: Some(width),
                    ..
                }
                | TilePath::HashTile {
                    partial_width: Some(width),
                    ..
                },
            ) => widths.push(width),
            _ => {
                return Err(StoreError::Corruption(format!(
                    "unexpected file '{name}' in '{dir}'"
                )));
            }
        }
    }
    Ok(widths)
}

/// RFC 9162 interior node hash: `SHA-256(0x01 || left || right)`.
pub(crate) fn hash_node<H: HashOracle>(hasher: &H, left: &Hash32, right: &Hash32) -> Hash32 {
    let mut buf = [0u8; 1 + 2 * HASH_LEN];
    buf[0] = 1u8;
    buf[1..1 + HASH_LEN].copy_from_slice(&left.0);
    buf[1 + HASH_LEN..].copy_from_slice(&right.0);
    hasher.sha256(&buf)
}

/// Largest power of two strictly less than `n` (`n >= 2`), overflow-free across all `u64`.
pub(crate) fn lp2_u64(n: u64) -> u64 {
    debug_assert!(n >= 2);
    1u64 << (63 - (n - 1).leading_zeros())
}

/// Complete balanced binary Merkle root of a non-empty power-of-two slice of subtree hashes.
pub(crate) fn balanced_root<H: HashOracle>(
    hasher: &H,
    hashes: &[Hash32],
) -> Result<Hash32, StoreError> {
    if hashes.is_empty() || !hashes.len().is_power_of_two() {
        return Err(StoreError::Corruption(format!(
            "balanced_root requires non-empty power-of-two slice, got {}",
            hashes.len()
        )));
    }
    if hashes.len() == 1 {
        return Ok(hashes[0]);
    }
    let mut level: Vec<Hash32> = hashes.to_vec();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.as_chunks::<2>().0 {
            next.push(hash_node(hasher, &pair[0], &pair[1]));
        }
        level = next;
    }
    Ok(level[0])
}

/// Right-to-left fold of canonical frontier peaks (`spec_frontier_root`).
pub(crate) fn frontier_fold<H: HashOracle>(hasher: &H, frontier: &Frontier) -> Hash32 {
    if frontier.hashes.is_empty() {
        return hasher.sha256(&[]);
    }
    let mut i = frontier.hashes.len() - 1;
    let mut root = frontier.hashes[i];
    while i > 0 {
        i -= 1;
        root = hash_node(hasher, &frontier.hashes[i], &root);
    }
    root
}

/// Advance a cloned frontier by `leaf_hashes` via Verus-verified `VerifiedTlogCore::frontier_append`.
fn advance_frontier<H: HashOracle>(
    hasher: &H,
    base: &Frontier,
    leaf_hashes: &[Hash32],
) -> Result<(Frontier, Hash32), StoreError> {
    let mut candidate = base.clone();
    let mut root = frontier_fold(hasher, &candidate);
    for &lh in leaf_hashes {
        root = VerifiedTlogCore::frontier_append(hasher, &mut candidate, lh, Ghost::assume_new())?;
    }
    Ok((candidate, root))
}

/// Encode a C2SP [`TilePath`] to its canonical UTF-8 relative path string.
pub(crate) fn encode_tile_path_str(path: TilePath) -> Result<String, StoreError> {
    let bytes = VerifiedTlogCore::encode_tile_path(path)?;
    String::from_utf8(bytes).map_err(|_| {
        StoreError::Corruption("encoded C2SP tile path was not valid UTF-8".to_string())
    })
}

/// Serialize a slice of `Hash32` entries into raw C2SP hash tile bytes.
pub(crate) fn serialize_hash_tile(hashes: &[Hash32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(hashes.len() * HASH_LEN);
    for h in hashes {
        out.extend_from_slice(&h.0);
    }
    out
}

/// Parse raw C2SP hash tile bytes, verifying exact byte length (`expected_count * 32`).
pub(crate) fn parse_hash_tile_bytes(
    bytes: &[u8],
    expected_count: usize,
    path_desc: &str,
) -> Result<Vec<Hash32>, StoreError> {
    let expected_bytes = expected_count * HASH_LEN;
    if bytes.len() != expected_bytes {
        return Err(StoreError::Corruption(format!(
            "hash tile '{path_desc}' has {} bytes, expected {expected_bytes}",
            bytes.len()
        )));
    }
    let mut hashes = Vec::with_capacity(expected_count);
    for chunk in bytes.as_chunks::<HASH_LEN>().0 {
        hashes.push(Hash32(*chunk));
    }
    Ok(hashes)
}

/// Read and parse a full or partial hash tile from `<public_dir>/tile/<L>/<N>[.p/<W>]`.
pub(crate) fn read_hash_tile<F: StoreFs>(
    fs: &F,
    public_dir: &str,
    level: u8,
    index: u64,
    partial_width: Option<u8>,
) -> Result<Vec<Hash32>, StoreError> {
    let rel = encode_tile_path_str(TilePath::HashTile {
        level,
        index,
        partial_width,
    })?;
    let full_path = join_path(public_dir, &rel);
    let raw = fs.read_file(&full_path, TILE_WIDTH * HASH_LEN)?;
    let expected_count = match partial_width {
        Some(w) => usize::from(w),
        None => TILE_WIDTH,
    };
    parse_hash_tile_bytes(&raw, expected_count, &full_path)
}

/// Reconstruct the compact O(log n) right-edge [`Frontier`] (`<= 64` peaks) using at most 8 tile reads.
pub(crate) fn reconstruct_frontier_from_tiles<F: StoreFs, H: HashOracle>(
    fs: &F,
    hasher: &H,
    public_dir: &str,
    tree_size: u64,
) -> Result<Frontier, StoreError> {
    let mut peaks = Vec::new();
    if tree_size == 0 {
        return Ok(Frontier {
            tree_size: 0,
            hashes: peaks,
        });
    }

    for level in (0..=MAX_TILE_LEVEL_U64).rev() {
        let w = VerifiedTlogCore::tile_partial_width(tree_size, level);
        if w == 0 {
            continue;
        }
        let tile_idx = VerifiedTlogCore::tile_full_count(tree_size, level);
        let hashes = read_hash_tile(fs, public_dir, level, tile_idx, Some(w))?;
        let mut offset = 0usize;
        for bit in (0..8u32).rev() {
            let chunk = 1usize << bit;
            if usize::from(w) & chunk != 0 {
                let peak = balanced_root(hasher, &hashes[offset..offset + chunk])?;
                peaks.push(peak);
                offset += chunk;
            }
        }
    }

    Ok(Frontier {
        tree_size,
        hashes: peaks,
    })
}
