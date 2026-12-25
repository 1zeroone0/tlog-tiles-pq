//! Roll-forward crash-consistent C2SP `tlog-tiles` store and tile-based proof generator.
//!
//! Architecture:
//! - [`fs`]: Object-capability [`StoreFs`] trait and zero-`unsafe` [`RealFs`].
//! - [`store`]: [`LogStore`] with separated `staging/` and `public/` directories, strict 6-step
//!   roll-forward commit ordering, I/O fail-stop poisoning, fork PID guard, and O(log n)
//!   right-edge crash recovery.
//! - [`proofs`]: Minimal-read C2SP tile-based RFC 9162 inclusion/consistency proof generators
//!   (self-verified via `tlog-core`) and full offline auditor [`audit_log_dir`].

pub mod fs;
pub mod proofs;
pub mod store;

pub use fs::{read_at_most, FsError, RealDirLock, RealFs, StoreFs};
pub use proofs::{
    audit_log_dir, build_consistency_proof_from_tiles, build_inclusion_proof_from_tiles,
    find_leaf_in_tiles, root_from_tiles, AuditSummary,
};
pub use store::{BatchReceipt, CheckpointSigner, LogStore, StoreError};

#[cfg(test)]
mod tests {
    use std::cell::RefCell;
    use std::collections::{BTreeMap, BTreeSet};
    use std::rc::Rc;

    use tlog_core::contract::{HashOracle, MerkleContract, SignatureOracle, TileAndBundleContract};
    use tlog_core::spec::{
        Hash32, KeyId, SignatureType, TilePath, VerifierKey, ED25519_PUBLIC_KEY_LEN,
        MAX_ENTRY_BYTES, MAX_NOTE_BYTES, SIGNATURE_LINE_PREFIX, SIG_TYPE_ED25519,
    };
    use tlog_core::VerifiedTlogCore;

    use crate::fs::{join_path, parent_dir, trim_trailing_slashes, FsError, RealFs, StoreFs};
    use crate::proofs::{
        audit_log_dir, build_consistency_proof_from_tiles, build_inclusion_proof_from_tiles,
        find_leaf_in_tiles, root_from_tiles,
    };
    use crate::store::{CheckpointSigner, LogStore, StoreError};

    // -----------------------------------------------------------------------
    // Deterministic test hasher, signer, verifier, and in-memory StoreFs
    // -----------------------------------------------------------------------

    #[derive(Clone, Copy)]
    struct ToyHasher;

    impl HashOracle for ToyHasher {
        fn sha256(&self, data: &[u8]) -> Hash32 {
            let mut state: [u64; 4] = [
                0x6a09_e667_f3bc_c908,
                0xbb67_ae85_84ca_a73b,
                0x3c6e_f372_fe94_f82b,
                0xa54f_f53a_5f1d_36f1,
            ];
            for (i, byte) in data.iter().enumerate() {
                let j = i % 4;
                let mixed = (state[j] ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3);
                state[j] = mixed.rotate_left(23) ^ state[(j + 1) % 4];
            }
            let mut out = [0u8; 32];
            for (round, slot) in state.iter_mut().enumerate() {
                let len = data.len() as u64;
                *slot = (*slot ^ len).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                *slot ^= *slot >> 29;
                out[round * 8..(round + 1) * 8].copy_from_slice(&slot.to_be_bytes());
            }
            Hash32(out)
        }
    }

    fn b64_encode(input: &[u8]) -> String {
        const TABLE: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
        for chunk in input.chunks(3) {
            let b0 = usize::from(chunk[0]);
            let b1 = if chunk.len() > 1 {
                usize::from(chunk[1])
            } else {
                0
            };
            let b2 = if chunk.len() > 2 {
                usize::from(chunk[2])
            } else {
                0
            };
            out.push(char::from(TABLE[b0 >> 2]));
            out.push(char::from(TABLE[((b0 & 0x03) << 4) | (b1 >> 4)]));
            if chunk.len() > 1 {
                out.push(char::from(TABLE[((b1 & 0x0f) << 2) | (b2 >> 6)]));
            } else {
                out.push('=');
            }
            if chunk.len() > 2 {
                out.push(char::from(TABLE[b2 & 0x3f]));
            } else {
                out.push('=');
            }
        }
        out
    }

    fn mock_sig_bytes(pk: &[u8], msg: &[u8]) -> Vec<u8> {
        let mut a = Vec::with_capacity(pk.len() + msg.len());
        a.extend_from_slice(pk);
        a.extend_from_slice(msg);
        let mut b = Vec::with_capacity(msg.len() + pk.len());
        b.extend_from_slice(msg);
        b.extend_from_slice(pk);
        let mut sig = Vec::with_capacity(64);
        sig.extend_from_slice(&ToyHasher.sha256(&a).0);
        sig.extend_from_slice(&ToyHasher.sha256(&b).0);
        sig
    }

    #[derive(Clone, Copy)]
    struct MockVerifier;

    impl SignatureOracle for MockVerifier {
        fn verify_signature(
            &self,
            sig_type: SignatureType,
            public_key: &[u8],
            message: &[u8],
            raw_signature: &[u8],
        ) -> bool {
            sig_type == SignatureType::Ed25519
                && raw_signature == mock_sig_bytes(public_key, message).as_slice()
        }
    }

    #[derive(Clone)]
    struct MockSigner {
        vkeys: Vec<VerifierKey>,
        sign_calls: Rc<RefCell<usize>>,
    }

    impl MockSigner {
        fn new() -> Self {
            let key_name = b"test.example/log".to_vec();
            let public_key = vec![0x42u8; ED25519_PUBLIC_KEY_LEN];
            let mut id_pre = Vec::new();
            id_pre.extend_from_slice(&key_name);
            id_pre.push(0x0A);
            id_pre.push(SIG_TYPE_ED25519);
            id_pre.extend_from_slice(&public_key);
            let digest = ToyHasher.sha256(&id_pre);
            let key_id = KeyId([digest.0[0], digest.0[1], digest.0[2], digest.0[3]]);
            Self {
                vkeys: vec![VerifierKey {
                    key_name,
                    key_id,
                    sig_type: SignatureType::Ed25519,
                    public_key,
                }],
                sign_calls: Rc::new(RefCell::new(0)),
            }
        }

        fn call_count(&self) -> usize {
            *self.sign_calls.borrow()
        }
    }

    impl CheckpointSigner for MockSigner {
        fn sign_checkpoint(
            &mut self,
            origin: &[u8],
            tree_size: u64,
            root_hash: Hash32,
            _timestamp_unix_s: u64,
        ) -> Result<Vec<u8>, StoreError> {
            *self.sign_calls.borrow_mut() += 1;
            let vk = &self.vkeys[0];
            let mut body = Vec::new();
            body.extend_from_slice(origin);
            body.push(b'\n');
            body.extend_from_slice(tree_size.to_string().as_bytes());
            body.push(b'\n');
            body.extend_from_slice(b64_encode(&root_hash.0).as_bytes());
            body.push(b'\n');

            let sig = mock_sig_bytes(&vk.public_key, &body);
            let mut sig_blob = Vec::with_capacity(4 + sig.len());
            sig_blob.extend_from_slice(&vk.key_id.0);
            sig_blob.extend_from_slice(&sig);

            let mut note = body;
            note.push(b'\n');
            note.extend_from_slice(&SIGNATURE_LINE_PREFIX);
            note.extend_from_slice(&vk.key_name);
            note.push(b' ');
            note.extend_from_slice(b64_encode(&sig_blob).as_bytes());
            note.push(b'\n');
            Ok(note)
        }

        fn required_vkeys(&self) -> &[VerifierKey] {
            &self.vkeys
        }
    }

    #[derive(Default)]
    struct MemFsState {
        files: BTreeMap<String, Vec<u8>>,
        dirs: BTreeSet<String>,
        locked: BTreeSet<String>,
        pid: u32,
        fail_write_after: Option<usize>,
        /// This file gets one wrong bit as it is put in place.
        damaged: Option<String>,
    }

    #[derive(Clone)]
    struct MemFs {
        state: Rc<RefCell<MemFsState>>,
    }

    struct MemDirLock {
        state: Rc<RefCell<MemFsState>>,
        dir: String,
    }

    impl Drop for MemDirLock {
        fn drop(&mut self) {
            self.state.borrow_mut().locked.remove(&self.dir);
        }
    }

    impl MemFs {
        fn new() -> Self {
            let mut st = MemFsState {
                pid: 1000,
                ..MemFsState::default()
            };
            st.dirs.insert("/".to_string());
            Self {
                state: Rc::new(RefCell::new(st)),
            }
        }

        fn set_pid(&self, pid: u32) {
            self.state.borrow_mut().pid = pid;
        }

        fn fail_write_after(&self, count: usize) {
            self.state.borrow_mut().fail_write_after = Some(count);
        }

        fn put_file(&self, path: &str, data: Vec<u8>) {
            let norm = trim_trailing_slashes(path).to_string();
            let mut st = self.state.borrow_mut();
            let mut cur = parent_dir(&norm).map(str::to_string);
            while let Some(d) = cur {
                if st.dirs.contains(&d) {
                    break;
                }
                st.dirs.insert(d.clone());
                cur = parent_dir(&d).map(str::to_string);
            }
            st.files.insert(norm, data);
        }

        fn delete_file(&self, path: &str) {
            let norm = trim_trailing_slashes(path).to_string();
            self.state.borrow_mut().files.remove(&norm);
        }

        fn get_file(&self, path: &str) -> Option<Vec<u8>> {
            let norm = trim_trailing_slashes(path).to_string();
            self.state.borrow().files.get(&norm).cloned()
        }
    }

    impl StoreFs for MemFs {
        type DirLock = MemDirLock;

        fn lock_dir_exclusive(&mut self, dir: &str) -> Result<Self::DirLock, FsError> {
            let norm = trim_trailing_slashes(dir).to_string();
            let mut st = self.state.borrow_mut();
            if st.locked.contains(&norm) {
                return Err(FsError::AlreadyLocked(norm));
            }
            st.dirs.insert(norm.clone());
            st.locked.insert(norm.clone());
            Ok(MemDirLock {
                state: Rc::clone(&self.state),
                dir: norm,
            })
        }

        fn current_pid(&self) -> u32 {
            self.state.borrow().pid
        }

        fn exists(&self, path: &str) -> Result<bool, FsError> {
            let norm = trim_trailing_slashes(path);
            let st = self.state.borrow();
            Ok(st.files.contains_key(norm) || st.dirs.contains(norm))
        }

        fn read_file(&self, path: &str, max_len: usize) -> Result<Vec<u8>, FsError> {
            let norm = trim_trailing_slashes(path);
            let st = self.state.borrow();
            match st.files.get(norm) {
                None => Err(FsError::NotFound(norm.to_string())),
                Some(data) if data.len() > max_len => Err(FsError::TooLarge(norm.to_string())),
                Some(data) => Ok(data.clone()),
            }
        }

        fn write_file_and_sync(&mut self, path: &str, data: &[u8]) -> Result<(), FsError> {
            let mut st = self.state.borrow_mut();
            if let Some(rem) = st.fail_write_after.as_mut() {
                if *rem == 0 {
                    return Err(FsError::Io(format!("injected EIO on '{path}'")));
                }
                *rem -= 1;
            }
            let norm = trim_trailing_slashes(path).to_string();
            if let Some(p) = parent_dir(&norm) {
                if !st.dirs.contains(p) {
                    return Err(FsError::NotFound(p.to_string()));
                }
            }
            st.files.insert(norm, data.to_vec());
            Ok(())
        }

        fn mkdir_all_and_sync_new(
            &mut self,
            root: &str,
            rel_dir: &str,
        ) -> Result<Vec<String>, FsError> {
            if rel_dir.is_empty() {
                return Ok(Vec::new());
            }
            let mut st = self.state.borrow_mut();
            let mut cur = trim_trailing_slashes(root).to_string();
            let mut created = Vec::new();
            for comp in rel_dir.split('/') {
                let parent = cur.clone();
                let next = join_path(&cur, comp);
                if !st.dirs.contains(&next) {
                    st.dirs.insert(next.clone());
                    if !created.iter().any(|d| d == &parent) {
                        created.push(parent);
                    }
                    created.push(next.clone());
                }
                cur = next;
            }
            Ok(created)
        }

        fn rename(&mut self, from: &str, to: &str) -> Result<(), FsError> {
            let from_norm = trim_trailing_slashes(from).to_string();
            let to_norm = trim_trailing_slashes(to).to_string();
            let mut st = self.state.borrow_mut();
            let mut data = st
                .files
                .remove(&from_norm)
                .ok_or(FsError::NotFound(from_norm))?;
            if st.damaged.as_ref() == Some(&to_norm) {
                data[0] ^= 1;
            }
            if let Some(p) = parent_dir(&to_norm) {
                if !st.dirs.contains(p) {
                    return Err(FsError::NotFound(p.to_string()));
                }
            }
            st.files.insert(to_norm, data);
            Ok(())
        }

        fn remove_file(&mut self, path: &str) -> Result<(), FsError> {
            let norm = trim_trailing_slashes(path);
            self.state
                .borrow_mut()
                .files
                .remove(norm)
                .map(|_| ())
                .ok_or_else(|| FsError::NotFound(norm.to_string()))
        }

        fn sync_dir(&mut self, dir: &str) -> Result<(), FsError> {
            let norm = trim_trailing_slashes(dir);
            if self.state.borrow().dirs.contains(norm) {
                Ok(())
            } else {
                Err(FsError::NotFound(norm.to_string()))
            }
        }

        fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError> {
            let norm = trim_trailing_slashes(dir);
            let st = self.state.borrow();
            if !st.dirs.contains(norm) {
                return Err(FsError::NotFound(norm.to_string()));
            }
            let prefix = if norm == "/" {
                "/".to_string()
            } else {
                format!("{norm}/")
            };
            let mut names = BTreeSet::new();
            for key in st.files.keys().chain(st.dirs.iter()) {
                if let Some(rest) = key.strip_prefix(&prefix) {
                    if !rest.is_empty() {
                        if let Some((first, _)) = rest.split_once('/') {
                            names.insert(first.to_string());
                        } else {
                            names.insert(rest.to_string());
                        }
                    }
                }
            }
            Ok(names.into_iter().collect())
        }
    }

    #[test]
    fn append_reopen_proofs_and_audit_across_tile_boundaries() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let signer = MockSigner::new();
        let vkeys = signer.required_vkeys().to_vec();

        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer,
            "/log",
            origin.clone(),
            1,
        )
        .expect("open empty store");
        assert_eq!(store.tree_size(), 0);
        assert_eq!(store.root_hash(), ToyHasher.sha256(&[]));

        let mut checkpoints: Vec<(u64, Hash32)> = Vec::new();
        let batch_sizes = [1usize, 4, 250, 1, 1, 255, 88]; // 1, 5, 255, 256, 257, 512, 600
        let mut next_id = 0u64;
        for (idx, &bs) in batch_sizes.iter().enumerate() {
            let batch: Vec<Vec<u8>> = (0..bs)
                .map(|_| {
                    let e = format!("entry-{next_id}").into_bytes();
                    next_id += 1;
                    e
                })
                .collect();
            let receipt = store
                .append_batch(&batch, (idx as u64) + 10)
                .expect("append batch");
            assert_eq!(receipt.end_size, next_id);
            checkpoints.push((receipt.end_size, receipt.root_hash));
        }
        assert_eq!(store.tree_size(), 600);
        let final_root = store.root_hash();
        drop(store);

        // Reopen cleanly and confirm O(log n) right-edge frontier matches checkpoint.
        let signer2 = MockSigner::new();
        let store2 = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer2.clone(),
            "/log",
            origin.clone(),
            99,
        )
        .expect("reopen store");
        assert_eq!(store2.tree_size(), 600);
        assert_eq!(store2.root_hash(), final_root);
        assert_eq!(signer2.call_count(), 0, "clean reopen must not re-sign");

        // Inclusion proofs across boundary indices.
        for index in [0u64, 1, 4, 254, 255, 256, 257, 511, 512, 599] {
            let proof = build_inclusion_proof_from_tiles(
                &fs,
                &ToyHasher,
                store2.public_dir(),
                600,
                final_root,
                index,
            )
            .expect("inclusion proof");
            let entry = format!("entry-{index}").into_bytes();
            let lh = VerifiedTlogCore::leaf_hash(&ToyHasher, &entry).expect("leaf hash");
            VerifiedTlogCore::verify_inclusion(&ToyHasher, index, 600, lh, &proof, final_root)
                .expect("verify inclusion");
        }

        // Consistency proofs from every historical checkpoint (including superseded partial tiles!).
        for &(old_size, old_root) in &checkpoints {
            let proof = build_consistency_proof_from_tiles(
                &fs,
                &ToyHasher,
                store2.public_dir(),
                old_size,
                600,
                old_root,
                final_root,
            )
            .expect("consistency proof");
            VerifiedTlogCore::verify_consistency(
                &ToyHasher, old_size, 600, old_root, final_root, &proof,
            )
            .expect("verify consistency");
            let root = root_from_tiles(&fs, &ToyHasher, store2.public_dir(), 600, old_size);
            assert_eq!(root.expect("root of an earlier size"), old_root);
        }

        // Every entry can be found again by its leaf hash.
        let find = |entry: String| {
            let leaf = VerifiedTlogCore::leaf_hash(&ToyHasher, entry.as_bytes()).expect("leaf");
            let dir = store2.public_dir();
            find_leaf_in_tiles(&fs, &ToyHasher, dir, 600, final_root, leaf).expect("search")
        };
        for index in [0, 255, 256, 511, 512, 599] {
            assert_eq!(find(format!("entry-{index}")), Some(index));
        }
        assert_eq!(find("entry-600".to_string()), None);

        // Offline full audit.
        let summary = audit_log_dir(
            &fs,
            &ToyHasher,
            &MockVerifier,
            store2.public_dir(),
            &origin,
            &vkeys,
        )
        .expect("audit passes");
        assert_eq!(summary.tree_size, 600);
        assert_eq!(summary.root_hash, final_root);
        assert_eq!(summary.entry_bundles_checked, 3); // 000, 001, 002.p/88
        assert_eq!(summary.hash_tiles_checked, 4); // L0: 000, 001, 002.p/88; L1: 000.p/2
    }

    #[test]
    fn an_entry_logged_twice_is_found_at_its_first_position() {
        let (fs, root) = closed_log(&MockSigner::new(), &[&["a", "b"], &["b"]]);
        let leaf = VerifiedTlogCore::leaf_hash(&ToyHasher, b"b").expect("leaf");
        let found = find_leaf_in_tiles(&fs, &ToyHasher, "/log/public", 3, root, leaf);
        assert_eq!(found.expect("search"), Some(1));
    }

    #[test]
    fn a_damaged_tile_cannot_hide_an_entry() {
        let entries: Vec<String> = (0..300).map(|i| format!("entry-{i}")).collect();
        let entries: Vec<&str> = entries.iter().map(String::as_str).collect();
        let (fs, root) = closed_log(&MockSigner::new(), &[&entries]);
        let leaf = VerifiedTlogCore::leaf_hash(&ToyHasher, b"entry-5").expect("leaf");
        let find = || find_leaf_in_tiles(&fs, &ToyHasher, "/log/public", 300, root, leaf);
        assert_eq!(find().expect("search"), Some(5));

        // Appending does not read this tile again, because it is full.
        let tile = "/log/public/tile/0/000";
        fs.state.borrow_mut().files.get_mut(tile).expect("tile")[5 * 32] ^= 1;
        assert!(matches!(find(), Err(StoreError::Corruption(_))));
    }

    #[test]
    fn roll_forward_recovery_binds_durable_entries_ahead_of_checkpoint() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let signer = MockSigner::new();
        let vkeys = signer.required_vkeys().to_vec();

        // Commit 5 entries normally.
        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer,
            "/log",
            origin.clone(),
            1,
        )
        .expect("open");
        let initial: Vec<Vec<u8>> = (0..5).map(|i| format!("e-{i}").into_bytes()).collect();
        store.append_batch(&initial, 10).expect("commit 5");
        drop(store);

        // Simulate a crash right after Step 1 wrote full bundle 000 (entries 0..256) and
        // partial bundle 001.p/10 (entries 256..266), leaving staging junk and old checkpoint=5.
        let b0_entries: Vec<Vec<u8>> = (0..256).map(|i| format!("e-{i}").into_bytes()).collect();
        let b1_entries: Vec<Vec<u8>> = (256..266).map(|i| format!("e-{i}").into_bytes()).collect();
        let b0_raw = VerifiedTlogCore::encode_entry_bundle(&b0_entries).expect("encode b0");
        let b1_raw = VerifiedTlogCore::encode_entry_bundle(&b1_entries).expect("encode b1");
        let b0_rel = String::from_utf8(
            VerifiedTlogCore::encode_tile_path(TilePath::EntryBundle {
                index: 0,
                partial_width: None,
            })
            .expect("path"),
        )
        .expect("utf8");
        let b1_rel = String::from_utf8(
            VerifiedTlogCore::encode_tile_path(TilePath::EntryBundle {
                index: 1,
                partial_width: Some(10),
            })
            .expect("path"),
        )
        .expect("utf8");
        fs.put_file(&join_path("/log/public", &b0_rel), b0_raw);
        fs.put_file(&join_path("/log/public", &b1_rel), b1_raw);
        fs.put_file("/log/staging/obj-9.tmp", b"uncommitted".to_vec());

        // Reopen: must roll forward to 266, regenerate missing hash tiles, sign checkpoint, clean staging.
        let signer2 = MockSigner::new();
        let store2 = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer2.clone(),
            "/log",
            origin.clone(),
            20,
        )
        .expect("roll-forward open");
        assert_eq!(store2.tree_size(), 266);
        assert_eq!(signer2.call_count(), 1);
        assert!(fs
            .list_dir("/log/staging")
            .expect("list staging")
            .is_empty());

        let summary = audit_log_dir(
            &fs,
            &ToyHasher,
            &MockVerifier,
            "/log/public",
            &origin,
            &vkeys,
        )
        .expect("audit after roll-forward");
        assert_eq!(summary.tree_size, 266);
        assert_eq!(summary.root_hash, store2.root_hash());
    }

    #[test]
    fn corrupt_checkpoint_fail_stops_and_never_resigns() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            MockSigner::new(),
            "/log",
            origin.clone(),
            1,
        )
        .expect("open");
        store.append_batch(&[b"hello"], 10).expect("append");
        drop(store);

        // Corrupt public/checkpoint bytes.
        let mut cp = fs.get_file("/log/public/checkpoint").expect("cp exists");
        cp[0] ^= 0xff;
        fs.put_file("/log/public/checkpoint", cp);

        let signer2 = MockSigner::new();
        let res = LogStore::open(
            fs,
            ToyHasher,
            MockVerifier,
            signer2.clone(),
            "/log",
            origin,
            20,
        );
        assert!(res.is_err(), "corrupt checkpoint must fail-stop");
        assert_eq!(
            signer2.call_count(),
            0,
            "must NEVER re-sign over corrupt checkpoint"
        );
    }

    #[test]
    fn io_error_poisons_store_and_preserves_in_memory_state() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            MockSigner::new(),
            "/log",
            origin,
            1,
        )
        .expect("open");
        let r1 = store.append_batch(&[b"first"], 10).expect("first batch");
        assert_eq!(store.tree_size(), 1);

        // Inject EIO on the next write inside append_batch.
        fs.fail_write_after(0);
        let err = store.append_batch(&[b"second"], 11).unwrap_err();
        assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
        assert!(store.is_poisoned());
        assert_eq!(store.tree_size(), 1);
        assert_eq!(store.root_hash(), r1.root_hash);

        // Subsequent appends must immediately reject with StoreError::Poisoned.
        assert_eq!(
            store.append_batch(&[b"third"], 12),
            Err(StoreError::Poisoned)
        );
    }

    /// Follows the instructions in the docs of `append_batch` after a failure at every write.
    #[test]
    fn appending_what_is_missing_after_a_failure_gives_the_same_log() {
        let earlier: Vec<String> = (0..255).map(|i| format!("entry {i}")).collect();
        let batch = ["last of its bundle", "first of the next"];
        let signer = MockSigner::new();
        let mut uninterrupted = open_log(&MemFs::new(), &signer).expect("open");
        uninterrupted.append_batch(&earlier, 1).expect("append");
        uninterrupted.append_batch(&batch, 1).expect("append");

        let mut kept_counts = BTreeSet::new();
        for writes_before_failure in 0.. {
            let fs = MemFs::new();
            let mut store = open_log(&fs, &signer).expect("open");
            store.append_batch(&earlier, 1).expect("append");
            fs.fail_write_after(writes_before_failure);
            if store.append_batch(&batch, 1).is_ok() {
                break;
            }
            assert!(store.is_poisoned());
            drop(store);

            fs.state.borrow_mut().fail_write_after = None;
            let mut store = open_log(&fs, &signer).expect("reopen");
            let kept = store.tree_size() as usize - earlier.len();
            kept_counts.insert(kept);
            if kept < batch.len() {
                store.append_batch(&batch[kept..], 1).expect("append");
            }
            assert_eq!(store.root_hash(), uninterrupted.root_hash());
        }
        assert_eq!(kept_counts, BTreeSet::from([0, 1, 2]));
    }

    #[test]
    fn fork_guard_and_input_validation() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            MockSigner::new(),
            "/log",
            origin,
            1,
        )
        .expect("open");
        let files_before = fs.state.borrow().files.clone();

        let empty: &[&[u8]] = &[];
        assert_eq!(store.append_batch(empty, 1), Err(StoreError::EmptyBatch));
        assert_eq!(
            store.append_batch(&[b"x"], 0),
            Err(StoreError::InvalidTimestamp)
        );
        let huge = vec![0u8; MAX_ENTRY_BYTES + 1];
        assert!(matches!(
            store.append_batch(&[b"fine".to_vec(), huge], 1),
            Err(StoreError::Append(_))
        ));
        assert!(
            !store.is_poisoned(),
            "input validation must not poison store"
        );
        assert_eq!(fs.state.borrow().files, files_before, "must not write");
        let receipt = store.append_batch(&[b"first"], 1).expect("still works");
        assert_eq!(receipt.start_index, 0);

        // Simulate fork(): PID changes.
        fs.set_pid(2000);
        assert_eq!(
            store.append_batch(&[b"after-fork"], 2),
            Err(StoreError::ForkDetected {
                expected_pid: 1000,
                actual_pid: 2000,
            })
        );
        assert!(store.is_poisoned());
    }

    // -----------------------------------------------------------------------
    // What `open` trusts: files that changed while the log was closed
    // -----------------------------------------------------------------------

    const CHECKPOINT: &str = "/log/public/checkpoint";

    fn open_log(
        fs: &MemFs,
        signer: &MockSigner,
    ) -> Result<LogStore<MemFs, ToyHasher, MockVerifier, MockSigner>, StoreError> {
        LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer.clone(),
            "/log",
            b"test.example/log".to_vec(),
            1,
        )
    }

    /// A closed log holding `batches`, one append each, and its root.
    fn closed_log(signer: &MockSigner, batches: &[&[&str]]) -> (MemFs, Hash32) {
        let fs = MemFs::new();
        let mut store = open_log(&fs, signer).expect("open");
        for batch in batches {
            store.append_batch(batch, 1).expect("append");
        }
        let root = store.root_hash();
        (fs, root)
    }

    fn bundle(entries: &[&str]) -> Vec<u8> {
        let entries: Vec<Vec<u8>> = entries.iter().map(|e| e.as_bytes().to_vec()).collect();
        VerifiedTlogCore::encode_entry_bundle(&entries).expect("encode bundle")
    }

    /// Reopening must fail with a message containing `why`, sign nothing and change nothing.
    fn assert_refused(fs: &MemFs, why: &str) {
        let files_before = fs.state.borrow().files.clone();
        let signer = MockSigner::new();
        match open_log(fs, &signer).err() {
            Some(StoreError::Corruption(msg)) => assert!(msg.contains(why), "{msg}"),
            other => panic!("expected Corruption({why:?}), got {other:?}"),
        }
        assert_eq!(signer.call_count(), 0, "must not sign");
        assert_eq!(fs.state.borrow().files, files_before, "must not write");
    }

    #[test]
    fn no_proof_is_built_from_a_damaged_tile() {
        let entries: Vec<String> = (0..300).map(|i| format!("entry-{i}")).collect();
        let entries: Vec<&str> = entries.iter().map(String::as_str).collect();
        let (fs, root) = closed_log(&MockSigner::new(), &[&entries]);
        let dir = "/log/public";
        let old_root = root_from_tiles(&fs, &ToyHasher, dir, 300, 256).expect("root");
        let inclusion =
            || build_inclusion_proof_from_tiles(&fs, &ToyHasher, dir, 300, root, 5).map(drop);
        let consistency = || {
            build_consistency_proof_from_tiles(&fs, &ToyHasher, dir, 256, 300, old_root, root)
                .map(drop)
        };
        assert_eq!((inclusion(), consistency()), (Ok(()), Ok(())));

        // Both proofs need the root of the last 44 entries.
        let tile = "/log/public/tile/0/001.p/44";
        fs.state.borrow_mut().files.get_mut(tile).expect("tile")[0] ^= 1;
        assert!(matches!(inclusion(), Err(StoreError::Proof(_))));
        assert!(matches!(consistency(), Err(StoreError::Proof(_))));
    }

    #[test]
    fn opening_removes_only_files_that_the_store_made() {
        let fs = MemFs::new();
        let ours = ["checkpoint.tmp", "obj-1.tmp", "obj-42.tmp"];
        let others = [
            "draft.html",
            "my-checkpoint.tmp",
            "obj-.tmp",
            "obj-1.tmp.bak",
        ];
        let path = |name: &&str| format!("/log/staging/{name}");
        for name in ours.iter().chain(&others) {
            fs.put_file(&path(name), b"text".to_vec());
        }
        open_log(&fs, &MockSigner::new()).expect("open");
        assert!(ours.iter().all(|name| fs.get_file(&path(name)).is_none()));
        assert!(others.iter().all(|name| fs.get_file(&path(name)).is_some()));
    }

    #[test]
    fn a_new_log_signs_its_empty_tree_once() {
        let signer = MockSigner::new();
        let fs = MemFs::new();
        let store = open_log(&fs, &signer).expect("create");
        assert_eq!(store.tree_size(), 0);
        let published = fs.get_file(CHECKPOINT).expect("checkpoint");
        assert_eq!(store.checkpoint_bytes(), published);
        drop(store);

        let store = open_log(&fs, &signer).expect("reopen");
        assert_eq!(store.checkpoint_bytes(), published);
        assert_eq!(signer.call_count(), 1);
    }

    #[test]
    fn a_lost_checkpoint_is_refused_until_it_is_put_back() {
        let signer = MockSigner::new();
        let entries: Vec<String> = (0..600).map(|i| format!("entry {i}")).collect();
        let entries: Vec<&str> = entries.iter().map(String::as_str).collect();
        let (fs, root) = closed_log(&signer, &[&entries]);
        let checkpoint = fs.get_file(CHECKPOINT).expect("checkpoint");
        fs.delete_file(CHECKPOINT);

        // The rest alone could pass for a log that never finished its first append. It could look
        // empty as well, or shorter than it was, if it lost more files.
        assert_refused(&fs, "the checkpoint is missing");
        for index in ["000", "001"] {
            let paths = ["entries", "0"].map(|dir| format!("/log/public/tile/{dir}/{index}"));
            let kept = paths.each_ref().map(|path| fs.get_file(path));
            for path in &paths {
                fs.delete_file(path);
            }
            assert_refused(&fs, "the checkpoint is missing");
            for (path, data) in paths.iter().zip(kept) {
                fs.put_file(path, data.expect("published file"));
            }
        }

        fs.put_file(CHECKPOINT, checkpoint);
        let store = open_log(&fs, &signer).expect("open");
        assert_eq!((store.tree_size(), store.root_hash()), (600, root));
    }

    /// A closed log of `batches`, except that its checkpoint is the one from after the first batch,
    /// as if that one file had been restored from a backup.
    fn log_with_an_older_checkpoint(batches: &[&[&str]]) -> MemFs {
        let (older, _) = closed_log(&MockSigner::new(), &batches[..1]);
        let (fs, _) = closed_log(&MockSigner::new(), batches);
        fs.put_file(CHECKPOINT, older.get_file(CHECKPOINT).expect("checkpoint"));
        fs
    }

    #[test]
    fn an_older_checkpoint_is_brought_up_to_date() {
        let batches: [&[&str]; 2] = [&["plan"], &["result: FAIL", "notes"]];
        let (_, root) = closed_log(&MockSigner::new(), &batches);
        let fs = log_with_an_older_checkpoint(&batches);
        let store = open_log(&fs, &MockSigner::new()).expect("open");
        assert_eq!((store.tree_size(), store.root_hash()), (3, root));
    }

    #[test]
    fn edited_entry_is_not_signed_over_an_older_checkpoint() {
        let fs = log_with_an_older_checkpoint(&[&["plan"], &["result: FAIL", "notes"]]);
        fs.put_file(
            "/log/public/tile/entries/000.p/3",
            bundle(&["plan", "result: PASS", "notes"]),
        );
        assert_refused(&fs, "does not match the level-0 tile");
    }

    #[test]
    fn edited_entry_is_not_signed_when_only_an_older_tile_covers_it() {
        // A third entry was written, but the crash came before its tile. Then entry 0 was edited, in
        // the newer bundle only.
        let (fs, _) = closed_log(&MockSigner::new(), &[&["result: FAIL", "notes"]]);
        fs.put_file(
            "/log/public/tile/entries/000.p/3",
            bundle(&["result: PASS", "notes", "more"]),
        );
        assert_refused(&fs, "does not match the level-0 tile");
    }

    #[test]
    fn missing_entries_are_not_signed_away_over_an_older_checkpoint() {
        let fs = log_with_an_older_checkpoint(&[&["plan"], &["result: FAIL"]]);
        fs.delete_file("/log/public/tile/entries/000.p/2");
        assert_refused(&fs, "entries are missing");
    }

    #[test]
    fn open_notices_an_entry_and_its_tile_edited_together() {
        // The edited entry and tile agree with each other, so only the signed root can tell.
        let (fs, _) = closed_log(&MockSigner::new(), &[&["result: FAIL", "notes"]]);
        let (other, _) = closed_log(&MockSigner::new(), &[&["result: PASS", "notes"]]);
        for path in ["tile/entries/000.p/2", "tile/0/000.p/2"] {
            let path = format!("/log/public/{path}");
            fs.put_file(&path, other.get_file(&path).expect("published file"));
        }
        assert_refused(&fs, "do not hash to the root");
    }

    #[test]
    fn open_notices_an_edited_committed_entry() {
        let (fs, _) = closed_log(&MockSigner::new(), &[&["plan", "result: FAIL"]]);
        fs.put_file(
            "/log/public/tile/entries/000.p/2",
            bundle(&["plan", "result: PASS"]),
        );
        assert_refused(&fs, "does not match the level-0 tile");

        // Same at an exact multiple of 256, where the last bundle is a full one.
        let full: Vec<String> = (0..256).map(|i| format!("entry-{i}")).collect();
        let mut full: Vec<&str> = full.iter().map(String::as_str).collect();
        let (fs, _) = closed_log(&MockSigner::new(), &[&full]);
        full[7] = "edited";
        fs.put_file("/log/public/tile/entries/000", bundle(&full));
        assert_refused(&fs, "does not match the level-0 tile");
    }

    #[test]
    fn published_files_are_never_changed() {
        // The second append wrote everything except its checkpoint, so recovery writes it all again.
        // A damaged tile must not be replaced on the way.
        let entries: Vec<String> = (0..257).map(|i| format!("entry-{i}")).collect();
        let entries: Vec<&str> = entries.iter().map(String::as_str).collect();
        let (before, after) = entries.split_at(255);
        let (fs, _) = closed_log(&MockSigner::new(), &[before]);
        let (finished, _) = closed_log(&MockSigner::new(), &[before, after]);
        for (path, data) in &finished.state.borrow().files {
            if path != CHECKPOINT {
                fs.put_file(path, data.clone());
            }
        }
        fs.put_file("/log/public/tile/1/000.p/1", vec![0; 32]);
        assert_refused(&fs, "refusing to change published file 'tile/1/000.p/1'");
    }

    #[test]
    fn finder_metadata_is_ignored_but_other_strays_are_not() {
        let signer = MockSigner::new();
        let (fs, _) = closed_log(&signer, &[&["a"]]);
        let ds_store = "/log/public/tile/entries/000.p/.DS_Store";
        fs.put_file(ds_store, b"Finder".to_vec());

        // Fill the bundle, which also cleans up its partial files. The store deletes only its own.
        let mut store = open_log(&fs, &signer).expect("open next to .DS_Store");
        store.append_batch(&vec!["b"; 255], 1).expect("append");
        assert!(fs.get_file("/log/public/tile/entries/000.p/1").is_none());
        assert!(fs.get_file(ds_store).is_some());
        drop(store);

        fs.put_file("/log/public/tile/entries/001.p/notes.txt", Vec::new());
        assert_refused(&fs, "unexpected file 'notes.txt'");
    }

    #[test]
    fn open_refuses_an_invalid_origin_before_touching_disk() {
        let too_long = "x".repeat(256);
        for origin in ["", "has space", "plus+sign", "new\nline", &too_long] {
            let fs = MemFs::new();
            let res = LogStore::open(
                fs.clone(),
                ToyHasher,
                MockVerifier,
                MockSigner::new(),
                "/log",
                origin.as_bytes().to_vec(),
                1,
            );
            assert_eq!(res.err(), Some(StoreError::InvalidOrigin), "{origin:?}");
            assert_eq!(fs.exists("/log"), Ok(false), "{origin:?} created files");
        }
    }

    #[test]
    fn audit_detects_tampered_tile_or_entry_bundle() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let signer = MockSigner::new();
        let vkeys = signer.required_vkeys().to_vec();

        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer,
            "/log",
            origin.clone(),
            1,
        )
        .expect("open");
        store
            .append_batch(
                &[b"alpha".as_slice(), b"beta".as_slice(), b"gamma".as_slice()],
                10,
            )
            .expect("append");
        drop(store);

        // Tamper a byte in level-0 partial hash tile.
        let tile_path = "/log/public/tile/0/000.p/3";
        let orig_tile = fs.get_file(tile_path).expect("tile");
        let mut bad_tile = orig_tile.clone();
        bad_tile[0] ^= 0x01;
        fs.put_file(tile_path, bad_tile);
        assert!(audit_log_dir(
            &fs,
            &ToyHasher,
            &MockVerifier,
            "/log/public",
            &origin,
            &vkeys
        )
        .is_err());

        // Restore tile, delete entry bundle -> audit must fail.
        fs.put_file(tile_path, orig_tile);
        fs.delete_file("/log/public/tile/entries/000.p/3");
        assert!(audit_log_dir(
            &fs,
            &ToyHasher,
            &MockVerifier,
            "/log/public",
            &origin,
            &vkeys
        )
        .is_err());
    }

    #[test]
    fn audit_does_not_size_buffers_from_the_signed_tree_size() {
        // One signed note claiming 2^62 entries, and nothing else. Reserving room for its 2^54
        // tiles aborts the process; reading them one at a time stops at the first missing file.
        let fs = MemFs::new();
        let mut signer = MockSigner::new();
        let origin = b"test.example/log";
        let note = signer
            .sign_checkpoint(origin, 1 << 62, Hash32([7; 32]), 1)
            .expect("sign");
        fs.put_file("/log/public/checkpoint", note);

        let err = audit_log_dir(
            &fs,
            &ToyHasher,
            &MockVerifier,
            "/log/public",
            origin,
            signer.required_vkeys(),
        )
        .err()
        .expect("no tiles to audit");
        assert!(matches!(err, StoreError::Fs(FsError::NotFound(_))), "{err}");
    }

    #[test]
    fn real_fs_refuses_a_file_over_the_callers_limit() {
        let dir = tempfile::tempdir().expect("temp dir");
        let fs = RealFs::open_existing(dir.path()).expect("open RealFs capability");
        let path = dir.path().join("note");
        let path_str = path.to_str().expect("utf8");

        std::fs::write(&path, vec![b'x'; MAX_NOTE_BYTES]).expect("write");
        assert_eq!(
            fs.read_file(path_str, MAX_NOTE_BYTES)
                .expect("at the limit")
                .len(),
            MAX_NOTE_BYTES
        );
        std::fs::write(&path, vec![b'x'; MAX_NOTE_BYTES + 1]).expect("write");
        assert!(matches!(
            fs.read_file(path_str, MAX_NOTE_BYTES),
            Err(FsError::TooLarge(_))
        ));
    }

    #[test]
    fn real_fs_creates_the_log_folder_but_not_its_parents() {
        let dir = tempfile::tempdir().expect("temp dir");
        let mistyped = RealFs::open_or_create(dir.path().join("typo/log"));
        assert!(matches!(mistyped, Err(FsError::NotFound(_))));
        for _ in 0..2 {
            assert!(RealFs::open_or_create(dir.path().join("log")).is_ok());
        }
    }

    #[test]
    fn real_fs_exclusive_lock_and_roundtrip() {
        let tmp = tempfile::tempdir().expect("temp dir");
        let dir = tmp.path().join("log");
        let dir_str = dir.to_string_lossy().into_owned();
        let origin = b"test.example/realfs".to_vec();
        let signer = MockSigner::new();
        let vkeys = signer.required_vkeys().to_vec();

        let mut store = LogStore::open(
            RealFs::open_or_create(&dir).expect("open RealFs capability"),
            ToyHasher,
            MockVerifier,
            signer,
            dir_str.clone(),
            origin.clone(),
            1,
        )
        .expect("open RealFs store");

        // Second concurrent open on the same root must fail with AlreadyLocked.
        let lock_err = LogStore::open(
            RealFs::open_or_create(&dir).expect("open second RealFs capability"),
            ToyHasher,
            MockVerifier,
            MockSigner::new(),
            dir_str.clone(),
            origin.clone(),
            1,
        )
        .err()
        .expect("second open must fail");
        assert!(matches!(
            lock_err,
            StoreError::Fs(FsError::AlreadyLocked(_))
        ));

        let receipt = store
            .append_batch(
                &[b"one".as_slice(), b"two".as_slice(), b"three".as_slice()],
                42,
            )
            .expect("append on RealFs");
        assert_eq!(receipt.end_size, 3);
        let public_dir = store.public_dir().to_string();
        drop(store);

        let audit_fs = RealFs::open_existing(&public_dir).expect("open public RealFs capability");
        let summary = audit_log_dir(
            &audit_fs,
            &ToyHasher,
            &MockVerifier,
            &public_dir,
            &origin,
            &vkeys,
        )
        .expect("audit RealFs store");
        assert_eq!(summary.tree_size, 3);
        assert_eq!(summary.root_hash, receipt.root_hash);

        // OS-level cap-std confinement test: plant a symlink inside `dir` pointing outside `dir`,
        // plus attempt a `..` traversal; RealFs MUST reject both!
        let outside = tmp.path().join("outside-secret");
        std::fs::write(&outside, b"top-secret").expect("write outside file");
        let symlink_path = dir.join("public/escape-link");
        #[cfg(unix)]
        std::os::unix::fs::symlink(&outside, &symlink_path).expect("create escape symlink");

        let mut confined = RealFs::open_existing(&dir).expect("open confined root");
        let escape_str = symlink_path.to_string_lossy().into_owned();
        assert!(
            matches!(
                confined.read_file(&escape_str, 64),
                Err(FsError::PermissionDenied(_) | FsError::Io(_))
            ),
            "cap-std RealFs must block symlink escape on read"
        );
        assert!(
            confined.write_file_and_sync(&escape_str, b"pwned").is_err(),
            "cap-std RealFs must block symlink escape on write"
        );
        assert!(
            confined
                .read_file(
                    &format!(
                        "{dir_str}/../{}",
                        outside.file_name().unwrap().to_string_lossy()
                    ),
                    64
                )
                .is_err(),
            "cap-std RealFs must block '..' traversal"
        );
        assert_eq!(
            std::fs::read(&outside).expect("read outside"),
            b"top-secret",
            "outside file must remain untouched"
        );
    }

    #[test]
    fn bitrot_in_existing_partial_entry_bundle_fails_append_without_signing() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let signer = MockSigner::new();

        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            signer.clone(),
            "/log",
            origin,
            1,
        )
        .expect("open");
        store.append_batch(&[b"entry-0"], 10).expect("commit 1");
        let signed_before = signer.call_count();

        // Corrupt 1 payload bit inside the existing partial entry bundle on disk.
        let bundle_path = "/log/public/tile/entries/000.p/1";
        let mut raw = fs.get_file(bundle_path).expect("partial bundle exists");
        let last = raw.len() - 1;
        raw[last] ^= 0x01;
        fs.put_file(bundle_path, raw);

        // Next append must detect the prefix hash mismatch against L0 tile 000.p/1,
        // poison the store, and NEVER sign a new checkpoint over corrupted history.
        let err = store.append_batch(&[b"entry-1"], 11).unwrap_err();
        assert!(
            matches!(err, StoreError::Corruption(_)),
            "expected Corruption, got {err:?}"
        );
        assert!(store.is_poisoned());
        assert_eq!(signer.call_count(), signed_before, "must not sign");
        assert_eq!(store.tree_size(), 1);
    }

    #[test]
    fn append_checks_the_tiles_it_does_not_rewrite_before_signing() {
        // Entry 257 does not touch the level-1 tile, but its checkpoint would vouch for it.
        let fs = MemFs::new();
        let signer = MockSigner::new();
        let mut store = open_log(&fs, &signer).expect("open");
        let entries: Vec<String> = (0..257).map(|i| format!("entry {i}")).collect();
        store.append_batch(&entries, 1).expect("append");
        let signed_before = signer.call_count();

        let level_1 = "/log/public/tile/1/000.p/1";
        let mut tile = fs.get_file(level_1).expect("level-1 tile");
        tile[0] ^= 1;
        fs.put_file(level_1, tile);

        let err = store.append_batch(&["one more"], 1).unwrap_err();
        assert!(matches!(err, StoreError::Corruption(_)), "{err}");
        assert!(store.is_poisoned());
        assert_eq!(signer.call_count(), signed_before, "must not sign");
    }

    #[test]
    fn append_does_not_sign_for_a_tile_that_was_written_wrong() {
        let fs = MemFs::new();
        let signer = MockSigner::new();
        let mut store = open_log(&fs, &signer).expect("open");
        let signed_before = signer.call_count();

        fs.state.borrow_mut().damaged = Some("/log/public/tile/0/000.p/1".to_string());
        let err = store.append_batch(&["entry"], 1).unwrap_err();
        assert!(matches!(err, StoreError::Corruption(_)), "{err}");
        assert_eq!(signer.call_count(), signed_before, "must not sign");
    }

    #[test]
    fn restoring_a_damaged_tile_is_enough_to_go_on() {
        // This append fills a level-0 tile, so the level-1 tile grows from one hash to two.
        let fs = MemFs::new();
        let signer = MockSigner::new();
        let mut store = open_log(&fs, &signer).expect("open");
        let entries: Vec<String> = (0..512).map(|i| format!("entry {i}")).collect();
        store.append_batch(&entries[..300], 1).expect("append");

        let level_1 = "/log/public/tile/1/000.p/1";
        let good = fs.get_file(level_1).expect("level-1 tile");
        fs.put_file(level_1, vec![0; 32]);
        let err = store.append_batch(&entries[300..], 1).unwrap_err();
        assert!(matches!(err, StoreError::Corruption(_)), "{err}");
        drop(store);

        fs.put_file(level_1, good);
        let store = open_log(&fs, &signer).expect("open once repaired");
        assert_eq!(store.tree_size(), 512);
    }

    #[test]
    fn audit_refuses_a_checkpoint_signed_for_other_entries() {
        let audit = |fs: &MemFs| {
            audit_log_dir(
                fs,
                &ToyHasher,
                &MockVerifier,
                "/log/public",
                b"test.example/log",
                MockSigner::new().required_vkeys(),
            )
            .map(|summary| summary.tree_size)
        };
        let (fs, _) = closed_log(&MockSigner::new(), &[&["result: FAIL", "notes"]]);
        let (other, _) = closed_log(&MockSigner::new(), &[&["result: PASS", "notes"]]);
        assert_eq!(audit(&fs), Ok(2));
        fs.put_file(CHECKPOINT, other.get_file(CHECKPOINT).expect("checkpoint"));
        assert!(matches!(audit(&fs), Err(StoreError::Corruption(_))));

        // The same for a log with no entries, whose root is fixed by the RFC.
        let empty_root = ToyHasher.sha256(&[]);
        for (root, ok) in [(empty_root, true), (Hash32([7; 32]), false)] {
            let fs = MemFs::new();
            let note = MockSigner::new()
                .sign_checkpoint(b"test.example/log", 0, root, 1)
                .expect("sign");
            fs.put_file(CHECKPOINT, note);
            assert_eq!(audit(&fs).is_ok(), ok);
        }
    }

    #[test]
    fn inclusion_proof_falls_back_to_full_tile_after_partial_gc() {
        let fs = MemFs::new();
        let origin = b"test.example/log".to_vec();
        let mut store = LogStore::open(
            fs.clone(),
            ToyHasher,
            MockVerifier,
            MockSigner::new(),
            "/log",
            origin,
            1,
        )
        .expect("open");

        let batch1: Vec<Vec<u8>> = (0..250)
            .map(|i| format!("entry-{i}").into_bytes())
            .collect();
        let r250 = store.append_batch(&batch1, 10).expect("commit 250");
        assert!(fs.exists("/log/public/tile/0/000.p/250").expect("exists"));

        let batch2: Vec<Vec<u8>> = (250..300)
            .map(|i| format!("entry-{i}").into_bytes())
            .collect();
        store.append_batch(&batch2, 11).expect("commit 300");

        // Partial tile 000.p/250 is now GC'd and superseded by full tile 000.
        assert!(!fs.exists("/log/public/tile/0/000.p/250").expect("exists"));
        assert!(fs.exists("/log/public/tile/0/000").expect("exists"));

        // Proving inclusion against historical checkpoint size=250 must succeed via full-tile fallback.
        for idx in [0u64, 127, 249] {
            let proof = build_inclusion_proof_from_tiles(
                &fs,
                &ToyHasher,
                store.public_dir(),
                250,
                r250.root_hash,
                idx,
            )
            .expect("inclusion proof via full-tile fallback");
            let entry = format!("entry-{idx}").into_bytes();
            let lh = VerifiedTlogCore::leaf_hash(&ToyHasher, &entry).expect("leaf hash");
            VerifiedTlogCore::verify_inclusion(&ToyHasher, idx, 250, lh, &proof, r250.root_hash)
                .expect("verify historical inclusion");
        }
    }
}
