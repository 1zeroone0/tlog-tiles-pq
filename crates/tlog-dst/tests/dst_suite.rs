//! Comprehensive Deterministic Simulation Testing (`tlog-dst`) integration suite.
//!
//! Covers:
//! 1. Exhaustive crashes: one append is stopped after every syscall it makes, by a process kill and by
//!    a power loss that keeps each possible subset of the unsynced directory entries, at:
//!    - `0 -> 1` (real `HybridCheckpointSigner`: Ed25519 + ML-DSA-44 `0x06`)
//!    - `255 -> 256` (real `HybridCheckpointSigner`: full tile + L1 partial transition)
//!    - `256 -> 257` (real `HybridCheckpointSigner`: new L0 partial tile transition)
//!    - `255 -> 257` (real `HybridCheckpointSigner`: a batch across two bundles, which can half commit)
//!    - `65535 -> 65536` (level-2 partial tile transition with fast deterministic signer)
//! 2. 4 Planted-Bug Foils (verified killed by `SimDisk` + concurrent reader + signer-history oracle).
//! 3. Explicit tests for all 16 `SimDisk` fault classes.
//! 4. 256-seed randomized DST suite exercising all fault classes, crashes at any syscall of an append
//!    and of the recovery after it (`>= 2` deep), live concurrent-reader checks, bitrot, `EIO`
//!    poisoning, clock edge cases, signer-history oracle, and byte-identical replay determinism.
//! 5. Differential tile-proof verification against an independent raw-leaf RFC 9162 prover across `1..=600`.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use tlog_core::contract::{
    HashOracle, MerkleContract, NoteError, PolicyAndWitnessContract, SignatureOracle,
    TileAndBundleContract, WitnessError,
};
use tlog_core::spec::{Hash32, SignatureType, TilePath, VerifierKey, MAX_NOTE_BYTES, TILE_WIDTH};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{RealSignatureOracle, Sha256Oracle};
use tlog_dst::sim_disk::{
    CrashMode, FaultRule, InjectedFault, LyingFsyncMode, SimDisk, SyscallEvent, SyscallOp,
    UnsyncedDataLossMode,
};
use tlog_dst::{
    assert_signer_history_oracle, check_concurrent_reader_public, check_signer_history_oracle,
    read_all_entries_from_public, FastHasher, FastMockSigner, FastMockVerifier, RawMerkleProver,
    RealHybridSigner, RecordingSigner, SeededRng, SignerFault, SignerHistory, SimClock,
};
use tlog_store::{
    audit_log_dir, build_consistency_proof_from_tiles, build_inclusion_proof_from_tiles,
    CheckpointSigner, FsError, LogStore, StoreError, StoreFs,
};

const ORIGIN: &[u8] = b"dst.example.org/pq-tlog";
const ED_KEY_NAME: &[u8] = b"dst.example.org/ed25519";
const PQ_KEY_NAME: &[u8] = b"dst.example.org/mldsa44";
const ROOT_DIR: &str = "/log";
const PUBLIC_DIR: &str = "/log/public";

fn make_entry(idx: u64) -> Vec<u8> {
    format!("tlog-entry-{idx:06}").into_bytes()
}

fn make_entries(start: u64, count: usize) -> Vec<Vec<u8>> {
    (start..start + count as u64).map(make_entry).collect()
}

/// Every way the machine can stop right after `event`: the process dies, or the power fails and any
/// subset of the unsynced directory entries reaches the disk. The file data loss mode rotates.
fn all_crash_modes(event: &SyscallEvent) -> Vec<CrashMode> {
    assert!(event.unsynced_names <= 6, "too many subsets: {event:?}");
    let mut modes = vec![CrashMode::ProcessKill];
    for survivors in 0..1u64 << event.unsynced_names {
        let data = UnsyncedDataLossMode::ALL[(event.index + survivors as usize) % 5];
        modes.push(CrashMode::PowerLossKeepingNames { data, survivors });
    }
    modes
}

fn random_crash_mode(rng: &mut SeededRng) -> CrashMode {
    if rng.gen_ratio(1, 3) {
        return CrashMode::ProcessKill;
    }
    CrashMode::PowerLossKeepingNames {
        data: UnsyncedDataLossMode::ALL[rng.next_usize(5)],
        survivors: rng.next_u64(),
    }
}

type CachedVerifiedCheckpoint = Rc<RefCell<Option<(Vec<u8>, u64, Hash32)>>>;

fn attach_live_concurrent_reader<H, V>(
    disk: &SimDisk,
    hasher: H,
    verifier: V,
    vkeys: Vec<VerifierKey>,
    full_audit: bool,
    checks_counter: Rc<RefCell<usize>>,
) where
    H: HashOracle + Copy + 'static,
    V: SignatureOracle + Copy + 'static,
{
    // Cache last cryptographically verified `public/checkpoint` bytes so repeated syscalls
    // while `public/checkpoint` is byte-identical avoid redundant ML-DSA-44 verifies in debug
    // while STILL checking staging-leak and live tile accessibility on every single syscall.
    let last_verified_cp: CachedVerifiedCheckpoint = Rc::new(RefCell::new(None));
    disk.set_observer(move |reader, op, path| {
        *checks_counter.borrow_mut() += 1;
        let cp_path = format!("{PUBLIC_DIR}/checkpoint");
        let cp_unchanged = if !full_audit {
            if let Ok(raw) = reader.read_file(&cp_path, MAX_NOTE_BYTES) {
                let guard = last_verified_cp.borrow();
                guard
                    .as_ref()
                    .and_then(|(prev, sz, root)| (*prev == raw).then_some((*sz, *root)))
            } else {
                None
            }
        } else {
            None
        };

        if let Some((sz, root)) = cp_unchanged {
            // Still enforce no staging/.tmp leakage AND live tile inclusion on every syscall!
            for p in reader.list_all_files_under(PUBLIC_DIR).keys() {
                if p.ends_with(".tmp") || p.contains("/staging/") {
                    panic!("staging/temp file leaked into public/ after {op:?} on '{path}': '{p}'");
                }
            }
            if sz > 0 {
                build_inclusion_proof_from_tiles(reader, &hasher, PUBLIC_DIR, sz, root, 0)
                    .unwrap_or_else(|e| {
                        panic!("concurrent reader inclusion(0, {sz}) after {op:?} on '{path}': {e}")
                    });
                build_inclusion_proof_from_tiles(reader, &hasher, PUBLIC_DIR, sz, root, sz - 1)
                    .unwrap_or_else(|e| {
                        panic!(
                            "concurrent reader inclusion({}, {sz}) after {op:?} on '{path}': {e}",
                            sz - 1
                        )
                    });
            }
            return;
        }

        if let Err(err) = check_concurrent_reader_public(
            reader, &hasher, &verifier, PUBLIC_DIR, ORIGIN, &vkeys, full_audit,
        ) {
            panic!("concurrent reader invariant violated right after {op:?} on '{path}': {err}");
        }
        if !full_audit {
            if let Ok(raw) = reader.read_file(&cp_path, MAX_NOTE_BYTES) {
                if let Ok(vc) = VerifiedTlogCore::verify_checkpoint_note(
                    &hasher, &verifier, &raw, ORIGIN, &vkeys,
                ) {
                    *last_verified_cp.borrow_mut() = Some((raw, vc.tree_size(), vc.root_hash()));
                }
            }
        }
    });
}

/// Whatever `open` reports must survive a power failure from then on, even if the checkpoint was put
/// in place by a process that was killed before it could sync it.
fn assert_reported_checkpoint_is_durable<H, V, S>(
    disk: &SimDisk,
    store: &LogStore<SimDisk, H, V, S>,
) where
    H: HashOracle,
    V: SignatureOracle,
    S: CheckpointSigner,
{
    let durable = disk.durable_files();
    let on_disk = durable.get("/log/public/checkpoint").map(Vec::as_slice);
    assert_eq!(on_disk, Some(store.checkpoint_bytes()));
}

/// Crashes one append after every single syscall it makes, in every way [`all_crash_modes`] lists,
/// then recovers with `LogStore::open` and verifies all invariants.
///
/// A batch is not a transaction. Its bundles become durable one at a time, so recovery may keep any
/// prefix that ends at a bundle boundary. Each such size, and no other, must turn up.
///
/// Returns the number of crash points tried.
fn run_exhaustive_boundary_real_hybrid(pre_size: u64, batch_len: usize, seed: u64) -> usize {
    let base_disk = SimDisk::new(seed);
    let base_history = SignerHistory::new();
    let base_signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, seed);
    let vkeys = base_signer.required_vkeys().to_vec();

    let pre_entries = make_entries(0, pre_size as usize);
    let acked: Vec<(u64, Vec<u8>)> = pre_entries
        .iter()
        .enumerate()
        .map(|(i, e)| (i as u64, e.clone()))
        .collect();

    {
        let rec = RecordingSigner::new(base_signer.clone(), base_history.clone());
        let mut store = LogStore::open(
            base_disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open base store");
        if !pre_entries.is_empty() {
            store
                .append_batch(&pre_entries, 1_700_000_001)
                .expect("populate pre_entries");
        }
    }

    let snap = base_disk.snapshot();
    let new_entries = make_entries(pre_size, batch_len);
    let unacked: Vec<(u64, Vec<u8>)> = new_entries
        .iter()
        .enumerate()
        .map(|(i, e)| (pre_size + i as u64, e.clone()))
        .collect();

    // 1. Dry-run with syscall recording + live concurrent-reader observer on EVERY syscall!
    let dry_disk = SimDisk::from_snapshot(&snap);
    let dry_history = base_history.fork_independent();
    let obs_checks = Rc::new(RefCell::new(0usize));
    {
        let rec = RecordingSigner::new(base_signer.clone(), dry_history.clone());
        let mut store = LogStore::open(
            dry_disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_010,
        )
        .expect("open dry-run store");
        dry_disk.set_record_syscalls(true);
        attach_live_concurrent_reader(
            &dry_disk,
            Sha256Oracle,
            RealSignatureOracle,
            vkeys.clone(),
            true,
            Rc::clone(&obs_checks),
        );
        let receipt = store
            .append_batch(&new_entries, 1_700_000_011)
            .expect("dry-run append");
        assert_eq!(receipt.end_size, pre_size + batch_len as u64);
    }
    let trace = dry_disk.syscall_log();
    assert!(
        !trace.is_empty(),
        "expected non-empty mutating syscall trace for {pre_size} -> {}",
        pre_size + batch_len as u64
    );
    assert_eq!(
        *obs_checks.borrow(),
        trace.len(),
        "concurrent reader must observe every mutating syscall"
    );

    // 2. Crash after every syscall, in every way.
    let end_size = pre_size + batch_len as u64;
    let mut possible_sizes: BTreeSet<u64> = (pre_size..end_size)
        .filter(|size| size.is_multiple_of(TILE_WIDTH as u64))
        .collect();
    possible_sizes.extend([pre_size, end_size]);
    let mut recovered_sizes = BTreeSet::new();
    let mut crash_points = 0usize;
    for (k, ev) in trace.iter().enumerate() {
        for mode in all_crash_modes(ev) {
            let disk = SimDisk::from_snapshot(&snap);
            let history = base_history.fork_independent();

            // Open store cleanly BEFORE arming crash so we crash strictly inside `append_batch`.
            {
                let rec = RecordingSigner::new(base_signer.clone(), history.clone());
                let mut store = LogStore::open(
                    disk.clone(),
                    Sha256Oracle,
                    RealSignatureOracle,
                    rec,
                    ROOT_DIR,
                    ORIGIN.to_vec(),
                    1_700_000_020,
                )
                .expect("open pre-crash store");

                disk.arm_crash_after_op(k, mode);
                let _ = store.append_batch(&new_entries, 1_700_000_021);
                assert!(
                    disk.did_crash(),
                    "crash point k={k} ({:?} on '{}', mode={mode:?}) must fire",
                    ev.op,
                    ev.path
                );
            }

            // Reboot and check live public/ concurrent reader BEFORE recovery!
            disk.reboot();
            check_concurrent_reader_public(
                &disk.reader_view(),
                &Sha256Oracle,
                &RealSignatureOracle,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
                true,
            )
            .unwrap_or_else(|e| {
                panic!(
                    "pre-recovery public/ invalid after crash k={k} ({:?} on '{}', mode={mode:?}): {e}",
                    ev.op, ev.path
                )
            });

            // Recover via LogStore::open (with live concurrent-reader observer during recovery too!).
            let rec_obs_checks = Rc::new(RefCell::new(0usize));
            attach_live_concurrent_reader(
                &disk,
                Sha256Oracle,
                RealSignatureOracle,
                vkeys.clone(),
                false,
                Rc::clone(&rec_obs_checks),
            );
            let recovered_size = {
                let rec = RecordingSigner::new(base_signer.clone(), history.clone());
                let store = LogStore::open(
                    disk.clone(),
                    Sha256Oracle,
                    RealSignatureOracle,
                    rec,
                    ROOT_DIR,
                    ORIGIN.to_vec(),
                    1_700_000_030,
                )
                .unwrap_or_else(|e| {
                    panic!(
                        "LogStore::open failed after crash k={k} ({:?} on '{}', mode={mode:?}): {e}",
                        ev.op, ev.path
                    )
                });
                assert_reported_checkpoint_is_durable(&disk, &store);
                store.tree_size()
            };
            disk.clear_observer();

            assert!(
                possible_sizes.contains(&recovered_size),
                "recovered_size={recovered_size} at k={k}, mode={mode:?}; expected one of {possible_sizes:?}"
            );
            recovered_sizes.insert(recovered_size);

            // Full offline audit (if non-empty) + full signer-history non-equivocation oracle!
            if recovered_size > 0 {
                let summary = audit_log_dir(
                    &disk.reader_view(),
                    &Sha256Oracle,
                    &RealSignatureOracle,
                    PUBLIC_DIR,
                    ORIGIN,
                    &vkeys,
                )
                .unwrap_or_else(|e| {
                    panic!(
                        "audit_log_dir failed after crash k={k} ({:?} on '{}', mode={mode:?}): {e}",
                        ev.op, ev.path
                    )
                });
                assert_eq!(summary.tree_size, recovered_size);
            }

            assert_signer_history_oracle(
                &disk.reader_view(),
                &Sha256Oracle,
                &RealSignatureOracle,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
                &history.records(),
                &acked,
                &unacked,
            );

            // Confirm staging/ is completely clean after recovery.
            assert!(
                disk.reader_view()
                    .list_dir("/log/staging")
                    .expect("list staging")
                    .is_empty(),
                "staging/ must be empty after LogStore::open"
            );

            crash_points += 1;
        }
    }
    assert_eq!(recovered_sizes, possible_sizes);
    crash_points
}

/// Crashes the creation of a log after every syscall, in every way. The next open must finish the job
/// and never mistake the leftovers for a log that lost its checkpoint.
#[test]
fn exhaustive_crash_while_creating_a_log() {
    let signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, 1005);
    let open = |disk: &SimDisk, timestamp| {
        LogStore::open(
            disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            signer.clone(),
            ROOT_DIR,
            ORIGIN.to_vec(),
            timestamp,
        )
    };
    let dry_disk = SimDisk::new(1005);
    dry_disk.set_record_syscalls(true);
    let store = open(&dry_disk, 100).expect("create");
    assert_reported_checkpoint_is_durable(&dry_disk, &store);
    let trace = dry_disk.syscall_log();

    let mut crash_points = 0;
    for (k, event) in trace.iter().enumerate() {
        for mode in all_crash_modes(event) {
            let disk = SimDisk::new(1005);
            disk.arm_crash_after_op(k, mode);
            let _ = open(&disk, 100);
            assert!(disk.did_crash());
            disk.reboot();

            let mut store = open(&disk, 101)
                .unwrap_or_else(|e| panic!("after crash k={k} on {event:?}, mode={mode:?}: {e}"));
            assert_eq!(store.tree_size(), 0);
            assert_reported_checkpoint_is_durable(&disk, &store);
            store.append_batch(&[b"first"], 102).expect("append");
            crash_points += 1;
        }
    }
    eprintln!("[DST] exhaustive creation crash points: {crash_points}");
    assert!(crash_points >= trace.len());
}

#[test]
fn exhaustive_crash_255_to_257_real_hybrid() {
    // Two entries in two bundles: the only outcome a one-entry batch cannot show is half a batch.
    let points = run_exhaustive_boundary_real_hybrid(255, 2, 1004);
    eprintln!("[DST] exhaustive 255->257 crash points: {points}");
}

#[test]
fn exhaustive_crash_0_to_1_real_hybrid() {
    let points = run_exhaustive_boundary_real_hybrid(0, 1, 1001);
    eprintln!("[DST] exhaustive 0->1 crash points: {points}");
    assert!(
        points >= 20,
        "expected >= 20 crash points for 0->1, got {points}"
    );
}

#[test]
fn exhaustive_crash_255_to_256_real_hybrid() {
    let points = run_exhaustive_boundary_real_hybrid(255, 1, 1002);
    eprintln!("[DST] exhaustive 255->256 crash points: {points}");
    assert!(
        points >= 40,
        "expected >= 40 crash points for 255->256, got {points}"
    );
}

#[test]
fn exhaustive_crash_256_to_257_real_hybrid() {
    let points = run_exhaustive_boundary_real_hybrid(256, 1, 1003);
    eprintln!("[DST] exhaustive 256->257 crash points: {points}");
    assert!(
        points >= 24,
        "expected >= 24 crash points for 256->257, got {points}"
    );
}

#[test]
fn exhaustive_crash_65535_to_65536_fast_signer() {
    // Fast deterministic signer + FastHasher + lightweight O(log n) per-crash verification keeps
    // 65535->65536 (level-2 partial tile transition `tile/2/000.p/1`) well under 1s in debug!
    let base_disk = SimDisk::new(65535);
    let base_history = SignerHistory::new();
    let base_signer = FastMockSigner::new_ed25519_with_hasher(&FastHasher, ED_KEY_NAME, 65535);
    let vkeys = base_signer.required_vkeys().to_vec();

    // Populate 65,535 entries in one batch (all 255 full L0 tiles + 000.p/255 L1 partial + 255.p/255 L0 partial).
    let pre_entries: Vec<Vec<u8>> = (0..65_535u64).map(|i| i.to_le_bytes().to_vec()).collect();
    let entry_65535 = 65_535u64.to_le_bytes().to_vec();

    let root_65535 = {
        let rec = RecordingSigner::new(base_signer.clone(), base_history.clone());
        let mut store = LogStore::open(
            base_disk.clone(),
            FastHasher,
            FastMockVerifier,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open 65535 base");
        let r = store
            .append_batch(&pre_entries, 1_700_000_001)
            .expect("append 65535 entries");
        assert_eq!(r.end_size, 65_535);
        r.root_hash
    };

    let snap = base_disk.snapshot();

    // Dry-run 65535 -> 65536 with live lightweight concurrent-reader check at every syscall.
    let dry_disk = SimDisk::from_snapshot(&snap);
    let dry_history = base_history.fork_independent();
    let obs_checks = Rc::new(RefCell::new(0usize));
    let root_65536 = {
        let rec = RecordingSigner::new(base_signer.clone(), dry_history.clone());
        let mut store = LogStore::open(
            dry_disk.clone(),
            FastHasher,
            FastMockVerifier,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_010,
        )
        .expect("open dry 65535");
        dry_disk.set_record_syscalls(true);
        attach_live_concurrent_reader(
            &dry_disk,
            FastHasher,
            FastMockVerifier,
            vkeys.clone(),
            false,
            Rc::clone(&obs_checks),
        );
        let r = store
            .append_batch(std::slice::from_ref(&entry_65535), 1_700_000_011)
            .expect("append 65536th entry");
        assert_eq!(r.end_size, 65_536);
        r.root_hash
    };
    let trace = dry_disk.syscall_log();
    assert!(
        trace.len() >= 20,
        "expected >= 20 syscalls for 65535->65536 (L0+L1+L2+checkpoint+GC), got {}",
        trace.len()
    );
    assert_eq!(*obs_checks.borrow(), trace.len());
    // Confirm level-2 partial tile `tile/2/000.p/1` was actually created!
    assert!(
        dry_disk
            .reader_view()
            .exists("/log/public/tile/2/000.p/1")
            .expect("exists L2 tile"),
        "65536 leaves must produce level-2 partial hash tile tile/2/000.p/1"
    );

    // Run full offline audit ONCE on the clean 65,536-leaf tree!
    let full_summary = audit_log_dir(
        &dry_disk.reader_view(),
        &FastHasher,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
    )
    .expect("full audit of 65,536-leaf tree");
    assert_eq!(full_summary.tree_size, 65_536);
    assert_eq!(full_summary.root_hash, root_65536);
    assert_eq!(full_summary.entry_bundles_checked, 256);
    assert_eq!(full_summary.hash_tiles_checked, 256 + 1 + 1); // 256 L0 + 1 L1 + 1 L2.p/1

    // Crash after every syscall, in every way.
    let lh_0 = VerifiedTlogCore::leaf_hash(&FastHasher, &pre_entries[0]).expect("lh0");
    let lh_65534 = VerifiedTlogCore::leaf_hash(&FastHasher, &pre_entries[65_534]).expect("lh65534");
    let lh_65535 = VerifiedTlogCore::leaf_hash(&FastHasher, &entry_65535).expect("lh65535");

    let mut crash_points = 0usize;
    for (k, ev) in trace.iter().enumerate() {
        for mode in all_crash_modes(ev) {
            let disk = SimDisk::from_snapshot(&snap);
            let history = base_history.fork_independent();

            {
                let rec = RecordingSigner::new(base_signer.clone(), history.clone());
                let mut store = LogStore::open(
                    disk.clone(),
                    FastHasher,
                    FastMockVerifier,
                    rec,
                    ROOT_DIR,
                    ORIGIN.to_vec(),
                    1_700_000_020,
                )
                .expect("open pre-crash 65535");
                disk.arm_crash_after_op(k, mode);
                let _ = store.append_batch(std::slice::from_ref(&entry_65535), 1_700_000_021);
                assert!(disk.did_crash(), "crash point k={k} must trigger");
            }

            disk.reboot();
            check_concurrent_reader_public(
                &disk.reader_view(),
                &FastHasher,
                &FastMockVerifier,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
                false,
            )
            .unwrap_or_else(|e| panic!("pre-recovery 65535->65536 reader failed k={k}: {e}"));

            let (rec_size, rec_root) = {
                let rec = RecordingSigner::new(base_signer.clone(), history.clone());
                let store = LogStore::open(
                    disk.clone(),
                    FastHasher,
                    FastMockVerifier,
                    rec,
                    ROOT_DIR,
                    ORIGIN.to_vec(),
                    1_700_000_030,
                )
                .unwrap_or_else(|e| {
                    panic!(
                        "65535->65536 open failed k={k} ({:?} on '{}', mode={mode:?}): {e}",
                        ev.op, ev.path
                    )
                });
                (store.tree_size(), store.root_hash())
            };

            let reader = disk.reader_view();
            if rec_size == 65_535 {
                assert_eq!(rec_root, root_65535);
            } else if rec_size == 65_536 {
                assert_eq!(rec_root, root_65536);
                let p65535 = build_inclusion_proof_from_tiles(
                    &reader,
                    &FastHasher,
                    PUBLIC_DIR,
                    65_536,
                    root_65536,
                    65_535,
                )
                .expect("inclusion 65535");
                VerifiedTlogCore::verify_inclusion(
                    &FastHasher,
                    65_535,
                    65_536,
                    lh_65535,
                    &p65535,
                    root_65536,
                )
                .expect("verify inclusion 65535");
            } else {
                panic!("unexpected recovered size {rec_size}");
            }

            // Verify O(log n) inclusion proofs for boundary indices and consistency across signer history!
            for (idx, lh) in [(0u64, lh_0), (65_534u64, lh_65534)] {
                let proof = build_inclusion_proof_from_tiles(
                    &reader,
                    &FastHasher,
                    PUBLIC_DIR,
                    rec_size,
                    rec_root,
                    idx,
                )
                .expect("inclusion");
                VerifiedTlogCore::verify_inclusion(
                    &FastHasher,
                    idx,
                    rec_size,
                    lh,
                    &proof,
                    rec_root,
                )
                .expect("verify inclusion");
            }

            // Verify every signed record in history forms a single consistent prefix chain via witness_advance!
            let mut witness =
                VerifiedTlogCore::witness_init(&FastHasher, &FastMockVerifier, ORIGIN, &vkeys);
            let mut by_size = BTreeMap::new();
            for rec in history.records() {
                let vc = VerifiedTlogCore::verify_checkpoint_note(
                    &FastHasher,
                    &FastMockVerifier,
                    &rec.checkpoint_bytes,
                    ORIGIN,
                    &vkeys,
                )
                .expect("verify history note");
                if let Some(prev) = by_size.insert(vc.tree_size(), vc.clone()) {
                    assert_eq!(
                        prev.root_hash(),
                        vc.root_hash(),
                        "equivocation at equal size"
                    );
                }
            }
            for (&sz, vc) in &by_size {
                assert!(sz <= rec_size, "disk rolled back behind signed checkpoint");
                if witness.last_tree_size() == 0 {
                    VerifiedTlogCore::witness_advance(&FastHasher, &mut witness, vc, &[])
                        .expect("witness initial");
                } else {
                    let cons = build_consistency_proof_from_tiles(
                        &reader,
                        &FastHasher,
                        PUBLIC_DIR,
                        witness.last_tree_size(),
                        sz,
                        witness.last_root_hash(),
                        vc.root_hash(),
                    )
                    .expect("tile consistency");
                    VerifiedTlogCore::verify_consistency(
                        &FastHasher,
                        witness.last_tree_size(),
                        sz,
                        witness.last_root_hash(),
                        vc.root_hash(),
                        &cons,
                    )
                    .expect("verify consistency");
                    VerifiedTlogCore::witness_advance(&FastHasher, &mut witness, vc, &cons)
                        .expect("witness advance");
                }
            }

            crash_points += 1;
        }
    }
    eprintln!("[DST] exhaustive 65535->65536 crash points: {crash_points}");
    assert!(crash_points >= 40);
}

// ---------------------------------------------------------------------------
// 4 Planted-Bug Foils (MUST BE KILLED by SimDisk + Oracle!)
// ---------------------------------------------------------------------------

/// Helper encoding a 1-entry bundle, L0 hash tile, and signed checkpoint for tree_size = 1.
fn prepare_single_entry_artifacts<S: CheckpointSigner>(
    signer: &mut S,
    entry: &[u8],
    ts: u64,
) -> (Vec<u8>, Vec<u8>, Hash32, Vec<u8>) {
    let bundle_bytes = VerifiedTlogCore::encode_entry_bundle(&[entry.to_vec()]).expect("bundle");
    let leaf_hash = VerifiedTlogCore::leaf_hash(&Sha256Oracle, entry).expect("leaf hash");
    let tile_bytes = leaf_hash.0.to_vec();
    let cp_bytes = signer
        .sign_checkpoint(ORIGIN, 1, leaf_hash, ts)
        .expect("sign checkpoint");
    (bundle_bytes, tile_bytes, leaf_hash, cp_bytes)
}

/// Foil 1: Skips `sync_file` on files before renaming into `public/` and syncing directories.
fn append_foil_skipped_file_fsync<S: CheckpointSigner>(
    disk: &mut SimDisk,
    signer: &mut S,
    entry: &[u8],
    ts: u64,
) -> Result<Hash32, FsError> {
    let (bundle, tile, root, cp) = prepare_single_entry_artifacts(signer, entry, ts);
    let _lock = disk.lock_dir_exclusive(ROOT_DIR)?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "staging")?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "public/tile/entries/000.p")?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "public/tile/0/000.p")?;

    // BUG: uses write_file_unsynced instead of write_file_and_sync!
    disk.write_file_unsynced("/log/staging/b.tmp", &bundle)?;
    disk.rename("/log/staging/b.tmp", "/log/public/tile/entries/000.p/1")?;
    disk.sync_dir("/log/public/tile/entries/000.p")?;

    disk.write_file_unsynced("/log/staging/t.tmp", &tile)?;
    disk.rename("/log/staging/t.tmp", "/log/public/tile/0/000.p/1")?;
    disk.sync_dir("/log/public/tile/0/000.p")?;

    disk.write_file_unsynced("/log/staging/cp.tmp", &cp)?;
    disk.rename("/log/staging/cp.tmp", "/log/public/checkpoint")?;
    disk.sync_dir(PUBLIC_DIR)?;
    Ok(root)
}

/// Foil 2: Syncs every file properly, but skips `sync_dir` after renaming into `public/`.
fn append_foil_skipped_dir_fsync<S: CheckpointSigner>(
    disk: &mut SimDisk,
    signer: &mut S,
    entry: &[u8],
    ts: u64,
) -> Result<Hash32, FsError> {
    let (bundle, tile, root, cp) = prepare_single_entry_artifacts(signer, entry, ts);
    let _lock = disk.lock_dir_exclusive(ROOT_DIR)?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "staging")?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "public/tile/entries/000.p")?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "public/tile/0/000.p")?;

    // BUG: file data is synced, but directory syncs after rename are skipped!
    disk.write_file_and_sync("/log/staging/b.tmp", &bundle)?;
    disk.rename("/log/staging/b.tmp", "/log/public/tile/entries/000.p/1")?;

    disk.write_file_and_sync("/log/staging/t.tmp", &tile)?;
    disk.rename("/log/staging/t.tmp", "/log/public/tile/0/000.p/1")?;

    disk.write_file_and_sync("/log/staging/cp.tmp", &cp)?;
    disk.rename("/log/staging/cp.tmp", "/log/public/checkpoint")?;
    Ok(root)
}

/// Foil 3: Publishes `public/checkpoint` FIRST before writing the entry bundle and hash tile!
fn append_foil_checkpoint_first_ordering<S: CheckpointSigner>(
    disk: &mut SimDisk,
    signer: &mut S,
    entry: &[u8],
    ts: u64,
) -> Result<Hash32, FsError> {
    let (bundle, tile, root, cp) = prepare_single_entry_artifacts(signer, entry, ts);
    let _lock = disk.lock_dir_exclusive(ROOT_DIR)?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "staging")?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "public/tile/entries/000.p")?;
    disk.mkdir_all_and_sync_new(ROOT_DIR, "public/tile/0/000.p")?;

    // BUG: publishes checkpoint BEFORE writing bundle & hash tile!
    disk.write_file_and_sync("/log/staging/cp.tmp", &cp)?;
    disk.rename("/log/staging/cp.tmp", "/log/public/checkpoint")?;
    disk.sync_dir(PUBLIC_DIR)?;

    disk.write_file_and_sync("/log/staging/b.tmp", &bundle)?;
    disk.rename("/log/staging/b.tmp", "/log/public/tile/entries/000.p/1")?;
    disk.sync_dir("/log/public/tile/entries/000.p")?;

    disk.write_file_and_sync("/log/staging/t.tmp", &tile)?;
    disk.rename("/log/staging/t.tmp", "/log/public/tile/0/000.p/1")?;
    disk.sync_dir("/log/public/tile/0/000.p")?;
    Ok(root)
}

/// Foil 4: Buggy rollback recovery deletes ahead-of-checkpoint bundles/tiles instead of rolling
/// forward, allowing a conflicting entry to be signed at the same `tree_size` (equivocation!).
fn append_foil_rollback_recovery<S: CheckpointSigner>(
    disk: &mut SimDisk,
    signer: &mut S,
    conflicting_entry: &[u8],
    ts: u64,
) {
    // BUG: deletes uncommitted durable bundle & tile instead of rolling forward!
    let _ = disk.remove_file("/log/public/tile/entries/000.p/1");
    let _ = disk.sync_dir("/log/public/tile/entries/000.p");
    let _ = disk.remove_file("/log/public/tile/0/000.p/1");
    let _ = disk.sync_dir("/log/public/tile/0/000.p");

    // Re-open (now at size 0!) and append a conflicting entry at index 0 -> signs conflicting tree_size=1!
    let mut store = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        signer,
        ROOT_DIR,
        ORIGIN.to_vec(),
        ts,
    )
    .expect("buggy rollback open at 0");
    store
        .append_batch(&[conflicting_entry], ts + 1)
        .expect("buggy conflicting append");
}

#[test]
fn foil_1_skipped_file_fsync_is_killed() {
    for (idx, loss_mode) in UnsyncedDataLossMode::ALL.into_iter().enumerate() {
        let mut disk = SimDisk::new(2000 + idx as u64);
        let history = SignerHistory::new();
        let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 2001);
        let vkeys = mock.required_vkeys().to_vec();
        let mut rec = RecordingSigner::new(mock.clone(), history.clone());

        let entry = b"foil-1-entry";
        append_foil_skipped_file_fsync(&mut disk, &mut rec, entry, 1_700_000_001)
            .expect("foil 1 appears to succeed before power loss");

        // Power loss strikes! Unsynced file contents are lost/corrupted while dir entries survive!
        disk.crash_now(CrashMode::PowerLoss(loss_mode));

        let audit_res = audit_log_dir(
            &disk.reader_view(),
            &Sha256Oracle,
            &FastMockVerifier,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys,
        );
        assert!(
            audit_res.is_err(),
            "foil_skipped_file_fsync MUST be killed by audit_log_dir under {loss_mode:?}"
        );

        let open_res = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock, history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        );
        assert!(
            open_res.is_err(),
            "foil_skipped_file_fsync MUST fail-stop LogStore::open under {loss_mode:?}"
        );

        let oracle_res = check_signer_history_oracle(
            &disk.reader_view(),
            &Sha256Oracle,
            &FastMockVerifier,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys,
            &history.records(),
            &[(0, entry.to_vec())],
            &[],
        );
        assert!(
            oracle_res.is_err(),
            "foil_skipped_file_fsync MUST be killed by signer-history oracle under {loss_mode:?}"
        );
    }
}

#[test]
fn foil_2_skipped_dir_fsync_is_killed() {
    let mut disk = SimDisk::new(2002);
    let history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 2002);
    let vkeys = mock.required_vkeys().to_vec();
    let mut rec = RecordingSigner::new(mock.clone(), history.clone());

    LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        &mut rec,
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_000,
    )
    .expect("create the log");
    let entry = b"foil-2-acknowledged-entry";
    append_foil_skipped_dir_fsync(&mut disk, &mut rec, entry, 1_700_000_001)
        .expect("foil 2 appears to succeed before power loss");

    // Power loss strikes: unsynced directory renames vanish!
    disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));

    // Reopen succeeds at tree_size=0 (the append vanished!), so the oracle MUST kill it!
    let reopened = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock, history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_002,
    )
    .expect("reopen after lost dir entries");
    assert_eq!(reopened.tree_size(), 0);

    let oracle_err = check_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &[(0, entry.to_vec())],
        &[],
    )
    .expect_err("foil_skipped_dir_fsync MUST be killed by signer-history oracle");
    assert!(
        oracle_err.contains("behind signed history") || oracle_err.contains("MISSING"),
        "unexpected oracle error: {oracle_err}"
    );
}

#[test]
fn foil_3_checkpoint_first_ordering_is_killed() {
    // Kill path A: Live concurrent reader catches missing tiles right after checkpoint rename!
    let mut disk = SimDisk::new(2003);
    let history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 2003);
    let vkeys = mock.required_vkeys().to_vec();
    let mut rec = RecordingSigner::new(mock.clone(), history.clone());

    let reader_violations = Rc::new(RefCell::new(Vec::<String>::new()));
    let rv_clone = Rc::clone(&reader_violations);
    let vkeys_obs = vkeys.clone();
    disk.set_observer(move |reader, op, path| {
        if let Err(err) = check_concurrent_reader_public(
            reader,
            &Sha256Oracle,
            &FastMockVerifier,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys_obs,
            true,
        ) {
            rv_clone.borrow_mut().push(format!("{op:?}@{path}: {err}"));
        }
    });

    append_foil_checkpoint_first_ordering(&mut disk, &mut rec, b"foil-3-entry", 1_700_000_001)
        .expect("foil 3 finishes");
    assert!(
        !reader_violations.borrow().is_empty(),
        "foil_checkpoint_first_ordering MUST be killed by concurrent reader observer!"
    );

    // Kill path B: Power loss right after checkpoint sync leaves durable checkpoint pointing to missing tiles!
    let mut disk2 = SimDisk::new(20031);
    let history2 = SignerHistory::new();
    let mut rec2 = RecordingSigner::new(mock.clone(), history2.clone());
    // Find the exact syscall index of `SyncDir` on `/log/public` right after checkpoint publish.
    disk2.set_record_syscalls(true);
    let snap = disk2.snapshot();
    append_foil_checkpoint_first_ordering(&mut disk2, &mut rec2, b"foil-3-entry", 1_700_000_001)
        .expect("trace foil 3");
    let cp_sync_idx = disk2
        .syscall_log()
        .iter()
        .rfind(|ev| ev.op == SyscallOp::SyncDir && ev.path == PUBLIC_DIR)
        .expect("public sync_dir event")
        .index;

    let mut disk3 = SimDisk::from_snapshot(&snap);
    let history3 = SignerHistory::new();
    let mut rec3 = RecordingSigner::new(mock.clone(), history3.clone());
    disk3.arm_crash_after_op(
        cp_sync_idx,
        CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable),
    );
    let _ = append_foil_checkpoint_first_ordering(
        &mut disk3,
        &mut rec3,
        b"foil-3-entry",
        1_700_000_001,
    );
    assert!(disk3.did_crash());
    disk3.reboot();

    let audit_err = audit_log_dir(
        &disk3.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
    );
    assert!(
        audit_err.is_err(),
        "foil_checkpoint_first_ordering MUST fail audit_log_dir after power loss"
    );
    let open_err = LogStore::open(
        disk3,
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock, history3),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_002,
    );
    assert!(
        open_err.is_err(),
        "foil_checkpoint_first_ordering MUST fail LogStore::open after power loss"
    );
}

#[test]
fn foil_4_rollback_recovery_is_killed() {
    let mut disk = SimDisk::new(2004);
    let history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 2004);
    let vkeys = mock.required_vkeys().to_vec();

    // Step 1: Open store cleanly.
    {
        let rec = RecordingSigner::new(mock.clone(), history.clone());
        let _store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("init store");
    }
    let snap = disk.snapshot();

    // Find the syscall right after `Rename` of `checkpoint.tmp -> public/checkpoint` (BEFORE `sync_dir(public)`!).
    let dry = SimDisk::from_snapshot(&snap);
    {
        let rec = RecordingSigner::new(mock.clone(), SignerHistory::new());
        let mut store = LogStore::open(
            dry.clone(),
            Sha256Oracle,
            FastMockVerifier,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_001,
        )
        .expect("dry open");
        dry.set_record_syscalls(true);
        store
            .append_batch(&[b"entry-A"], 1_700_000_002)
            .expect("dry append");
    }
    let cp_rename_idx = dry
        .syscall_log()
        .iter()
        .find(|ev| ev.op == SyscallOp::Rename && ev.path == "/log/public/checkpoint")
        .expect("checkpoint rename")
        .index;

    // Step 2: Crash with PowerLoss right after `rename` (BEFORE `sync_dir(public)`).
    // Now `history` contains `(tree_size=1, root_A)`, `public/checkpoint` was lost,
    // and bundle+tile for `entry-A` are durable!
    disk = SimDisk::from_snapshot(&snap);
    {
        let rec = RecordingSigner::new(mock.clone(), history.clone());
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_001,
        )
        .expect("open pre-crash");
        disk.arm_crash_after_op(
            cp_rename_idx,
            CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable),
        );
        let _ = store.append_batch(&[b"entry-A"], 1_700_000_002);
        assert!(disk.did_crash());
    }
    disk.reboot();
    let signed_sizes = || -> Vec<u64> { history.records().iter().map(|r| r.tree_size).collect() };
    assert_eq!(
        signed_sizes(),
        [0, 1],
        "signed (1, root_A) before the crash"
    );

    // Step 3: Run buggy rollback recovery which deletes bundle-A and signs conflicting entry-B!
    let mut rec_buggy = RecordingSigner::new(mock, history.clone());
    append_foil_rollback_recovery(
        &mut disk,
        &mut rec_buggy,
        b"entry-B-CONFLICTING",
        1_700_000_010,
    );
    assert_eq!(signed_sizes(), [0, 1, 1], "signed two trees of size 1");

    // Step 4: Signer-history oracle MUST kill this equivocation with RootMismatchAtEqualSize!
    let oracle_err = check_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &[],
        &[],
    )
    .expect_err("foil_rollback_recovery MUST be killed by signer-history non-equivocation oracle");
    assert!(
        oracle_err.contains("EQUIVOCATION") && oracle_err.contains("RootMismatchAtEqualSize"),
        "expected RootMismatchAtEqualSize equivocation, got: {oracle_err}"
    );
}

// ---------------------------------------------------------------------------
// Explicit Fault-Class Verification Tests (Classes 5..16)
// ---------------------------------------------------------------------------

#[test]
fn fault_class_5_and_6_sector_torn_writes_short_write_eintr() {
    let disk = SimDisk::new(3005);
    let history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 3005);
    let vkeys = mock.required_vkeys().to_vec();

    // Commit a 256-entry batch (8192-byte full hash tile = 16 sectors, >3KB hybrid checkpoint = 7 sectors).
    let batch1 = make_entries(0, 256);
    {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open");
        store
            .append_batch(&batch1, 1_700_000_001)
            .expect("commit 256");

        // Fault class 6a: ShortWrite on staging write -> must fail, poison store, preserve size 256!
        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::Write),
            path_contains: None,
            skip_matches: 0,
            fault: InjectedFault::ShortWrite,
        });
        let err = store
            .append_batch(&[b"short-write-entry"], 1_700_000_002)
            .expect_err("short write must fail");
        assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
        assert!(store.is_poisoned());
        assert_eq!(store.tree_size(), 256);
        assert_eq!(
            store.append_batch(&[b"after-poison"], 1_700_000_003),
            Err(StoreError::Poisoned)
        );
    }

    // Reopen cleanly after short write and test EINTR on rename.
    {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_004,
        )
        .expect("reopen after short write");
        assert_eq!(store.tree_size(), 256);

        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::Rename),
            path_contains: None,
            skip_matches: 0,
            fault: InjectedFault::Eintr,
        });
        let err = store
            .append_batch(&[b"eintr-entry"], 1_700_000_005)
            .expect_err("EINTR must fail");
        assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
        assert!(store.is_poisoned());
        assert_eq!(store.tree_size(), 256);
    }

    // Fault class 5: 512B sector-granular torn write on multi-sector bundle + hash tile during power loss.
    let batch2 = make_entries(256, 256); // 8192-byte tile + multi-sector bundle
    {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_006,
        )
        .expect("reopen after eintr");
        // Crash right after the very first `Write` (before `SyncFile`) with SectorTornWrite!
        disk.arm_crash_after_op(
            0,
            CrashMode::PowerLoss(UnsyncedDataLossMode::SectorTornWrite),
        );
        let _ = store.append_batch(&batch2, 1_700_000_007);
        assert!(disk.did_crash());
    }
    disk.reboot();

    let recovered = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock, history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_008,
    )
    .expect("recover after sector torn write in staging");
    assert_eq!(recovered.tree_size(), 256);

    let acked: Vec<(u64, Vec<u8>)> = batch1
        .into_iter()
        .enumerate()
        .map(|(i, e)| (i as u64, e))
        .collect();
    assert_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &acked,
        &[],
    );
}

#[test]
fn fault_class_7_fsync_eio_false_success_trap() {
    // Part A: Verify SimDisk's false-success trap genuinely catches a naive retrying caller!
    {
        let mut raw_disk = SimDisk::new(3007);
        raw_disk
            .mkdir_all_and_sync_new("/", "trap")
            .expect("mkdir /trap");
        raw_disk
            .write_file_unsynced("/trap/data", b"precious-payload")
            .expect("write");
        raw_disk.sync_dir("/trap").expect("sync /trap");
        raw_disk.inject_fault(FaultRule {
            op: Some(SyscallOp::SyncFile),
            path_contains: Some("/trap/data".to_string()),
            skip_matches: 0,
            fault: InjectedFault::FsyncEioWithFalseSuccessTrap,
        });
        assert!(
            raw_disk.sync_file("/trap/data").is_err(),
            "1st fsync -> EIO"
        );
        // Naive caller retries fsync -> gets FALSE Ok(()) while durable disk stays empty!
        assert!(
            raw_disk.sync_file("/trap/data").is_ok(),
            "2nd fsync -> false Ok trap"
        );
        assert_eq!(raw_disk.false_success_trap_hits(), 1);
        raw_disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));
        assert!(
            raw_disk
                .read_file("/trap/data", 64)
                .expect("read")
                .is_empty(),
            "durable data stayed un-updated despite false-success retry!"
        );
    }

    // Part B: Verify LogStore NEVER retries fsync after EIO (0 trap hits, immediate poisoning!).
    let disk = SimDisk::new(30072);
    let history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 30072);
    let vkeys = mock.required_vkeys().to_vec();

    {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open");
        store
            .append_batch(&[b"committed-0"], 1_700_000_001)
            .expect("commit 0");

        // Inject FsyncEioWithFalseSuccessTrap on next SyncFile.
        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::SyncFile),
            path_contains: None,
            skip_matches: 0,
            fault: InjectedFault::FsyncEioWithFalseSuccessTrap,
        });
        let err = store
            .append_batch(&[b"eio-target"], 1_700_000_002)
            .expect_err("EIO must fail append_batch");
        assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
        assert!(
            store.is_poisoned(),
            "store must immediately poison on fsync EIO"
        );
        assert_eq!(store.tree_size(), 1);
        assert_eq!(
            store.append_batch(&[b"retry-attempt"], 1_700_000_003),
            Err(StoreError::Poisoned)
        );
        assert_eq!(
            disk.false_success_trap_hits(),
            0,
            "LogStore MUST NEVER retry fsync after EIO!"
        );
    }

    // Also test FsyncEioWithFalseSuccessTrap on SyncDir!
    {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_004,
        )
        .expect("reopen");
        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::SyncDir),
            path_contains: None,
            skip_matches: 0,
            fault: InjectedFault::FsyncEioWithFalseSuccessTrap,
        });
        let err = store
            .append_batch(&[b"dir-eio-target"], 1_700_000_005)
            .expect_err("sync_dir EIO must fail");
        assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
        assert!(store.is_poisoned());
        assert_eq!(disk.false_success_trap_hits(), 0);
    }

    // Power loss + reopen recovers cleanly!
    disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));
    let final_store = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock, history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_010,
    )
    .expect("recover cleanly");
    assert!(final_store.tree_size() >= 1);
    assert_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &[(0, b"committed-0".to_vec())],
        &[],
    );
}

#[test]
fn fault_class_8_lying_fsync_probe_caught_by_audit_and_witness() {
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 3008);
    let vkeys = mock.required_vkeys().to_vec();

    // Probe A: Storage lies on tile/bundle `sync_file` while syncing checkpoint & dirs ->
    // power loss leaves a valid checkpoint pointing to empty/corrupt tiles -> audit & open catch it!
    {
        let disk = SimDisk::new(30081);
        {
            let mut store = LogStore::open(
                disk.clone(),
                Sha256Oracle,
                FastMockVerifier,
                RecordingSigner::new(mock.clone(), SignerHistory::new()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_000,
            )
            .expect("open");
            disk.set_lying_fsync(LyingFsyncMode::DropNonCheckpointFileSync);
            store
                .append_batch(&[b"lying-tile-entry"], 1_700_000_001)
                .expect("append believes fsync succeeded");
        }
        disk.set_lying_fsync(LyingFsyncMode::Off);
        disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));

        assert!(
            audit_log_dir(
                &disk.reader_view(),
                &Sha256Oracle,
                &FastMockVerifier,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
            )
            .is_err(),
            "audit_log_dir must detect lying fsync on tiles/bundles"
        );
        assert!(
            LogStore::open(
                disk,
                Sha256Oracle,
                FastMockVerifier,
                RecordingSigner::new(mock.clone(), SignerHistory::new()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_002,
            )
            .is_err(),
            "LogStore::open must fail-stop when lying fsync corrupted tiles"
        );
    }

    // Probe B: Storage lies on ALL fsyncs after size=1 -> power loss reverts disk to size=1 while
    // external WitnessState already observed size=2 -> witness catches StaleTreeSize & RootMismatchAtEqualSize!
    {
        let disk = SimDisk::new(30082);
        let mut witness =
            VerifiedTlogCore::witness_init(&Sha256Oracle, &FastMockVerifier, ORIGIN, &vkeys);
        {
            let mut store = LogStore::open(
                disk.clone(),
                Sha256Oracle,
                FastMockVerifier,
                RecordingSigner::new(mock.clone(), SignerHistory::new()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_000,
            )
            .expect("open");
            let r1 = store
                .append_batch(&[b"honest-0"], 1_700_000_001)
                .expect("commit 1");
            let vc1 = VerifiedTlogCore::verify_checkpoint_note(
                &Sha256Oracle,
                &FastMockVerifier,
                &r1.checkpoint_bytes,
                ORIGIN,
                &vkeys,
            )
            .expect("vc1");
            VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc1, &[])
                .expect("witness -> 1");

            // Now disk lies about ALL fsyncs!
            disk.set_lying_fsync(LyingFsyncMode::DropAll);
            let r2 = store
                .append_batch(&[b"lost-1"], 1_700_000_002)
                .expect("commit 2 (lied)");
            let vc2 = VerifiedTlogCore::verify_checkpoint_note(
                &Sha256Oracle,
                &FastMockVerifier,
                &r2.checkpoint_bytes,
                ORIGIN,
                &vkeys,
            )
            .expect("vc2");
            let cons = build_consistency_proof_from_tiles(
                &disk.reader_view(),
                &Sha256Oracle,
                PUBLIC_DIR,
                1,
                2,
                r1.root_hash,
                r2.root_hash,
            )
            .expect("cons 1->2");
            VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc2, &cons)
                .expect("witness -> 2");
        }
        disk.set_lying_fsync(LyingFsyncMode::Off);
        disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));

        // After power loss, disk is back at size=1; presenting checkpoint to witness -> StaleTreeSize!
        let stale_cp = disk
            .reader_view()
            .read_file("/log/public/checkpoint", MAX_NOTE_BYTES)
            .expect("cp");
        let stale_vc = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &FastMockVerifier,
            &stale_cp,
            ORIGIN,
            &vkeys,
        )
        .expect("stale vc");
        assert_eq!(
            VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &stale_vc, &[]),
            Err(WitnessError::StaleTreeSize)
        );

        // Appending a different entry at size 2 -> RootMismatchAtEqualSize!
        let mut reopened = LogStore::open(
            disk,
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock, SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_003,
        )
        .expect("reopen at 1");
        let r2_fork = reopened
            .append_batch(&[b"forked-1"], 1_700_000_004)
            .expect("forked 2");
        let vc2_fork = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &FastMockVerifier,
            &r2_fork.checkpoint_bytes,
            ORIGIN,
            &vkeys,
        )
        .expect("vc2 fork");
        assert_eq!(
            VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc2_fork, &[]),
            Err(WitnessError::RootMismatchAtEqualSize)
        );
    }
}

#[test]
fn fault_class_9_enospc_and_eio_on_every_operation() {
    let base_disk = SimDisk::new(3009);
    let base_history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 3009);
    let vkeys = mock.required_vkeys().to_vec();

    // Pre-populate 255 entries so the next 1-entry append exercises Write, SyncFile, Mkdir,
    // Rename, SyncDir, Read, Exists, ListDir, and RemoveFile!
    let pre = make_entries(0, 255);
    {
        let mut store = LogStore::open(
            base_disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), base_history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open");
        store.append_batch(&pre, 1_700_000_001).expect("commit 255");
    }
    let snap = base_disk.snapshot();
    let acked: Vec<(u64, Vec<u8>)> = pre
        .into_iter()
        .enumerate()
        .map(|(i, e)| (i as u64, e))
        .collect();

    let ops = [
        SyscallOp::Write,
        SyscallOp::SyncFile,
        SyscallOp::Mkdir,
        SyscallOp::Rename,
        SyscallOp::SyncDir,
        SyscallOp::Read,
    ];
    for op in ops {
        for fault in [InjectedFault::Enospc, InjectedFault::Eio] {
            let disk = SimDisk::from_snapshot(&snap);
            let history = base_history.fork_independent();
            {
                let mut store = LogStore::open(
                    disk.clone(),
                    Sha256Oracle,
                    FastMockVerifier,
                    RecordingSigner::new(mock.clone(), history.clone()),
                    ROOT_DIR,
                    ORIGIN.to_vec(),
                    1_700_000_010,
                )
                .expect("open");
                disk.inject_fault(FaultRule {
                    op: Some(op),
                    path_contains: None,
                    skip_matches: 0,
                    fault: fault.clone(),
                });
                let err = store
                    .append_batch(&[make_entry(255)], 1_700_000_011)
                    .expect_err("injected fault must fail append_batch");
                assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
                assert!(
                    store.is_poisoned(),
                    "must poison on {fault:?} during {op:?}"
                );
                assert_eq!(store.tree_size(), 255);
            }
            disk.clear_faults();
            disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));
            let recovered = LogStore::open(
                disk.clone(),
                Sha256Oracle,
                FastMockVerifier,
                RecordingSigner::new(mock.clone(), history.clone()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_020,
            )
            .expect("recover after fault");
            assert!(recovered.tree_size() == 255 || recovered.tree_size() == 256);
            assert_signer_history_oracle(
                &disk.reader_view(),
                &Sha256Oracle,
                &FastMockVerifier,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
                &history.records(),
                &acked,
                &[(255, make_entry(255))],
            );
        }
    }

    // Also test Exists & ListDir & RemoveFile fault injection during open/cleanup!
    for op in [SyscallOp::Exists, SyscallOp::ListDir] {
        let disk = SimDisk::from_snapshot(&snap);
        disk.inject_fault(FaultRule {
            op: Some(op),
            path_contains: None,
            skip_matches: 0,
            fault: InjectedFault::Eio,
        });
        let err = LogStore::open(
            disk,
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_030,
        );
        assert!(matches!(err, Err(StoreError::Fs(FsError::Io(_)))));
    }

    // RemoveFile EIO during staging cleanup in `open`:
    {
        let mut disk = SimDisk::from_snapshot(&snap);
        disk.write_file_and_sync("/log/staging/obj-9.tmp", b"junk")
            .expect("seed orphan");
        disk.sync_dir("/log/staging").expect("sync staging");
        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::RemoveFile),
            path_contains: Some("obj-9.tmp".to_string()),
            skip_matches: 0,
            fault: InjectedFault::Enospc,
        });
        let err = LogStore::open(
            disk,
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock, SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_031,
        );
        assert!(matches!(err, Err(StoreError::Fs(FsError::Io(_)))));
    }
}

#[test]
fn fault_class_10_bitrot_single_bit_flip_and_read_eio() {
    let base_disk = SimDisk::new(3010);
    let signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, 3010);
    let vkeys = signer.required_vkeys().to_vec();

    // Commit 257 entries so we have: public/checkpoint, L0 full tile, L0 partial tile, L1 partial tile,
    // full entry bundle, and partial entry bundle.
    {
        let mut store = LogStore::open(
            base_disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            RecordingSigner::new(signer.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open");
        store
            .append_batch(&make_entries(0, 257), 1_700_000_001)
            .expect("commit 257");
    }
    let snap = base_disk.snapshot();

    // 1. 1-bit flip in durable `public/checkpoint` (real Ed25519 + ML-DSA-44!) ->
    //    `open` MUST fail-stop with ZERO signer calls, and `audit_log_dir` MUST fail!
    {
        let disk = SimDisk::from_snapshot(&snap);
        let cp_len = disk
            .reader_view()
            .read_file("/log/public/checkpoint", MAX_NOTE_BYTES)
            .expect("cp")
            .len();
        disk.flip_bit("/log/public/checkpoint", cp_len - 10, 3)
            .expect("flip bit in ML-DSA-44 sig");

        let history = SignerHistory::new();
        let open_res = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            RecordingSigner::new(signer.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        );
        assert!(open_res.is_err(), "bitrot checkpoint must fail-stop open");
        assert_eq!(
            history.len(),
            0,
            "must NEVER re-sign over bitrot checkpoint"
        );
        assert!(audit_log_dir(
            &disk.reader_view(),
            &Sha256Oracle,
            &RealSignatureOracle,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys,
        )
        .is_err());
    }

    // 2. 1-bit flip in L0 hash tile (`tile/0/000` & `tile/0/001.p/1`) and L1 hash tile (`tile/1/000.p/1`)
    //    and entry bundle (`tile/entries/000` & `tile/entries/001.p/1`).
    for (target, must_fail_open) in [
        ("/log/public/tile/0/000", false),
        ("/log/public/tile/0/001.p/1", true),
        ("/log/public/tile/1/000.p/1", true),
        ("/log/public/tile/entries/000", false),
        ("/log/public/tile/entries/001.p/1", false),
    ] {
        let disk = SimDisk::from_snapshot(&snap);
        disk.flip_bit(target, 0, 0).expect("flip bit");
        assert!(
            audit_log_dir(
                &disk.reader_view(),
                &Sha256Oracle,
                &RealSignatureOracle,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
            )
            .is_err(),
            "audit_log_dir must detect 1-bit flip in '{target}'"
        );
        if must_fail_open {
            let open_res = LogStore::open(
                disk,
                Sha256Oracle,
                RealSignatureOracle,
                RecordingSigner::new(signer.clone(), SignerHistory::new()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_003,
            );
            assert!(
                open_res.is_err(),
                "LogStore::open must detect 1-bit flip in right-edge tile '{target}'"
            );
        }
    }

    // 3. Read EIO on checkpoint & tile -> audit_log_dir and LogStore::open fail-stop cleanly!
    {
        let disk = SimDisk::from_snapshot(&snap);
        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::Read),
            path_contains: Some("checkpoint".to_string()),
            skip_matches: 0,
            fault: InjectedFault::Eio,
        });
        assert!(matches!(
            audit_log_dir(
                &disk,
                &Sha256Oracle,
                &RealSignatureOracle,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
            ),
            Err(StoreError::Fs(FsError::Io(_)))
        ));

        disk.inject_fault(FaultRule {
            op: Some(SyscallOp::Read),
            path_contains: Some("/tile/1/".to_string()),
            skip_matches: 0,
            fault: InjectedFault::Eio,
        });
        assert!(matches!(
            LogStore::open(
                disk,
                Sha256Oracle,
                RealSignatureOracle,
                RecordingSigner::new(signer, SignerHistory::new()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_004,
            ),
            Err(StoreError::Fs(FsError::Io(_)))
        ));
    }
}

#[test]
fn fault_class_11_snapshot_reversion_whole_dir_and_single_file() {
    let disk = SimDisk::new(3011);
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 3011);
    let vkeys = mock.required_vkeys().to_vec();
    let mut witness =
        VerifiedTlogCore::witness_init(&Sha256Oracle, &FastMockVerifier, ORIGIN, &vkeys);

    // Commit batch 1 (size 5), take whole-dir snapshot & checkpoint snapshot.
    let (cp1, root1) = {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open");
        let r1 = store
            .append_batch(&make_entries(0, 5), 1_700_000_001)
            .expect("commit 5");
        let vc1 = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &FastMockVerifier,
            &r1.checkpoint_bytes,
            ORIGIN,
            &vkeys,
        )
        .expect("vc1");
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc1, &[])
            .expect("witness -> 5");
        (r1.checkpoint_bytes, r1.root_hash)
    };
    let snap_at_5 = disk.snapshot();

    // Commit batch 2 (size 10), advance external witness to 10.
    let root2 = {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        )
        .expect("open 2");
        let r2 = store
            .append_batch(&make_entries(5, 5), 1_700_000_003)
            .expect("commit 10");
        let vc2 = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &FastMockVerifier,
            &r2.checkpoint_bytes,
            ORIGIN,
            &vkeys,
        )
        .expect("vc2");
        let cons = build_consistency_proof_from_tiles(
            &disk.reader_view(),
            &Sha256Oracle,
            PUBLIC_DIR,
            5,
            10,
            root1,
            r2.root_hash,
        )
        .expect("cons 5->10");
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc2, &cons)
            .expect("witness -> 10");
        r2.root_hash
    };
    let snap_at_10 = disk.snapshot();

    // A. Single-file snapshot reversion: revert ONLY `public/checkpoint` back to size 5 while
    //    durable bundles remain at size 10!
    disk.overwrite_durable_file("/log/public/checkpoint", cp1.clone())
        .expect("revert checkpoint file");
    let stale_vc = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &FastMockVerifier,
        &cp1,
        ORIGIN,
        &vkeys,
    )
    .expect("stale vc");
    assert_eq!(
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &stale_vc, &[]),
        Err(WitnessError::StaleTreeSize)
    );
    // LogStore::open rolls forward from durable bundles back to size 10 with identical root2!
    {
        let recovered = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_004,
        )
        .expect("roll forward after single-file checkpoint reversion");
        assert_eq!(recovered.tree_size(), 10);
        assert_eq!(recovered.root_hash(), root2);
    }

    // B. Whole-dir snapshot reversion back to size 5:
    disk.restore_snapshot(&snap_at_5);
    assert_eq!(
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &stale_vc, &[]),
        Err(WitnessError::StaleTreeSize)
    );

    // Reopen on reverted disk & append 5 DIFFERENT entries -> hits size 10 with conflicting root!
    let r_fork = {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_005,
        )
        .expect("open reverted disk");
        store
            .append_batch(
                &[
                    b"evil-5".as_slice(),
                    b"evil-6",
                    b"evil-7",
                    b"evil-8",
                    b"evil-9",
                ],
                1_700_000_006,
            )
            .expect("forked append to 10")
    };
    let vc_fork = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &FastMockVerifier,
        &r_fork.checkpoint_bytes,
        ORIGIN,
        &vkeys,
    )
    .expect("vc fork");
    assert_eq!(
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc_fork, &[]),
        Err(WitnessError::RootMismatchAtEqualSize)
    );

    // Append 1 more entry on forked disk (size 11 > 10) -> witness rejects with InvalidConsistencyProof!
    let r_fork11 = {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock, SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_007,
        )
        .expect("open forked");
        store
            .append_batch(&[b"evil-10"], 1_700_000_008)
            .expect("fork 11")
    };
    let vc_fork11 = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &FastMockVerifier,
        &r_fork11.checkpoint_bytes,
        ORIGIN,
        &vkeys,
    )
    .expect("vc fork11");
    let forged_proof = build_consistency_proof_from_tiles(
        &disk.reader_view(),
        &Sha256Oracle,
        PUBLIC_DIR,
        10,
        11,
        r_fork.root_hash,
        r_fork11.root_hash,
    )
    .expect("proof against forked 10");
    assert_eq!(
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc_fork11, &forged_proof),
        Err(WitnessError::InvalidConsistencyProof)
    );

    // Restore honest snapshot at 10 -> witness still intact at 10!
    disk.restore_snapshot(&snap_at_10);
    assert_eq!(witness.last_tree_size(), 10);
    assert_eq!(witness.last_root_hash(), root2);
}

#[test]
fn fault_class_13_nested_recovery_crashes_depth_2_and_3() {
    let base_disk = SimDisk::new(3013);
    let base_history = SignerHistory::new();
    let mock = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 3013);
    let vkeys = mock.required_vkeys().to_vec();

    // Commit 10 entries, then crash mid-append of 260 more entries right after Step 1 (bundles durable,
    // hash tiles & checkpoint NOT written yet!) so `LogStore::open` must do substantial roll-forward I/O!
    let pre = make_entries(0, 10);
    let batch2 = make_entries(10, 260);
    {
        let mut store = LogStore::open(
            base_disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), base_history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open");
        store.append_batch(&pre, 1_700_000_001).expect("commit 10");
    }
    let snap = base_disk.snapshot();

    // Find the syscall index right after the 2nd bundle's `sync_dir` (bundles up to 270 durable, tiles not started).
    let dry = SimDisk::from_snapshot(&snap);
    {
        let mut store = LogStore::open(
            dry.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), SignerHistory::new()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        )
        .expect("dry open");
        dry.set_record_syscalls(true);
        store
            .append_batch(&batch2, 1_700_000_003)
            .expect("dry append 260");
    }
    let after_bundles_op = dry
        .syscall_log()
        .iter()
        .rfind(|ev| ev.op == SyscallOp::SyncDir && ev.path.contains("/tile/entries/001.p"))
        .expect("bundle 001.p sync_dir")
        .index;

    // Crash 1 (during append_batch), Crash 2 (during 1st recovery), Crash 3 (during 2nd recovery),
    // Crash 4 (during 3rd recovery), then 4th recovery succeeds!
    let disk = SimDisk::from_snapshot(&snap);
    let history = base_history.fork_independent();
    {
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        )
        .expect("open");
        disk.arm_crash_after_op(
            after_bundles_op,
            CrashMode::PowerLoss(UnsyncedDataLossMode::SectorTornWrite),
        );
        let _ = store.append_batch(&batch2, 1_700_000_003);
        assert!(disk.did_crash());
    }

    // 3 nested recovery crashes deep (both PowerLoss and ProcessKill)!
    let nested_plan = [
        (1usize, CrashMode::PowerLoss(UnsyncedDataLossMode::ZeroFill)),
        (5usize, CrashMode::ProcessKill),
        (10usize, CrashMode::PowerLoss(UnsyncedDataLossMode::Garbage)),
    ];
    for (depth, (crash_op, mode)) in nested_plan.into_iter().enumerate() {
        disk.reboot();
        disk.arm_crash_after_op(crash_op, mode);
        let res = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            FastMockVerifier,
            RecordingSigner::new(mock.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_010 + depth as u64,
        );
        assert!(
            disk.did_crash() && res.is_err(),
            "nested recovery crash depth={} at op={crash_op} must fire",
            depth + 1
        );
    }

    // Final recovery succeeds cleanly and rolls forward all 270 entries!
    disk.reboot();
    let final_store = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock, history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_050,
    )
    .expect("final recovery after 3 nested crashes");
    assert_eq!(final_store.tree_size(), 270);

    let summary = audit_log_dir(
        &disk.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
    )
    .expect("audit after nested recovery");
    assert_eq!(summary.tree_size, 270);

    let acked: Vec<(u64, Vec<u8>)> = pre
        .into_iter()
        .enumerate()
        .map(|(i, e)| (i as u64, e))
        .collect();
    let unacked: Vec<(u64, Vec<u8>)> = batch2
        .into_iter()
        .enumerate()
        .map(|(i, e)| (10 + i as u64, e))
        .collect();
    assert_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &FastMockVerifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &acked,
        &unacked,
    );
}

#[test]
fn fault_class_14_lock_contention_and_fork_pid_mismatch() {
    let disk = SimDisk::new(3014);
    let mock = FastMockSigner::new_ed25519_only(ED_KEY_NAME, 3014);

    let mut store1 = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock.clone(), SignerHistory::new()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_000,
    )
    .expect("store1 open");

    // Second concurrent writer MUST fail with AlreadyLocked!
    let err = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock.clone(), SignerHistory::new()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_001,
    );
    assert!(
        matches!(err, Err(StoreError::Fs(FsError::AlreadyLocked(_)))),
        "second writer must get AlreadyLocked"
    );

    // Fork PID mismatch -> ForkDetected & permanent poisoning!
    let orig_pid = disk.pid();
    disk.set_pid(orig_pid + 42);
    assert_eq!(
        store1.append_batch(&[b"post-fork"], 1_700_000_002),
        Err(StoreError::ForkDetected {
            expected_pid: orig_pid,
            actual_pid: orig_pid + 42,
        })
    );
    assert!(store1.is_poisoned());
    assert_eq!(store1.tree_size(), 0);

    // Even after restoring PID, poisoned store stays permanently poisoned!
    disk.set_pid(orig_pid);
    assert_eq!(
        store1.append_batch(&[b"after-restore"], 1_700_000_003),
        Err(StoreError::Poisoned)
    );

    // Drop store1 -> lock released -> new writer opens cleanly!
    drop(store1);
    let mut store2 = LogStore::open(
        disk,
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(mock, SignerHistory::new()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_004,
    )
    .expect("store2 open after drop");
    let r = store2
        .append_batch(&[b"clean-writer-2"], 1_700_000_005)
        .expect("append");
    assert_eq!(r.end_size, 1);
}

#[test]
fn fault_class_15_sim_clock_zero_backwards_and_far_future() {
    let disk = SimDisk::new(3015);
    let history = SignerHistory::new();
    let signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, 3015);
    let vkeys = signer.required_vkeys().to_vec();
    let mut clock = SimClock::new(0);

    // Clock at 0 -> LogStore::open MUST reject!
    let open_zero = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        RealSignatureOracle,
        RecordingSigner::new(signer.clone(), history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        clock.now(),
    );
    assert!(matches!(open_zero, Err(StoreError::InvalidTimestamp)));

    // Advance clock to normal time -> open succeeds.
    clock.set(1_700_000_000);
    let mut store = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        RealSignatureOracle,
        RecordingSigner::new(signer, history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        clock.now(),
    )
    .expect("open at valid time");

    // Append at clock = 0 -> rejected with InvalidTimestamp and MUST NOT poison store!
    clock.set(0);
    assert_eq!(
        store.append_batch(&[b"zero-ts"], clock.now()),
        Err(StoreError::InvalidTimestamp)
    );
    assert!(!store.is_poisoned(), "timestamp=0 must not poison store");

    // Append at t = 1_700_000_500, then move clock BACKWARDS to t = 1, then FAR FUTURE u64::MAX!
    clock.set(1_700_000_500);
    let r1 = store
        .append_batch(&[b"ts-normal"], clock.now())
        .expect("normal ts");
    assert_eq!(r1.end_size, 1);

    clock.rewind(1_699_999_999);
    assert_eq!(clock.now(), 501);
    let files_before = disk.volatile_files();
    assert_eq!(
        store.append_batch(&[b"ts-backwards"], clock.now()),
        Err(StoreError::TimestampWentBack {
            last: 1_700_000_500,
            given: 501
        })
    );
    assert!(!store.is_poisoned(), "a refused clock must not poison");
    assert_eq!(disk.volatile_files(), files_before, "nothing was written");

    clock.set(1_700_000_500);
    let r2 = store
        .append_batch(&[b"ts-same-second"], clock.now())
        .expect("equal ts");
    assert_eq!(r2.end_size, 2);

    clock.set(u64::MAX);
    let r3 = store
        .append_batch(&[b"ts-far-future"], clock.now())
        .expect("far-future u64::MAX ts");
    assert_eq!(r3.end_size, 3);

    // Verify all 3 signed checkpoints pass real ML-DSA-44 verification & oracle!
    assert_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &RealSignatureOracle,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &[
            (0, b"ts-normal".to_vec()),
            (1, b"ts-same-second".to_vec()),
            (2, b"ts-far-future".to_vec()),
        ],
        &[],
    );
}

/// A signer that ignores the time it is given.
struct OwnClockSigner(FastMockSigner, u64);

impl CheckpointSigner for OwnClockSigner {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        _timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        self.0.sign_checkpoint(origin, tree_size, root_hash, self.1)
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        self.0.required_vkeys()
    }
}

#[test]
fn a_checkpoint_with_another_time_than_asked_for_is_not_published() {
    // Earlier would let signed times go back. Later would block the log until then.
    for clock in [999, 1001] {
        let disk = SimDisk::new(3018);
        let open_with_clock = |clock| {
            let signer = FastMockSigner::new_hybrid(ED_KEY_NAME, PQ_KEY_NAME, 3018);
            LogStore::open(
                disk.clone(),
                Sha256Oracle,
                FastMockVerifier,
                OwnClockSigner(signer, clock),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1000,
            )
            .expect("open")
        };
        drop(open_with_clock(1000));
        let published = disk.durable_files()["/log/public/checkpoint"].clone();

        let err = open_with_clock(clock)
            .append_batch(&[b"entry"], 1000)
            .unwrap_err();
        assert!(matches!(err, StoreError::CheckpointMismatch(_)), "{err}");
        assert_eq!(disk.durable_files()["/log/public/checkpoint"], published);
    }
}

#[test]
fn recovery_refuses_to_sign_with_an_earlier_clock() {
    let disk = SimDisk::new(3017);
    let history = SignerHistory::new();
    let signer = RecordingSigner::new(
        RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, 3017),
        history.clone(),
    );
    let open_at = |timestamp| {
        LogStore::open(
            disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            signer.clone(),
            ROOT_DIR,
            ORIGIN.to_vec(),
            timestamp,
        )
    };

    // Commit one entry at t=100, then lose the signer after the second entry is durable.
    let mut store = open_at(100).expect("open");
    store.append_batch(&[b"a"], 100).expect("commit 1");
    signer.inject_fault(SignerFault::ReturnError);
    store.append_batch(&[b"b"], 101).expect_err("signer fails");
    drop(store);
    let signed_before = history.len();

    // Finishing that append needs a signature, so an earlier clock is refused and signs nothing.
    assert_eq!(
        open_at(99).err(),
        Some(StoreError::TimestampWentBack {
            last: 100,
            given: 99
        })
    );
    assert_eq!(history.len(), signed_before);

    let store = open_at(101).expect("recover once the clock is right");
    assert_eq!((store.tree_size(), store.last_timestamp()), (2, 101));
    drop(store);

    // With nothing to finish, nothing is signed, so the clock does not matter.
    assert_eq!(open_at(1).expect("clean reopen").last_timestamp(), 101);
    assert_eq!(history.len(), signed_before + 1);
}

#[test]
fn fault_class_16_signer_error_and_invalid_signature_rejected_before_publish() {
    let signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, 3016);
    let vkeys = signer.required_vkeys().to_vec();

    for fault in [
        SignerFault::ReturnError,
        SignerFault::CorruptSignature,
        SignerFault::WrongTreeSize,
        SignerFault::WrongRootHash,
    ] {
        let disk = SimDisk::new(3016);
        let history = SignerHistory::new();
        let rec = RecordingSigner::new(signer.clone(), history.clone());

        {
            let mut store = LogStore::open(
                disk.clone(),
                Sha256Oracle,
                RealSignatureOracle,
                rec.clone(),
                ROOT_DIR,
                ORIGIN.to_vec(),
                1_700_000_000,
            )
            .expect("open");
            store
                .append_batch(&[b"good-0"], 1_700_000_001)
                .expect("commit 0");
            let cp_before = disk
                .reader_view()
                .read_file("/log/public/checkpoint", MAX_NOTE_BYTES)
                .expect("cp before");

            rec.inject_fault(fault.clone());
            let err = store
                .append_batch(&[b"pending-1"], 1_700_000_002)
                .expect_err("faulty signer must be rejected before publish");
            match fault {
                SignerFault::ReturnError => assert!(matches!(err, StoreError::SignerFailed(_))),
                SignerFault::CorruptSignature => assert!(matches!(
                    err,
                    StoreError::Note(
                        NoteError::KnownKeySignatureInvalid
                            | NoteError::NonCanonicalBase64
                            | NoteError::MalformedSignatureLine
                    )
                )),
                SignerFault::WrongTreeSize | SignerFault::WrongRootHash => {
                    assert!(matches!(err, StoreError::CheckpointMismatch(_)))
                }
            }
            assert!(store.is_poisoned());
            assert_eq!(store.tree_size(), 1);

            // public/checkpoint MUST remain untouched (bad note NEVER published!).
            let cp_after = disk
                .reader_view()
                .read_file("/log/public/checkpoint", MAX_NOTE_BYTES)
                .expect("cp after");
            assert_eq!(
                cp_before, cp_after,
                "faulty signer output ({fault:?}) must NEVER overwrite public/checkpoint!"
            );
        }

        // Reopen with healthy signer rolls forward `pending-1` cleanly and passes audit + oracle!
        let recovered = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            RecordingSigner::new(signer.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_005,
        )
        .expect("recover with healthy signer");
        assert_eq!(recovered.tree_size(), 2);
        audit_log_dir(
            &disk.reader_view(),
            &Sha256Oracle,
            &RealSignatureOracle,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys,
        )
        .expect("audit after signer-fault recovery");
        assert_signer_history_oracle(
            &disk.reader_view(),
            &Sha256Oracle,
            &RealSignatureOracle,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys,
            &history.records(),
            &[(0, b"good-0".to_vec())],
            &[(1, b"pending-1".to_vec())],
        );
    }
}

// ---------------------------------------------------------------------------
// 256-Seed Randomized Fault-Injection DST Suite + Byte-Identical Replay Check
// ---------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
struct SeedRunOutcome {
    final_size: u64,
    final_root: Hash32,
    history: Vec<tlog_dst::SignedRecord>,
    durable_files: BTreeMap<String, Vec<u8>>,
    trace_digest: Vec<u64>,
    crashes: CrashCounts,
}

/// How many simulated crashes hit an append or a recovery, and how many of those came after it had
/// signed: while publishing the checkpoint or cleaning up.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
struct CrashCounts {
    during_append: usize,
    during_append_after_signing: usize,
    during_recovery: usize,
    during_recovery_after_signing: usize,
}

fn run_randomized_dst_seed_with<S, V>(seed: u64, base_signer: S, verifier: V) -> SeedRunOutcome
where
    S: CheckpointSigner + Clone,
    V: SignatureOracle + Copy + 'static,
{
    let mut rng = SeededRng::new(seed ^ 0xD570_2560_1234_5678);
    let mut clock = SimClock::new(1_700_000_000 + seed * 1000);
    let disk = SimDisk::new(seed);
    let history = SignerHistory::new();
    let vkeys = base_signer.required_vkeys().to_vec();
    let mut crashes = CrashCounts::default();
    let open_store = |disk: &SimDisk, history: &SignerHistory, timestamp: u64| {
        LogStore::open(
            disk.clone(),
            Sha256Oracle,
            verifier,
            RecordingSigner::new(base_signer.clone(), history.clone()),
            ROOT_DIR,
            ORIGIN.to_vec(),
            timestamp,
        )
        .expect("an honest log must open")
    };

    let mut store = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        verifier,
        RecordingSigner::new(base_signer.clone(), history.clone()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        clock.tick(),
    )
    .expect("initial open");

    let mut committed_entries: Vec<Vec<u8>> = Vec::new();
    let mut witness = VerifiedTlogCore::witness_init(&Sha256Oracle, &verifier, ORIGIN, &vkeys);
    let mut trace_digest: Vec<u64> = Vec::new();
    let mut entry_seq: u64 = 0;

    let total_ops = 10 + rng.next_usize(6); // 10..=15 operations per seed
    for step in 0..total_ops {
        // Choose batch size: mostly small (1..=6), occasionally larger to cross 256-entry tile boundary!
        let batch_len = if (step == 2 || step == 5) && seed.is_multiple_of(4) {
            257 // Fill a tile, and so start a level-1 tile, in a quarter of the seeds.
        } else if rng.gen_ratio(1, 6) {
            16 + rng.next_usize(32)
        } else {
            1 + rng.next_usize(6)
        };

        let start_idx = store.tree_size();
        let batch: Vec<Vec<u8>> = (0..batch_len)
            .map(|_| {
                let mut payload = format!("s{seed}-e{entry_seq}-").into_bytes();
                let extra = rng.next_usize(24);
                let mut rand_bytes = vec![0u8; extra];
                rng.fill_bytes(&mut rand_bytes);
                payload.extend_from_slice(&rand_bytes);
                entry_seq += 1;
                payload
            })
            .collect();

        // Randomly mutate clock: normal tick, backwards jump, far future, or zero-check!
        match rng.next_usize(10) {
            0 => {
                // Clock=0 rejection check (must not poison!).
                let saved = clock.now();
                clock.set(0);
                assert_eq!(
                    store.append_batch(&batch, clock.now()),
                    Err(StoreError::InvalidTimestamp)
                );
                assert!(!store.is_poisoned());
                clock.set(saved);
                clock.tick();
            }
            1 => {
                clock.rewind(rng.gen_range_inclusive(1, 500));
                if clock.now() == 0 {
                    clock.set(1);
                }
            }
            2 => {
                clock.set(u64::MAX - rng.gen_range_inclusive(0, 1000));
            }
            _ => {
                clock.advance(1 + rng.gen_range_inclusive(0, 10));
            }
        }
        if clock.now() < store.last_timestamp() {
            // Going back is refused before any write. The operator then fixes the clock.
            let last = store.last_timestamp();
            assert_eq!(
                store.append_batch(&batch, clock.now()),
                Err(StoreError::TimestampWentBack {
                    last,
                    given: clock.now()
                })
            );
            assert!(!store.is_poisoned());
            clock.set(last);
        }

        // Attach live concurrent-reader observer on early/sampled steps (lightweight check every step!).
        let obs_checks = Rc::new(RefCell::new(0usize));
        attach_live_concurrent_reader(
            &disk,
            Sha256Oracle,
            verifier,
            vkeys.clone(),
            false,
            Rc::clone(&obs_checks),
        );

        // Choose fault scenario for this step (covering all fault classes across seeds!).
        let action = rng.next_usize(10);
        let mut need_reopen = false;
        let mut pending_unacked: Vec<(u64, Vec<u8>)> = Vec::new();

        match action {
            0..=3 => {
                // Clean append (also verify lock contention on 1/4 of clean appends).
                if action == 0 {
                    let second = LogStore::open(
                        disk.clone(),
                        Sha256Oracle,
                        verifier,
                        RecordingSigner::new(base_signer.clone(), history.clone()),
                        ROOT_DIR,
                        ORIGIN.to_vec(),
                        clock.now(),
                    );
                    assert!(matches!(
                        second,
                        Err(StoreError::Fs(FsError::AlreadyLocked(_)))
                    ));
                }
                let receipt = store
                    .append_batch(&batch, clock.now())
                    .expect("clean append");
                assert_eq!(receipt.start_index, start_idx);
                assert_eq!(receipt.end_size, start_idx + batch_len as u64);
                committed_entries.extend(batch);
                trace_digest.push(receipt.end_size ^ 0x1000);
            }
            4..=6 => {
                // Crash after any one of the syscalls this append makes, then crash recovery too.
                let syscalls = {
                    let copy = SimDisk::from_snapshot(&disk.snapshot());
                    let mut dry_run = open_store(&copy, &SignerHistory::new(), clock.now());
                    copy.set_record_syscalls(true);
                    dry_run.append_batch(&batch, clock.now()).expect("dry run");
                    copy.mutating_op_count()
                };
                let crash_op = rng.next_usize(syscalls);
                let signed_before = history.len();
                disk.arm_crash_after_op(crash_op, random_crash_mode(&mut rng));
                let _ = store.append_batch(&batch, clock.now());
                assert!(disk.did_crash());
                crashes.during_append += 1;
                crashes.during_append_after_signing += history.len() - signed_before;
                for (i, e) in batch.into_iter().enumerate() {
                    pending_unacked.push((start_idx + i as u64, e));
                }
                need_reopen = true;
                trace_digest.push((crash_op as u64) ^ 0x2000);
            }
            7 => {
                // Transient I/O fault (ENOSPC / EIO / ShortWrite / EINTR / FsyncEioWithFalseSuccessTrap).
                let fault = match rng.next_usize(5) {
                    0 => InjectedFault::Enospc,
                    1 => InjectedFault::Eio,
                    2 => InjectedFault::ShortWrite,
                    3 => InjectedFault::Eintr,
                    _ => InjectedFault::FsyncEioWithFalseSuccessTrap,
                };
                let target_op = match fault {
                    InjectedFault::ShortWrite => Some(SyscallOp::Write),
                    InjectedFault::FsyncEioWithFalseSuccessTrap => Some(SyscallOp::SyncFile),
                    _ => None,
                };
                let skip = rng.next_usize(6);
                disk.inject_fault(FaultRule {
                    op: target_op,
                    path_contains: None,
                    skip_matches: skip,
                    fault,
                });
                let res = store.append_batch(&batch, clock.now());
                disk.clear_faults();
                match res {
                    Ok(receipt) => {
                        committed_entries.extend(batch);
                        trace_digest.push(receipt.end_size ^ 0x3000);
                    }
                    Err(err) => {
                        assert!(matches!(err, StoreError::Fs(FsError::Io(_))));
                        assert!(store.is_poisoned());
                        assert_eq!(store.tree_size(), start_idx);
                        assert_eq!(
                            store.append_batch(&[b"post-poison"], clock.now()),
                            Err(StoreError::Poisoned)
                        );
                        assert_eq!(disk.false_success_trap_hits(), 0);
                        for (i, e) in batch.into_iter().enumerate() {
                            pending_unacked.push((start_idx + i as u64, e));
                        }
                        need_reopen = true;
                        trace_digest.push(start_idx ^ 0x3500);
                    }
                }
            }
            8 => {
                // Fork PID mismatch -> ForkDetected & permanent poisoning -> restore PID & reopen!
                let orig_pid = disk.pid();
                disk.set_pid(orig_pid + 7);
                let err = store.append_batch(&batch, clock.now());
                assert_eq!(
                    err,
                    Err(StoreError::ForkDetected {
                        expected_pid: orig_pid,
                        actual_pid: orig_pid + 7,
                    })
                );
                assert!(store.is_poisoned());
                disk.set_pid(orig_pid);
                need_reopen = true;
                trace_digest.push(start_idx ^ 0x4000);
            }
            _ => {
                // Bitrot test on an isolated snapshot (must fail-stop without corrupting main disk!).
                if store.tree_size() > 0 {
                    let bitrot_disk = SimDisk::from_snapshot(&disk.snapshot());
                    let cp_len = bitrot_disk
                        .reader_view()
                        .read_file("/log/public/checkpoint", MAX_NOTE_BYTES)
                        .expect("cp")
                        .len();
                    bitrot_disk
                        .flip_bit("/log/public/checkpoint", cp_len - 5, 2)
                        .expect("flip");
                    let bitrot_hist = SignerHistory::new();
                    let open_err = LogStore::open(
                        bitrot_disk,
                        Sha256Oracle,
                        verifier,
                        RecordingSigner::new(base_signer.clone(), bitrot_hist.clone()),
                        ROOT_DIR,
                        ORIGIN.to_vec(),
                        clock.now(),
                    );
                    assert!(open_err.is_err(), "bitrot checkpoint must fail-stop");
                    assert_eq!(bitrot_hist.len(), 0);
                }
                let receipt = store
                    .append_batch(&batch, clock.now())
                    .expect("append after bitrot check");
                committed_entries.extend(batch);
                trace_digest.push(receipt.end_size ^ 0x5000);
            }
        }

        disk.clear_observer();

        if need_reopen {
            drop(store);
            // Inject 0..=2 nested crashes during recovery!
            let nested_crashes = if action == 4 { 2 } else { rng.next_usize(3) };
            for _ in 0..nested_crashes {
                disk.reboot();
                let syscalls = {
                    let copy = SimDisk::from_snapshot(&disk.snapshot());
                    open_store(&copy, &SignerHistory::new(), clock.now());
                    copy.mutating_op_count()
                };
                let signed_before = history.len();
                disk.arm_crash_after_op(rng.next_usize(syscalls), random_crash_mode(&mut rng));
                let _ = LogStore::open(
                    disk.clone(),
                    Sha256Oracle,
                    verifier,
                    RecordingSigner::new(base_signer.clone(), history.clone()),
                    ROOT_DIR,
                    ORIGIN.to_vec(),
                    clock.tick().max(1),
                );
                assert!(disk.did_crash());
                crashes.during_recovery += 1;
                crashes.during_recovery_after_signing += history.len() - signed_before;
            }

            disk.reboot();
            store = LogStore::open(
                disk.clone(),
                Sha256Oracle,
                verifier,
                RecordingSigner::new(base_signer.clone(), history.clone()),
                ROOT_DIR,
                ORIGIN.to_vec(),
                clock.tick().max(1),
            )
            .expect("recovery open");

            // Check signer-history oracle BEFORE promoting rolled-forward unacked entries!
            let acked_pairs: Vec<(u64, Vec<u8>)> = committed_entries
                .iter()
                .enumerate()
                .map(|(i, e)| (i as u64, e.clone()))
                .collect();
            if let Err(msg) = check_signer_history_oracle(
                &disk.reader_view(),
                &Sha256Oracle,
                &verifier,
                PUBLIC_DIR,
                ORIGIN,
                &vkeys,
                &history.records(),
                &acked_pairs,
                &pending_unacked,
            ) {
                panic!(
                    "seed={seed} step={step} action={action} nested={nested_crashes} trace={trace_digest:?} durable={:?} volatile={:?}: {msg}",
                    disk.durable_files().keys().collect::<Vec<_>>(),
                    disk.volatile_files().keys().collect::<Vec<_>>(),
                );
            }

            // Promote any unacked entries that durably rolled forward into `committed_entries`.
            let new_size = store.tree_size();
            if new_size > committed_entries.len() as u64 {
                let all_durable =
                    read_all_entries_from_public(&disk.reader_view(), PUBLIC_DIR, new_size)
                        .expect("read durable entries");
                for entry in all_durable
                    .into_iter()
                    .take(new_size as usize)
                    .skip(committed_entries.len())
                {
                    committed_entries.push(entry);
                }
            }
        }

        // An outside witness must accept every state, including an empty log.
        let vc = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &verifier,
            store.checkpoint_bytes(),
            ORIGIN,
            &vkeys,
        )
        .expect("verify latest checkpoint");
        let proof = if witness.last_tree_size() == 0 {
            Vec::new()
        } else {
            build_consistency_proof_from_tiles(
                &disk.reader_view(),
                &Sha256Oracle,
                PUBLIC_DIR,
                witness.last_tree_size(),
                vc.tree_size(),
                witness.last_root_hash(),
                vc.root_hash(),
            )
            .expect("tile consistency for witness")
        };
        VerifiedTlogCore::witness_advance(&Sha256Oracle, &mut witness, &vc, &proof)
            .expect("witness advance");
    }

    let final_size = store.tree_size();
    let final_root = store.root_hash();
    drop(store);

    // Final full offline audit + full signer-history oracle!
    if final_size > 0 {
        let summary = audit_log_dir(
            &disk.reader_view(),
            &Sha256Oracle,
            &verifier,
            PUBLIC_DIR,
            ORIGIN,
            &vkeys,
        )
        .expect("final audit_log_dir");
        assert_eq!(summary.tree_size, final_size);
        assert_eq!(summary.root_hash, final_root);
    }

    let acked_pairs: Vec<(u64, Vec<u8>)> = committed_entries
        .into_iter()
        .enumerate()
        .map(|(i, e)| (i as u64, e))
        .collect();
    assert_signer_history_oracle(
        &disk.reader_view(),
        &Sha256Oracle,
        &verifier,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &history.records(),
        &acked_pairs,
        &[],
    );

    // Across every crash, recovery and clock jump, signed times never go back. An Ed25519-only log
    // has no time in its checkpoints to compare with after a reopen.
    if vkeys
        .iter()
        .any(|vk| vk.sig_type == SignatureType::MlDsa44CheckpointCosig)
    {
        let times: Vec<u64> = history
            .records()
            .iter()
            .map(|r| r.timestamp_unix_s)
            .collect();
        assert!(times.is_sorted(), "seed={seed}: {times:?}");
    }

    SeedRunOutcome {
        final_size,
        final_root,
        history: history.records(),
        durable_files: disk.durable_files(),
        trace_digest,
        crashes,
    }
}

fn run_randomized_dst_seed(seed: u64) -> SeedRunOutcome {
    let mock = FastMockSigner::new_ed25519_only(ED_KEY_NAME, seed);
    run_randomized_dst_seed_with(seed, mock, FastMockVerifier)
}

fn run_randomized_dst_seed_real_pq(seed: u64) -> SeedRunOutcome {
    let signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, seed);
    run_randomized_dst_seed_with(seed, signer, RealSignatureOracle)
}

#[test]
fn randomized_256_seeds_all_fault_classes_and_determinism() {
    let total_seeds: u64 = std::env::var("TLOG_DST_SEEDS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(256);
    let mut replay_baselines: Vec<(u64, SeedRunOutcome)> = Vec::new();
    let replay_seeds = [0u64, 7, 42, 127, total_seeds.saturating_sub(1)];

    let mut crashes = CrashCounts::default();
    for seed in 0..total_seeds {
        let outcome = run_randomized_dst_seed(seed);
        crashes.during_append += outcome.crashes.during_append;
        crashes.during_append_after_signing += outcome.crashes.during_append_after_signing;
        crashes.during_recovery += outcome.crashes.during_recovery;
        crashes.during_recovery_after_signing += outcome.crashes.during_recovery_after_signing;
        if replay_seeds.contains(&seed) {
            replay_baselines.push((seed, outcome));
        }
    }
    eprintln!("[DST] {total_seeds} seeds: {crashes:?}");
    // The last steps of an append are few, so make sure that random crashes really reach them.
    assert!(crashes.during_append_after_signing * 10 > crashes.during_append);
    assert!(crashes.during_recovery_after_signing * 20 > crashes.during_recovery);

    // Byte-identical seed replay determinism check!
    for (seed, expected) in replay_baselines {
        let replayed = run_randomized_dst_seed(seed);
        assert_eq!(
            replayed, expected,
            "seed {seed} replay was NOT byte-identical!"
        );
    }
}

#[test]
fn randomized_32_seeds_real_mldsa44_hybrid_all_fault_classes() {
    let total_seeds: u64 = std::env::var("TLOG_DST_PQ_SEEDS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(32);
    let mut replay_baselines: Vec<(u64, SeedRunOutcome)> = Vec::new();
    let replay_seeds = [0u64, 15, total_seeds.saturating_sub(1)];

    for seed in 0..total_seeds {
        let outcome = run_randomized_dst_seed_real_pq(seed);
        if replay_seeds.contains(&seed) {
            replay_baselines.push((seed, outcome));
        }
    }

    // Byte-identical PQ seed replay determinism check!
    for (seed, expected) in replay_baselines {
        let replayed = run_randomized_dst_seed_real_pq(seed);
        assert_eq!(
            replayed, expected,
            "real PQ seed {seed} replay was NOT byte-identical!"
        );
    }
}

// ---------------------------------------------------------------------------
// Differential Tile-Proof Test (Sizes 1..=600)
// ---------------------------------------------------------------------------

#[test]
fn differential_tile_proofs_match_raw_rfc9162_prover_1_to_600() {
    // Part A: Dense differential verification across ALL sizes 1..=600 (inclusion + consistency)
    // using FastHasher so all 600 sizes + boundary sweeps execute in < 1s in debug!
    let disk = SimDisk::new(9162);
    let mock = FastMockSigner::new_ed25519_with_hasher(&FastHasher, ED_KEY_NAME, 9162);
    let mut store = LogStore::open(
        disk.clone(),
        FastHasher,
        FastMockVerifier,
        RecordingSigner::new(mock, SignerHistory::new()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_000,
    )
    .expect("open");

    let mut raw_prover = RawMerkleProver::new(FastHasher);
    let mut rng = SeededRng::new(9162_0600);
    let mut roots: Vec<Hash32> = vec![FastHasher.sha256(&[])]; // roots[n] = root at tree_size n
    let reader = disk.reader_view();

    for n in 1..=600usize {
        let entry = format!("diff-rfc9162-leaf-{n}").into_bytes();
        let lh = raw_prover.push_entry(&entry);
        let receipt = store
            .append_batch(&[entry], 1_700_000_000 + n as u64)
            .expect("append single leaf");
        assert_eq!(receipt.end_size, n as u64);

        let raw_root = raw_prover.root(n);
        assert_eq!(
            receipt.root_hash, raw_root,
            "store root mismatch vs raw RFC 9162 MTH at size={n}"
        );
        roots.push(raw_root);

        // Inclusion proofs: exhaustive for n <= 24 and tile boundaries 255/256/257/511/512/513/600,
        // plus targeted boundary + random indices at every single size 1..=600!
        let mut indices: Vec<usize> =
            if n <= 24 || matches!(n, 255 | 256 | 257 | 511 | 512 | 513 | 600) {
                (0..n).collect()
            } else {
                let mut v = vec![0, n - 1, n / 2, rng.next_usize(n)];
                for boundary in [1, 255, 256, 511, 512] {
                    if boundary < n {
                        v.push(boundary);
                    }
                }
                v.sort_unstable();
                v.dedup();
                v
            };

        for idx in indices.drain(..) {
            let tile_proof = build_inclusion_proof_from_tiles(
                &reader,
                &FastHasher,
                PUBLIC_DIR,
                n as u64,
                raw_root,
                idx as u64,
            )
            .unwrap_or_else(|e| panic!("tile inclusion(idx={idx}, n={n}) failed: {e}"));
            let raw_proof = raw_prover.inclusion_proof(n, idx);
            assert_eq!(
                tile_proof, raw_proof,
                "inclusion proof diverged at n={n}, idx={idx}"
            );
            VerifiedTlogCore::verify_inclusion(
                &FastHasher,
                idx as u64,
                n as u64,
                raw_prover.leaf_hash(idx),
                &tile_proof,
                raw_root,
            )
            .expect("verify inclusion");
        }
        let _ = lh;

        // Consistency proofs: exhaustive for n <= 24 and boundaries 255/256/257/512/600,
        // plus targeted + random old_size at every single size 1..=600!
        let old_sizes: Vec<usize> = if n <= 24 || matches!(n, 255 | 256 | 257 | 512 | 600) {
            (1..=n).collect()
        } else {
            let mut v = vec![1, n, (n / 2).max(1), (n - 1).max(1), 1 + rng.next_usize(n)];
            for boundary in [255, 256, 257, 511, 512] {
                if boundary <= n {
                    v.push(boundary);
                }
            }
            v.sort_unstable();
            v.dedup();
            v
        };

        for old_n in old_sizes {
            let tile_cons = build_consistency_proof_from_tiles(
                &reader,
                &FastHasher,
                PUBLIC_DIR,
                old_n as u64,
                n as u64,
                roots[old_n],
                raw_root,
            )
            .unwrap_or_else(|e| panic!("tile consistency(old={old_n}, new={n}) failed: {e}"));
            let raw_cons = raw_prover.consistency_proof(old_n, n);
            assert_eq!(
                tile_cons, raw_cons,
                "consistency proof diverged at old={old_n}, new={n}"
            );
            VerifiedTlogCore::verify_consistency(
                &FastHasher,
                old_n as u64,
                n as u64,
                roots[old_n],
                raw_root,
                &tile_cons,
            )
            .expect("verify consistency");
        }
    }

    // Confirm tile path coordinates for size=600 match full/partial expectations.
    assert!(reader.exists("/log/public/tile/0/000").expect("exists"));
    assert!(reader.exists("/log/public/tile/0/001").expect("exists"));
    assert!(reader
        .exists("/log/public/tile/0/002.p/88")
        .expect("exists"));
    assert!(reader.exists("/log/public/tile/1/000.p/2").expect("exists"));

    // Part B: Cross-check with real FIPS 180-4 Sha256Oracle across key tile boundaries up to 600!
    let sha_disk = SimDisk::new(9163);
    let sha_mock = FastMockSigner::new_ed25519_only(ED_KEY_NAME, 9163);
    let mut sha_store = LogStore::open(
        sha_disk.clone(),
        Sha256Oracle,
        FastMockVerifier,
        RecordingSigner::new(sha_mock, SignerHistory::new()),
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_000,
    )
    .expect("open sha");
    let mut sha_raw = RawMerkleProver::new(Sha256Oracle);
    let mut sha_roots = vec![Sha256Oracle.sha256(&[])];
    let sha_reader = sha_disk.reader_view();
    let sha_steps = [1usize, 1, 1, 13, 239, 1, 1, 255, 1, 87]; // 1, 2, 3, 16, 255, 256, 257, 512, 513, 600
    let mut seq = 0u64;
    for bs in sha_steps {
        let batch: Vec<Vec<u8>> = (0..bs)
            .map(|_| {
                seq += 1;
                let e = format!("sha-leaf-{seq}").into_bytes();
                sha_raw.push_entry(&e);
                e
            })
            .collect();
        let r = sha_store
            .append_batch(&batch, 1_700_000_000 + seq)
            .expect("sha append");
        let n = r.end_size as usize;
        let root = sha_raw.root(n);
        assert_eq!(r.root_hash, root);
        while sha_roots.len() <= n {
            sha_roots.push(sha_raw.root(sha_roots.len()));
        }
        for idx in [0, n / 2, n - 1] {
            let tp = build_inclusion_proof_from_tiles(
                &sha_reader,
                &Sha256Oracle,
                PUBLIC_DIR,
                n as u64,
                root,
                idx as u64,
            )
            .expect("sha incl");
            assert_eq!(tp, sha_raw.inclusion_proof(n, idx));
        }
        for old_n in [1, (n / 2).max(1), n] {
            let tc = build_consistency_proof_from_tiles(
                &sha_reader,
                &Sha256Oracle,
                PUBLIC_DIR,
                old_n as u64,
                n as u64,
                sha_roots[old_n],
                root,
            )
            .expect("sha cons");
            assert_eq!(tc, sha_raw.consistency_proof(old_n, n));
        }
    }

    let _ = TilePath::HashTile {
        level: 0,
        index: 0,
        partial_width: None,
    };
    let _ = TILE_WIDTH;
}

/// Deterministic regression for the real POSIX crash-consistency bug discovered by DST seed 4:
/// Writer 1 dies via `SIGKILL` (`ProcessKill`) immediately after renaming a new entry bundle into
/// `public/tile/entries/` and BEFORE `sync_dir` makes that rename durable. Writer 2 opens the
/// store (seeing the volatile entry bundle in page cache), rolls forward, and signs the new
/// checkpoint. A subsequent `PowerLoss` then drops all unsynced inodes/dentries.
///
/// Without re-writing/syncing uncommitted entry bundles and syncing the ancestor dir chain during
/// `roll_forward_from_entries`, `PowerLoss` would drop the entry bundle and roll the disk back
/// behind the already-signed checkpoint.
#[test]
fn regression_sigkill_after_entry_rename_then_roll_forward_then_power_loss() {
    let base_disk = SimDisk::new(404);
    let signer = RealHybridSigner::from_seed(ED_KEY_NAME, PQ_KEY_NAME, 404);
    let vkeys = signer.required_vkeys().to_vec();
    let base_history = SignerHistory::new();
    let init = make_entries(0, 5);
    let acked: Vec<(u64, Vec<u8>)> = init
        .iter()
        .enumerate()
        .map(|(i, e)| (i as u64, e.clone()))
        .collect();

    {
        let rec = RecordingSigner::new(signer.clone(), base_history.clone());
        let mut store = LogStore::open(
            base_disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_000,
        )
        .expect("open initial store");
        store.append_batch(&init, 1_700_000_001).expect("commit 5");
    }
    let snap = base_disk.snapshot();
    let batch = make_entries(5, 10); // 5 -> 15 (writes public/tile/entries/000.p/15)
    let unacked: Vec<(u64, Vec<u8>)> = batch
        .iter()
        .enumerate()
        .map(|(i, e)| (5 + i as u64, e.clone()))
        .collect();

    // 1. Dry-run to locate the exact `Rename` syscall publishing `000.p/15`.
    let dry_disk = SimDisk::from_snapshot(&snap);
    {
        let rec = RecordingSigner::new(signer.clone(), base_history.fork_independent());
        let mut store = LogStore::open(
            dry_disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        )
        .expect("open dry");
        dry_disk.set_record_syscalls(true);
        store
            .append_batch(&batch, 1_700_000_003)
            .expect("dry append");
    }
    let rename_op_idx = dry_disk
        .syscall_log()
        .iter()
        .position(|ev| ev.op == SyscallOp::Rename && ev.path.contains("/tile/entries/000.p/15"))
        .expect("expected rename publishing entry bundle 000.p/15");

    // 2. Writer 1 dies via `SIGKILL` immediately after the rename (before `sync_dir`).
    let disk = SimDisk::from_snapshot(&snap);
    let history = base_history.fork_independent();
    {
        let rec = RecordingSigner::new(signer.clone(), history.clone());
        let mut store = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_002,
        )
        .expect("open writer 1");
        disk.arm_crash_after_op(rename_op_idx, CrashMode::ProcessKill);
        let _ = store.append_batch(&batch, 1_700_000_003);
        assert!(
            disk.did_crash(),
            "expected ProcessKill right after entry rename"
        );
    }
    disk.reboot();

    // 3. Writer 2 opens, sees volatile 000.p/15 in dcache, rolls forward to 15, and signs checkpoint.
    {
        let rec = RecordingSigner::new(signer.clone(), history.clone());
        let store2 = LogStore::open(
            disk.clone(),
            Sha256Oracle,
            RealSignatureOracle,
            rec,
            ROOT_DIR,
            ORIGIN.to_vec(),
            1_700_000_004,
        )
        .expect("writer 2 roll-forward open");
        assert_eq!(store2.tree_size(), 15);
    }

    // 4. Sudden power loss drops ALL unsynced data/dentries across the disk.
    disk.crash_now(CrashMode::PowerLoss(UnsyncedDataLossMode::DropToDurable));

    // 5. Writer 3 opens after power loss: entry bundle 000.p/15, hash tiles, and checkpoint
    //    must all survive durably with zero rollback or equivocation.
    let rec3 = RecordingSigner::new(signer.clone(), history.clone());
    let store3 = LogStore::open(
        disk.clone(),
        Sha256Oracle,
        RealSignatureOracle,
        rec3,
        ROOT_DIR,
        ORIGIN.to_vec(),
        1_700_000_005,
    )
    .expect("writer 3 open after power loss");
    assert_eq!(store3.tree_size(), 15);

    let reader = disk.reader_view();
    let summary = audit_log_dir(
        &reader,
        &Sha256Oracle,
        &RealSignatureOracle,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
    )
    .expect("full offline audit after SIGKILL -> roll-forward -> PowerLoss");
    assert_eq!(summary.tree_size, 15);
    assert_eq!(summary.root_hash, store3.root_hash());

    let signed_records = history.records();
    assert_signer_history_oracle(
        &reader,
        &Sha256Oracle,
        &RealSignatureOracle,
        PUBLIC_DIR,
        ORIGIN,
        &vkeys,
        &signed_records,
        &acked,
        &unacked,
    );
}
