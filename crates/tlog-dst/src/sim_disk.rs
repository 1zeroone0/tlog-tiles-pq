//! Deterministic crash-consistent filesystem simulator ([`SimDisk`]) implementing [`StoreFs`].
//!
//! Models separate **durable** platter state vs. **volatile** page-cache / dcache state using
//! explicit file and directory inodes, enabling faithful simulation of all 16 DST fault classes:
//! - Syscall-boundary crashes (`Write`, `SyncFile`, `Mkdir`, `Rename`, `RemoveFile`, `SyncDir`)
//! - Process kill (page cache survives, locks released) vs. power loss (unsynced data & dir entries
//!   lost or corrupted)
//! - Unsynced file data loss modes: drop-to-durable, prefix truncation, zero-fill, garbage, and
//!   512-byte sector-granular torn writes
//! - Per-directory unsynced directory entry tracking (`create`, `rename`, `mkdir`, `unlink`)
//! - Short write / `EINTR` transient failures, `ENOSPC` / `EIO` injection on every operation
//! - `fsync` `EIO` followed by Linux-style false-success trap (dirty bit cleared without flushing)
//! - Lying `fsync` probe (assumption-violation testing)
//! - Durable bitrot (1-bit flips) and read `EIO`
//! - Whole-directory and single-file snapshot/reversion
//! - Live concurrent reader observer at every syscall boundary
//! - Exclusive directory lock contention (`AlreadyLocked`) and PID mutation (fork detection)

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use tlog_store::{FsError, StoreFs};

use crate::SeededRng;

/// 512-byte disk sector size for sector-granular torn-write simulation.
pub const SECTOR_SIZE: usize = 512;

type InodeId = u64;

/// Mutating and read syscall boundaries tracked by [`SimDisk`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SyscallOp {
    Write,
    SyncFile,
    Mkdir,
    Rename,
    RemoveFile,
    SyncDir,
    Read,
    Exists,
    ListDir,
}

impl SyscallOp {
    /// Returns `true` for mutating durability-boundary syscalls counted in crash enumeration.
    #[must_use]
    pub const fn is_mutating(self) -> bool {
        matches!(
            self,
            Self::Write
                | Self::SyncFile
                | Self::Mkdir
                | Self::Rename
                | Self::RemoveFile
                | Self::SyncDir
        )
    }
}

/// Recorded mutating syscall event from a [`SimDisk`] trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyscallEvent {
    pub index: usize,
    pub op: SyscallOp,
    pub path: String,
    /// How many directory entries are unsynced right after this call. A power loss here can keep
    /// any subset of them.
    pub unsynced_names: usize,
}

/// How unsynced (dirty) file data behaves upon a simulated power loss.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsyncedDataLossMode {
    /// Revert dirty file inode to its last durable contents (empty if newly created).
    DropToDurable,
    /// Persist a strict prefix truncation of the volatile bytes.
    PrefixTruncation,
    /// Persist zero-filled bytes over unsynced file data.
    ZeroFill,
    /// Persist deterministic PRNG garbage bytes over unsynced file data.
    Garbage,
    /// Persist a 512-byte sector-granular torn mix of old durable and new volatile sectors.
    SectorTornWrite,
}

impl UnsyncedDataLossMode {
    /// All 5 unsynced file data loss modes in deterministic order.
    pub const ALL: [Self; 5] = [
        Self::DropToDurable,
        Self::PrefixTruncation,
        Self::ZeroFill,
        Self::Garbage,
        Self::SectorTornWrite,
    ];
}

/// Crash mode triggered at a syscall boundary or explicitly by the harness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrashMode {
    /// Process dies (`SIGKILL`): volatile page cache & dcache survive, locks are released.
    ProcessKill,
    /// Power loss: unsynced dir entries are lost, unsynced file data suffers `UnsyncedDataLossMode`,
    /// locks are released.
    PowerLoss(UnsyncedDataLossMode),
    /// Power loss that keeps some unsynced directory entries: the `i`-th one survives if bit `i` of
    /// `survivors` is set. POSIX orders nothing that was not synced, so a later rename can reach the
    /// disk when an earlier one did not.
    PowerLossKeepingNames {
        data: UnsyncedDataLossMode,
        survivors: u64,
    },
}

/// Lying-`fsync` assumption-violation mode (Fault Class 8).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LyingFsyncMode {
    /// Honest durable `fsync` semantics.
    Off,
    /// All `sync_file` and `sync_dir` calls report `Ok(())` without persisting to durable storage.
    DropAll,
    /// `sync_file` on non-checkpoint files (e.g. `staging/obj-*.tmp` tiles & bundles) reports
    /// `Ok(())` without persisting file data, while checkpoint and directory syncs still persist
    /// (exposing missing/corrupt tiles referenced by a durable checkpoint!).
    DropNonCheckpointFileSync,
}

/// One-shot fault injected on a matching syscall.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InjectedFault {
    /// Return `FsError::Io("ENOSPC ...")` before completing the operation.
    Enospc,
    /// Return `FsError::Io("EIO ...")` before completing the operation.
    Eio,
    /// Return `FsError::Io("EINTR ...")` transient failure before completing the operation.
    Eintr,
    /// Write only a partial prefix of data to volatile memory, then return `FsError::Io("short write")`.
    ShortWrite,
    /// Fail `sync_file` or `sync_dir` with `EIO` and arm the false-success trap:
    /// a subsequent sync on the same inode reports `Ok(())` while durable storage stays stale!
    FsyncEioWithFalseSuccessTrap,
}

/// Targeted fault rule matched against incoming syscalls.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FaultRule {
    /// If `Some(op)`, only matches that syscall kind; if `None`, matches any mutating syscall.
    pub op: Option<SyscallOp>,
    /// Optional substring filter on the normalized path.
    pub path_contains: Option<String>,
    /// Number of matching syscalls to skip before firing (`0` = fire on next match).
    pub skip_matches: usize,
    /// Fault to inject when matched.
    pub fault: InjectedFault,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FileInode {
    durable_data: Vec<u8>,
    volatile_data: Vec<u8>,
    dirty: bool,
    fsync_eio_trapped: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum DirEntryTarget {
    File(InodeId),
    Dir(InodeId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct DirInode {
    durable_entries: BTreeMap<String, DirEntryTarget>,
    volatile_entries: BTreeMap<String, DirEntryTarget>,
    dirty: bool,
    fsync_eio_trapped: bool,
}

/// Deep snapshot of a [`SimDisk`]'s entire durable + volatile filesystem state (for branching
/// crash enumeration and snapshot-reversion fault tests).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiskSnapshot {
    files: BTreeMap<InodeId, FileInode>,
    dirs: BTreeMap<InodeId, DirInode>,
    next_inode: InodeId,
    pid: u32,
    rng: SeededRng,
}

type ObserverFn = Rc<dyn Fn(&SimDiskReader, SyscallOp, &str)>;

struct SimDiskState {
    files: BTreeMap<InodeId, FileInode>,
    dirs: BTreeMap<InodeId, DirInode>,
    next_inode: InodeId,
    /// Active exclusive directory locks: normalized dir path -> unique lock token.
    locked_dirs: BTreeMap<String, u64>,
    next_lock_token: u64,
    pid: u32,
    rng: SeededRng,

    // Crash & syscall instrumentation
    mutating_op_count: usize,
    record_syscalls: bool,
    syscall_log: Vec<SyscallEvent>,
    crash_trigger: Option<(usize, CrashMode)>,
    crashed: bool,
    last_crash_event: Option<SyscallEvent>,

    // Fault injection
    fault_queue: VecDeque<FaultRule>,
    lying_fsync: LyingFsyncMode,
    false_success_trap_hits: usize,
    observer: Option<ObserverFn>,
}

impl SimDiskState {
    fn new(seed: u64) -> Self {
        let mut dirs = BTreeMap::new();
        dirs.insert(
            0,
            DirInode {
                durable_entries: BTreeMap::new(),
                volatile_entries: BTreeMap::new(),
                dirty: false,
                fsync_eio_trapped: false,
            },
        );
        Self {
            files: BTreeMap::new(),
            dirs,
            next_inode: 1,
            locked_dirs: BTreeMap::new(),
            next_lock_token: 1,
            pid: 1000,
            rng: SeededRng::new(seed ^ 0x51a7_d15c_cafe_beef),
            mutating_op_count: 0,
            record_syscalls: false,
            syscall_log: Vec::new(),
            crash_trigger: None,
            crashed: false,
            last_crash_event: None,
            fault_queue: VecDeque::new(),
            lying_fsync: LyingFsyncMode::Off,
            false_success_trap_hits: 0,
            observer: None,
        }
    }

    fn from_snapshot(snap: &DiskSnapshot) -> Self {
        Self {
            files: snap.files.clone(),
            dirs: snap.dirs.clone(),
            next_inode: snap.next_inode,
            locked_dirs: BTreeMap::new(),
            next_lock_token: 1,
            pid: snap.pid,
            rng: snap.rng.clone(),
            mutating_op_count: 0,
            record_syscalls: false,
            syscall_log: Vec::new(),
            crash_trigger: None,
            crashed: false,
            last_crash_event: None,
            fault_queue: VecDeque::new(),
            lying_fsync: LyingFsyncMode::Off,
            false_success_trap_hits: 0,
            observer: None,
        }
    }

    fn take_snapshot(&self) -> DiskSnapshot {
        DiskSnapshot {
            files: self.files.clone(),
            dirs: self.dirs.clone(),
            next_inode: self.next_inode,
            pid: self.pid,
            rng: self.rng.clone(),
        }
    }

    fn alloc_inode(&mut self) -> InodeId {
        let id = self.next_inode;
        self.next_inode += 1;
        id
    }

    fn resolve_volatile(&self, norm_path: &str) -> Option<DirEntryTarget> {
        if norm_path == "/" {
            return Some(DirEntryTarget::Dir(0));
        }
        let stripped = norm_path.strip_prefix('/')?;
        let mut cur = DirEntryTarget::Dir(0);
        for comp in stripped.split('/') {
            match cur {
                DirEntryTarget::Dir(dir_ino) => {
                    let dir = self.dirs.get(&dir_ino)?;
                    cur = dir.volatile_entries.get(comp)?.clone();
                }
                DirEntryTarget::File(_) => return None,
            }
        }
        Some(cur)
    }

    fn resolve_volatile_dir(&self, norm_path: &str) -> Result<InodeId, FsError> {
        match self.resolve_volatile(norm_path) {
            Some(DirEntryTarget::Dir(ino)) => Ok(ino),
            Some(DirEntryTarget::File(_)) => Err(FsError::Io(format!(
                "path '{norm_path}' is a file, expected directory"
            ))),
            None => Err(FsError::NotFound(norm_path.to_string())),
        }
    }

    fn resolve_volatile_file(&self, norm_path: &str) -> Result<InodeId, FsError> {
        match self.resolve_volatile(norm_path) {
            Some(DirEntryTarget::File(ino)) => Ok(ino),
            Some(DirEntryTarget::Dir(_)) => Err(FsError::Io(format!(
                "path '{norm_path}' is a directory, expected file"
            ))),
            None => Err(FsError::NotFound(norm_path.to_string())),
        }
    }

    /// Ensure `norm_dir` and all ancestors exist durably (used by `lock_dir_exclusive` to prepare
    /// the root log mountpoint).
    fn ensure_dir_durable_mount(&mut self, norm_dir: &str) -> Result<(), FsError> {
        if norm_dir == "/" {
            return Ok(());
        }
        let stripped = norm_dir
            .strip_prefix('/')
            .ok_or_else(|| FsError::InvalidPath(format!("path must be absolute: '{norm_dir}'")))?;
        let mut cur_ino: InodeId = 0;
        for comp in stripped.split('/') {
            let existing = self
                .dirs
                .get(&cur_ino)
                .and_then(|d| d.volatile_entries.get(comp).cloned());
            match existing {
                Some(DirEntryTarget::Dir(child_ino)) => {
                    // Ensure durable entry exists too.
                    if let Some(d) = self.dirs.get_mut(&cur_ino) {
                        d.durable_entries
                            .insert(comp.to_string(), DirEntryTarget::Dir(child_ino));
                    }
                    cur_ino = child_ino;
                }
                Some(DirEntryTarget::File(_)) => {
                    return Err(FsError::Io(format!(
                        "cannot create directory '{norm_dir}': component '{comp}' is a file"
                    )));
                }
                None => {
                    let child_ino = self.alloc_inode();
                    self.dirs.insert(
                        child_ino,
                        DirInode {
                            durable_entries: BTreeMap::new(),
                            volatile_entries: BTreeMap::new(),
                            dirty: false,
                            fsync_eio_trapped: false,
                        },
                    );
                    if let Some(d) = self.dirs.get_mut(&cur_ino) {
                        d.volatile_entries
                            .insert(comp.to_string(), DirEntryTarget::Dir(child_ino));
                        d.durable_entries
                            .insert(comp.to_string(), DirEntryTarget::Dir(child_ino));
                    }
                    cur_ino = child_ino;
                }
            }
        }
        Ok(())
    }

    fn take_matching_fault(&mut self, op: SyscallOp, path: &str) -> Option<InjectedFault> {
        let len = self.fault_queue.len();
        for idx in 0..len {
            let rule = &mut self.fault_queue[idx];
            let op_ok = match rule.op {
                Some(target) => target == op,
                None => op.is_mutating(),
            };
            let path_ok = match &rule.path_contains {
                Some(needle) => path.contains(needle.as_str()),
                None => true,
            };
            if op_ok && path_ok {
                if rule.skip_matches > 0 {
                    rule.skip_matches -= 1;
                    return None;
                }
                let matched = self.fault_queue.remove(idx)?;
                return Some(matched.fault);
            }
        }
        None
    }

    /// Every directory entry that differs from its durable state, in a fixed order.
    fn unsynced_names(&self) -> Vec<(InodeId, String)> {
        let mut out = Vec::new();
        for (&ino, dir) in self.dirs.iter().filter(|(_, dir)| dir.dirty) {
            let names: BTreeSet<&String> = dir
                .durable_entries
                .keys()
                .chain(dir.volatile_entries.keys())
                .collect();
            for name in names {
                if dir.durable_entries.get(name) != dir.volatile_entries.get(name) {
                    out.push((ino, name.clone()));
                }
            }
        }
        out
    }

    fn apply_crash(&mut self, mode: CrashMode) {
        // Locks are always released when the process terminates or power fails.
        self.locked_dirs.clear();
        let (loss_mode, survivors) = match mode {
            // The page cache and dcache belong to the kernel, so they outlive the process.
            CrashMode::ProcessKill => return,
            CrashMode::PowerLoss(data) => (data, 0),
            CrashMode::PowerLossKeepingNames { data, survivors } => (data, survivors),
        };

        // 1. Keep the chosen unsynced directory entries. Every other change to a directory is lost.
        for (i, (ino, name)) in self.unsynced_names().into_iter().enumerate() {
            if i < 64 && survivors >> i & 1 == 1 {
                let dir = self.dirs.get_mut(&ino).expect("listed above");
                match dir.volatile_entries.get(&name).cloned() {
                    Some(target) => dir.durable_entries.insert(name, target),
                    None => dir.durable_entries.remove(&name),
                };
            }
        }
        for dir in self.dirs.values_mut() {
            dir.volatile_entries = dir.durable_entries.clone();
            dir.dirty = false;
            dir.fsync_eio_trapped = false;
        }

        // 2. Collect all inodes reachable from durable root (inode 0).
        let mut reachable_dirs = BTreeSet::new();
        let mut reachable_files = BTreeSet::new();
        let mut stack = vec![0u64];
        while let Some(dir_ino) = stack.pop() {
            if !reachable_dirs.insert(dir_ino) {
                continue;
            }
            if let Some(dir) = self.dirs.get(&dir_ino) {
                for target in dir.durable_entries.values() {
                    match *target {
                        DirEntryTarget::Dir(c) => stack.push(c),
                        DirEntryTarget::File(f) => {
                            reachable_files.insert(f);
                        }
                    }
                }
            }
        }

        // 3. Garbage-collect unreachable inodes (orphaned temp files / unsynced dirs).
        self.dirs.retain(|id, _| reachable_dirs.contains(id));
        self.files.retain(|id, _| reachable_files.contains(id));

        // 4. Apply unsynced file data loss mode to every dirty reachable file inode.
        let mut rng = self.rng.clone();
        for file in self.files.values_mut() {
            file.fsync_eio_trapped = false;
            if file.dirty {
                let damaged = apply_unsynced_file_loss(
                    &file.durable_data,
                    &file.volatile_data,
                    loss_mode,
                    &mut rng,
                );
                file.durable_data = damaged.clone();
                file.volatile_data = damaged;
                file.dirty = false;
            } else {
                file.volatile_data = file.durable_data.clone();
            }
        }
        self.rng = rng;
    }

    fn collect_durable_files(&self) -> BTreeMap<String, Vec<u8>> {
        let mut out = BTreeMap::new();
        self.walk_durable(0, "", &mut out);
        out
    }

    fn walk_durable(&self, dir_ino: InodeId, prefix: &str, out: &mut BTreeMap<String, Vec<u8>>) {
        let Some(dir) = self.dirs.get(&dir_ino) else {
            return;
        };
        for (name, target) in &dir.durable_entries {
            let full = if prefix.is_empty() {
                format!("/{name}")
            } else {
                format!("{prefix}/{name}")
            };
            match *target {
                DirEntryTarget::Dir(child) => self.walk_durable(child, &full, out),
                DirEntryTarget::File(f) => {
                    if let Some(inode) = self.files.get(&f) {
                        out.insert(full, inode.durable_data.clone());
                    }
                }
            }
        }
    }

    fn collect_volatile_files(&self) -> BTreeMap<String, Vec<u8>> {
        let mut out = BTreeMap::new();
        self.walk_volatile(0, "", &mut out);
        out
    }

    fn walk_volatile(&self, dir_ino: InodeId, prefix: &str, out: &mut BTreeMap<String, Vec<u8>>) {
        let Some(dir) = self.dirs.get(&dir_ino) else {
            return;
        };
        for (name, target) in &dir.volatile_entries {
            let full = if prefix.is_empty() {
                format!("/{name}")
            } else {
                format!("{prefix}/{name}")
            };
            match *target {
                DirEntryTarget::Dir(child) => self.walk_volatile(child, &full, out),
                DirEntryTarget::File(f) => {
                    if let Some(inode) = self.files.get(&f) {
                        out.insert(full, inode.volatile_data.clone());
                    }
                }
            }
        }
    }
}

fn apply_unsynced_file_loss(
    durable: &[u8],
    volatile: &[u8],
    mode: UnsyncedDataLossMode,
    rng: &mut SeededRng,
) -> Vec<u8> {
    match mode {
        UnsyncedDataLossMode::DropToDurable => durable.to_vec(),
        UnsyncedDataLossMode::PrefixTruncation => {
            if volatile.is_empty() {
                return Vec::new();
            }
            // Strictly shorter prefix than `volatile` (at least 1 byte truncated).
            let cut = if volatile.len() == 1 {
                0
            } else {
                rng.next_usize(volatile.len())
            };
            volatile[..cut].to_vec()
        }
        UnsyncedDataLossMode::ZeroFill => {
            if volatile.is_empty() {
                return Vec::new();
            }
            let mut out = volatile.to_vec();
            // Zero at least the tail (or entire file) so data is guaranteed corrupted unless already all-zero.
            let start = rng.next_usize((out.len() / 2).max(1));
            for b in &mut out[start..] {
                *b = 0;
            }
            // If `out` happened to still equal `volatile` (e.g. tail was already zero), zero from byte 0.
            if out == volatile {
                out.fill(0);
            }
            out
        }
        UnsyncedDataLossMode::Garbage => {
            if volatile.is_empty() {
                return vec![0xA5];
            }
            let mut out = vec![0u8; volatile.len()];
            rng.fill_bytes(&mut out);
            if out == volatile {
                out[0] ^= 0xFF;
            }
            out
        }
        UnsyncedDataLossMode::SectorTornWrite => {
            let max_len = durable.len().max(volatile.len());
            if max_len == 0 {
                return Vec::new();
            }
            let num_sectors = max_len.div_ceil(SECTOR_SIZE);
            if num_sectors == 1 {
                // Sub-sector tear: keep first half from volatile, rest from durable/zeros.
                let split = (volatile.len() / 2).min(volatile.len());
                let mut out = Vec::with_capacity(volatile.len());
                out.extend_from_slice(&volatile[..split]);
                for i in split..volatile.len() {
                    out.push(durable.get(i).copied().unwrap_or(0));
                }
                if out == volatile && !out.is_empty() {
                    out.truncate(split);
                }
                return out;
            }

            // Multi-sector file (> 512B): pick a non-trivial subset of 512B sectors from `volatile`
            // and the remaining sectors from `durable` (or zeros if extending).
            let mut out = Vec::with_capacity(volatile.len());
            let keep_sector = rng.next_usize(num_sectors);
            let drop_sector = (keep_sector + 1) % num_sectors;
            for s in 0..num_sectors {
                let lo = s * SECTOR_SIZE;
                let hi = ((s + 1) * SECTOR_SIZE).min(volatile.len());
                if lo >= hi {
                    break;
                }
                let take_new = if s == keep_sector {
                    true
                } else if s == drop_sector {
                    false
                } else {
                    rng.next_u64() & 1 == 1
                };
                if take_new {
                    out.extend_from_slice(&volatile[lo..hi]);
                } else {
                    for i in lo..hi {
                        out.push(durable.get(i).copied().unwrap_or(0));
                    }
                }
            }
            if out == volatile {
                // Guarantee the torn sector differs from a clean write.
                let lo = drop_sector * SECTOR_SIZE;
                if lo < out.len() {
                    out[lo] ^= 0xFF;
                }
            }
            out
        }
    }
}

/// Exclusive directory lock guard returned by [`SimDisk::lock_dir_exclusive`].
pub struct SimDirLock {
    state: Rc<RefCell<SimDiskState>>,
    dir: String,
    token: u64,
}

impl std::fmt::Debug for SimDirLock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SimDirLock")
            .field("dir", &self.dir)
            .field("token", &self.token)
            .finish()
    }
}

impl Drop for SimDirLock {
    fn drop(&mut self) {
        let mut st = self.state.borrow_mut();
        if st.locked_dirs.get(&self.dir).copied() == Some(self.token) {
            st.locked_dirs.remove(&self.dir);
        }
    }
}

/// Read-only concurrent observer view of a [`SimDisk`]'s live volatile state.
///
/// Bypasses fault injection and crash rejection so concurrent readers and auditors can inspect
/// `public/` at any syscall boundary without disturbing fault counters.
#[derive(Clone)]
pub struct SimDiskReader {
    state: Rc<RefCell<SimDiskState>>,
}

impl SimDiskReader {
    /// Returns a sorted map of all volatile files currently visible under `prefix` (e.g. `"/log/public"`).
    #[must_use]
    pub fn list_all_files_under(&self, prefix: &str) -> BTreeMap<String, Vec<u8>> {
        let norm = normalize_path(prefix).unwrap_or_else(|_| prefix.to_string());
        let slash_prefix = if norm == "/" {
            "/".to_string()
        } else {
            format!("{norm}/")
        };
        self.state
            .borrow()
            .collect_volatile_files()
            .into_iter()
            .filter(|(k, _)| k.starts_with(&slash_prefix))
            .collect()
    }
}

impl StoreFs for SimDiskReader {
    type DirLock = ();

    fn lock_dir_exclusive(&mut self, _dir: &str) -> Result<Self::DirLock, FsError> {
        Err(FsError::PermissionDenied(
            "SimDiskReader is read-only".to_string(),
        ))
    }

    fn current_pid(&self) -> u32 {
        self.state.borrow().pid
    }

    fn exists(&self, path: &str) -> Result<bool, FsError> {
        let norm = normalize_path(path)?;
        Ok(self.state.borrow().resolve_volatile(&norm).is_some())
    }

    fn read_file(&self, path: &str, max_len: usize) -> Result<Vec<u8>, FsError> {
        let norm = normalize_path(path)?;
        let st = self.state.borrow();
        let ino = st.resolve_volatile_file(&norm)?;
        let file = st.files.get(&ino).ok_or(FsError::NotFound(norm))?;
        copy_within_limit(&file.volatile_data, max_len, path)
    }

    fn write_file_and_sync(&mut self, _path: &str, _data: &[u8]) -> Result<(), FsError> {
        Err(FsError::PermissionDenied(
            "SimDiskReader is read-only".to_string(),
        ))
    }

    fn mkdir_all_and_sync_new(
        &mut self,
        _root: &str,
        _rel_dir: &str,
    ) -> Result<Vec<String>, FsError> {
        Err(FsError::PermissionDenied(
            "SimDiskReader is read-only".to_string(),
        ))
    }

    fn rename(&mut self, _from: &str, _to: &str) -> Result<(), FsError> {
        Err(FsError::PermissionDenied(
            "SimDiskReader is read-only".to_string(),
        ))
    }

    fn remove_file(&mut self, _path: &str) -> Result<(), FsError> {
        Err(FsError::PermissionDenied(
            "SimDiskReader is read-only".to_string(),
        ))
    }

    fn sync_dir(&mut self, _dir: &str) -> Result<(), FsError> {
        Err(FsError::PermissionDenied(
            "SimDiskReader is read-only".to_string(),
        ))
    }

    fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError> {
        let norm = normalize_path(dir)?;
        let st = self.state.borrow();
        let ino = st.resolve_volatile_dir(&norm)?;
        let d = st.dirs.get(&ino).ok_or(FsError::NotFound(norm))?;
        Ok(d.volatile_entries.keys().cloned().collect())
    }
}

/// Deterministic crash-consistent filesystem simulator implementing [`StoreFs`].
#[derive(Clone)]
pub struct SimDisk {
    state: Rc<RefCell<SimDiskState>>,
}

impl SimDisk {
    /// Creates a new empty `SimDisk` seeded deterministically for torn-write / garbage simulation.
    #[must_use]
    pub fn new(seed: u64) -> Self {
        Self {
            state: Rc::new(RefCell::new(SimDiskState::new(seed))),
        }
    }

    /// Creates an independent [`SimDisk`] initialized from a previously captured [`DiskSnapshot`].
    #[must_use]
    pub fn from_snapshot(snap: &DiskSnapshot) -> Self {
        Self {
            state: Rc::new(RefCell::new(SimDiskState::from_snapshot(snap))),
        }
    }

    /// Captures a deep snapshot of all durable and volatile state (for exhaustive crash branching
    /// and whole-directory snapshot-reversion tests).
    #[must_use]
    pub fn snapshot(&self) -> DiskSnapshot {
        self.state.borrow().take_snapshot()
    }

    /// Restores the entire filesystem to a previously captured [`DiskSnapshot`] (whole-dir reversion).
    pub fn restore_snapshot(&self, snap: &DiskSnapshot) {
        let mut st = self.state.borrow_mut();
        st.files = snap.files.clone();
        st.dirs = snap.dirs.clone();
        st.next_inode = snap.next_inode;
        st.locked_dirs.clear();
        st.crashed = false;
        st.crash_trigger = None;
        st.fault_queue.clear();
    }

    /// Returns a read-only concurrent observer view of live volatile state.
    #[must_use]
    pub fn reader_view(&self) -> SimDiskReader {
        SimDiskReader {
            state: Rc::clone(&self.state),
        }
    }

    /// Sets the simulated process ID (for fork-detection tests).
    pub fn set_pid(&self, pid: u32) {
        self.state.borrow_mut().pid = pid;
    }

    /// Returns the simulated process ID.
    #[must_use]
    pub fn pid(&self) -> u32 {
        self.state.borrow().pid
    }

    /// Enables or disables recording of all mutating syscall events.
    pub fn set_record_syscalls(&self, enabled: bool) {
        let mut st = self.state.borrow_mut();
        st.record_syscalls = enabled;
        if enabled {
            st.syscall_log.clear();
            st.mutating_op_count = 0;
        }
    }

    /// Returns a copy of all recorded mutating syscall events.
    #[must_use]
    pub fn syscall_log(&self) -> Vec<SyscallEvent> {
        self.state.borrow().syscall_log.clone()
    }

    /// Returns the number of mutating syscalls executed since creation or last reset/reboot.
    #[must_use]
    pub fn mutating_op_count(&self) -> usize {
        self.state.borrow().mutating_op_count
    }

    /// Arms a crash to fire immediately after the `target_op_index`-th mutating syscall (0-based).
    pub fn arm_crash_after_op(&self, target_op_index: usize, mode: CrashMode) {
        let mut st = self.state.borrow_mut();
        st.mutating_op_count = 0;
        st.crash_trigger = Some((target_op_index, mode));
        st.crashed = false;
        st.last_crash_event = None;
    }

    /// Disarms any pending crash trigger.
    pub fn clear_crash_trigger(&self) {
        self.state.borrow_mut().crash_trigger = None;
    }

    /// Returns `true` if a crash trigger fired.
    #[must_use]
    pub fn did_crash(&self) -> bool {
        self.state.borrow().crashed
    }

    /// Returns the syscall event at which the last crash triggered, if any.
    #[must_use]
    pub fn last_crash_event(&self) -> Option<SyscallEvent> {
        self.state.borrow().last_crash_event.clone()
    }

    /// Explicitly triggers a crash (`ProcessKill` or `PowerLoss`) right now and reboots cleanly.
    pub fn crash_now(&self, mode: CrashMode) {
        let mut st = self.state.borrow_mut();
        st.apply_crash(mode);
        st.crashed = false;
        st.crash_trigger = None;
        st.mutating_op_count = 0;
    }

    /// Reboots a crashed disk so a new `LogStore::open` recovery process can run.
    pub fn reboot(&self) {
        let mut st = self.state.borrow_mut();
        st.crashed = false;
        st.crash_trigger = None;
        st.mutating_op_count = 0;
        st.locked_dirs.clear();
    }

    /// Pushes a targeted one-shot fault rule onto the injection queue.
    pub fn inject_fault(&self, rule: FaultRule) {
        self.state.borrow_mut().fault_queue.push_back(rule);
    }

    /// Clears all pending injected fault rules.
    pub fn clear_faults(&self) {
        self.state.borrow_mut().fault_queue.clear();
    }

    /// Configures lying-`fsync` assumption-violation mode (Fault Class 8).
    pub fn set_lying_fsync(&self, mode: LyingFsyncMode) {
        self.state.borrow_mut().lying_fsync = mode;
    }

    /// Returns how many times a caller retried `fsync` after `EIO` and hit the false-success trap.
    #[must_use]
    pub fn false_success_trap_hits(&self) -> usize {
        self.state.borrow().false_success_trap_hits
    }

    /// Registers a live concurrent-reader observer called after every mutating syscall.
    pub fn set_observer<F>(&self, observer: F)
    where
        F: Fn(&SimDiskReader, SyscallOp, &str) + 'static,
    {
        self.state.borrow_mut().observer = Some(Rc::new(observer));
    }

    /// Removes any registered concurrent-reader observer.
    pub fn clear_observer(&self) {
        self.state.borrow_mut().observer = None;
    }

    /// Flips a single bit in both durable and volatile contents of `path` (Fault Class 10: bitrot).
    pub fn flip_bit(&self, path: &str, byte_idx: usize, bit_idx: u8) -> Result<(), FsError> {
        let norm = normalize_path(path)?;
        let mut st = self.state.borrow_mut();
        let ino = st.resolve_volatile_file(&norm)?;
        let file = st
            .files
            .get_mut(&ino)
            .ok_or_else(|| FsError::NotFound(norm.clone()))?;
        let mask = 1u8 << (bit_idx & 7);
        if byte_idx >= file.durable_data.len() || byte_idx >= file.volatile_data.len() {
            return Err(FsError::Io(format!(
                "flip_bit index {byte_idx} out of bounds for '{norm}'"
            )));
        }
        file.durable_data[byte_idx] ^= mask;
        file.volatile_data[byte_idx] ^= mask;
        Ok(())
    }

    /// Overwrites a single file's durable & volatile bytes directly (Fault Class 11: single-file
    /// snapshot reversion).
    pub fn overwrite_durable_file(&self, path: &str, data: Vec<u8>) -> Result<(), FsError> {
        let norm = normalize_path(path)?;
        let mut st = self.state.borrow_mut();
        let ino = st.resolve_volatile_file(&norm)?;
        let file = st.files.get_mut(&ino).ok_or(FsError::NotFound(norm))?;
        file.durable_data = data.clone();
        file.volatile_data = data;
        file.dirty = false;
        Ok(())
    }

    /// Returns a deterministic sorted map of all durable files on platter (for replay determinism
    /// comparisons).
    #[must_use]
    pub fn durable_files(&self) -> BTreeMap<String, Vec<u8>> {
        self.state.borrow().collect_durable_files()
    }

    /// Returns a deterministic sorted map of all volatile files currently visible.
    #[must_use]
    pub fn volatile_files(&self) -> BTreeMap<String, Vec<u8>> {
        self.state.borrow().collect_volatile_files()
    }

    // -----------------------------------------------------------------------
    // Low-level POSIX primitives (used both by StoreFs impl and planted-bug foils)
    // -----------------------------------------------------------------------

    /// Writes `data` to `path` in volatile page cache WITHOUT calling `sync_file`.
    pub fn write_file_unsynced(&mut self, path: &str, data: &[u8]) -> Result<(), FsError> {
        let norm = normalize_path(path)?;
        {
            let mut st = self.state.borrow_mut();
            if st.crashed {
                return Err(FsError::Io("disk crashed".to_string()));
            }
            if let Some(fault) = st.take_matching_fault(SyscallOp::Write, &norm) {
                match fault {
                    InjectedFault::Enospc => {
                        return Err(FsError::Io(format!("ENOSPC on write '{norm}'")));
                    }
                    InjectedFault::Eio => {
                        return Err(FsError::Io(format!("EIO on write '{norm}'")));
                    }
                    InjectedFault::Eintr => {
                        return Err(FsError::Io(format!("EINTR on write '{norm}'")));
                    }
                    InjectedFault::ShortWrite => {
                        let cut = if data.len() <= 1 { 0 } else { data.len() / 2 };
                        write_volatile_bytes(&mut st, &norm, &data[..cut])?;
                        return Err(FsError::Io(format!("short write on '{norm}'")));
                    }
                    InjectedFault::FsyncEioWithFalseSuccessTrap => {
                        return Err(FsError::Io(format!("EIO on write '{norm}'")));
                    }
                }
            }
            write_volatile_bytes(&mut st, &norm, data)?;
        }
        self.after_mutating_syscall(SyscallOp::Write, &norm)
    }

    /// Flushes the file inode at `path` from volatile page cache to durable platter.
    pub fn sync_file(&mut self, path: &str) -> Result<(), FsError> {
        let norm = normalize_path(path)?;
        {
            let mut st = self.state.borrow_mut();
            if st.crashed {
                return Err(FsError::Io("disk crashed".to_string()));
            }
            let ino = st.resolve_volatile_file(&norm)?;
            if let Some(fault) = st.take_matching_fault(SyscallOp::SyncFile, &norm) {
                match fault {
                    InjectedFault::FsyncEioWithFalseSuccessTrap => {
                        if let Some(file) = st.files.get_mut(&ino) {
                            file.fsync_eio_trapped = true;
                        }
                        return Err(FsError::Io(format!("EIO on fsync '{norm}'")));
                    }
                    InjectedFault::Enospc => {
                        return Err(FsError::Io(format!("ENOSPC on fsync '{norm}'")));
                    }
                    InjectedFault::Eio => {
                        return Err(FsError::Io(format!("EIO on fsync '{norm}'")));
                    }
                    InjectedFault::Eintr => {
                        return Err(FsError::Io(format!("EINTR on fsync '{norm}'")));
                    }
                    InjectedFault::ShortWrite => {
                        return Err(FsError::Io(format!("short write on fsync '{norm}'")));
                    }
                }
            }

            let lying = match st.lying_fsync {
                LyingFsyncMode::Off => false,
                LyingFsyncMode::DropAll => true,
                LyingFsyncMode::DropNonCheckpointFileSync => {
                    !norm.ends_with("checkpoint.tmp") && !norm.ends_with("/checkpoint")
                }
            };

            let trap_hit = {
                let file = st
                    .files
                    .get_mut(&ino)
                    .ok_or_else(|| FsError::NotFound(norm.clone()))?;
                if file.fsync_eio_trapped {
                    // False-success trap: clear dirty bit and trap flag WITHOUT updating durable_data!
                    file.fsync_eio_trapped = false;
                    file.dirty = false;
                    true
                } else {
                    if !lying {
                        file.durable_data = file.volatile_data.clone();
                        file.dirty = false;
                    }
                    false
                }
            };
            if trap_hit {
                st.false_success_trap_hits += 1;
            }
        }
        self.after_mutating_syscall(SyscallOp::SyncFile, &norm)
    }

    /// Creates a single directory in volatile dcache WITHOUT calling `sync_dir`.
    pub fn mkdir_unsynced(&mut self, dir_path: &str) -> Result<(), FsError> {
        let norm = normalize_path(dir_path)?;
        {
            let mut st = self.state.borrow_mut();
            if st.crashed {
                return Err(FsError::Io("disk crashed".to_string()));
            }
            if let Some(fault) = st.take_matching_fault(SyscallOp::Mkdir, &norm) {
                return Err(fault_to_err(fault, "mkdir", &norm));
            }
            let (parent_path, name) = split_parent_name(&norm)?;
            let parent_ino = st.resolve_volatile_dir(parent_path)?;
            let already = st
                .dirs
                .get(&parent_ino)
                .and_then(|d| d.volatile_entries.get(name))
                .is_some();
            if already {
                return Ok(());
            }
            let new_ino = st.alloc_inode();
            st.dirs.insert(
                new_ino,
                DirInode {
                    durable_entries: BTreeMap::new(),
                    volatile_entries: BTreeMap::new(),
                    dirty: true,
                    fsync_eio_trapped: false,
                },
            );
            if let Some(parent) = st.dirs.get_mut(&parent_ino) {
                parent
                    .volatile_entries
                    .insert(name.to_string(), DirEntryTarget::Dir(new_ino));
                parent.dirty = true;
            }
        }
        self.after_mutating_syscall(SyscallOp::Mkdir, &norm)
    }

    /// Creates all missing directories along `rel_dir` under `root` WITHOUT syncing them.
    pub fn mkdir_all_unsynced(
        &mut self,
        root: &str,
        rel_dir: &str,
    ) -> Result<Vec<String>, FsError> {
        let root_norm = normalize_path(root)?;
        if rel_dir.is_empty() {
            return Ok(Vec::new());
        }
        if rel_dir.starts_with('/') {
            return Err(FsError::InvalidPath(format!(
                "rel_dir must be relative: '{rel_dir}'"
            )));
        }
        let mut cur = root_norm;
        let mut to_sync = Vec::new();
        for comp in rel_dir.split('/') {
            if comp.is_empty() || comp == "." || comp == ".." {
                return Err(FsError::InvalidPath(format!(
                    "disallowed component in rel_dir: '{rel_dir}'"
                )));
            }
            let parent = cur.clone();
            let next = if cur == "/" {
                format!("/{comp}")
            } else {
                format!("{cur}/{comp}")
            };
            let next_exists = self.state.borrow().resolve_volatile(&next).is_some();
            if !next_exists {
                self.mkdir_unsynced(&next)?;
                if !to_sync.iter().any(|d| d == &parent) {
                    to_sync.push(parent);
                }
                to_sync.push(next.clone());
            }
            cur = next;
        }
        Ok(to_sync)
    }

    fn after_mutating_syscall(&self, op: SyscallOp, path: &str) -> Result<(), FsError> {
        let (observer, trigger) = {
            let mut st = self.state.borrow_mut();
            let idx = st.mutating_op_count;
            st.mutating_op_count += 1;
            let ev = SyscallEvent {
                index: idx,
                op,
                path: path.to_string(),
                unsynced_names: st.unsynced_names().len(),
            };
            if st.record_syscalls {
                st.syscall_log.push(ev.clone());
            }
            let obs = st.observer.clone();
            let trig = match st.crash_trigger {
                Some((target, mode)) if target == idx => Some((mode, ev)),
                _ => None,
            };
            (obs, trig)
        };

        // Call live concurrent reader observer with RefCell borrow released!
        if let Some(obs) = observer {
            let reader = self.reader_view();
            obs(&reader, op, path);
        }

        if let Some((mode, ev)) = trigger {
            let mut st = self.state.borrow_mut();
            st.apply_crash(mode);
            st.crashed = true;
            st.last_crash_event = Some(ev);
            return Err(FsError::Io(format!("SIM_CRASH after {op:?} on '{path}'")));
        }

        Ok(())
    }
}

fn write_volatile_bytes(st: &mut SimDiskState, norm: &str, data: &[u8]) -> Result<(), FsError> {
    let (parent_path, name) = split_parent_name(norm)?;
    let parent_ino = st.resolve_volatile_dir(parent_path)?;
    let existing = st
        .dirs
        .get(&parent_ino)
        .and_then(|d| d.volatile_entries.get(name).cloned());

    match existing {
        Some(DirEntryTarget::Dir(_)) => {
            Err(FsError::Io(format!("cannot write to directory '{norm}'")))
        }
        Some(DirEntryTarget::File(ino)) => {
            let file = st
                .files
                .get_mut(&ino)
                .ok_or_else(|| FsError::NotFound(norm.to_string()))?;
            file.volatile_data = data.to_vec();
            file.dirty = true;
            file.fsync_eio_trapped = false;
            Ok(())
        }
        None => {
            let new_ino = st.alloc_inode();
            st.files.insert(
                new_ino,
                FileInode {
                    durable_data: Vec::new(),
                    volatile_data: data.to_vec(),
                    dirty: true,
                    fsync_eio_trapped: false,
                },
            );
            if let Some(parent) = st.dirs.get_mut(&parent_ino) {
                parent
                    .volatile_entries
                    .insert(name.to_string(), DirEntryTarget::File(new_ino));
                parent.dirty = true;
            }
            Ok(())
        }
    }
}

fn copy_within_limit(data: &[u8], max_len: usize, path: &str) -> Result<Vec<u8>, FsError> {
    if data.len() > max_len {
        return Err(FsError::TooLarge(path.to_string()));
    }
    Ok(data.to_vec())
}

fn fault_to_err(fault: InjectedFault, op_name: &str, path: &str) -> FsError {
    match fault {
        InjectedFault::Enospc => FsError::Io(format!("ENOSPC on {op_name} '{path}'")),
        InjectedFault::Eio | InjectedFault::FsyncEioWithFalseSuccessTrap => {
            FsError::Io(format!("EIO on {op_name} '{path}'"))
        }
        InjectedFault::Eintr => FsError::Io(format!("EINTR on {op_name} '{path}'")),
        InjectedFault::ShortWrite => FsError::Io(format!("short write on {op_name} '{path}'")),
    }
}

impl StoreFs for SimDisk {
    type DirLock = SimDirLock;

    fn lock_dir_exclusive(&mut self, dir: &str) -> Result<Self::DirLock, FsError> {
        let norm = normalize_path(dir)?;
        let mut st = self.state.borrow_mut();
        if st.crashed {
            return Err(FsError::Io("disk crashed".to_string()));
        }
        if st.locked_dirs.contains_key(&norm) {
            return Err(FsError::AlreadyLocked(norm));
        }
        st.ensure_dir_durable_mount(&norm)?;
        let token = st.next_lock_token;
        st.next_lock_token += 1;
        st.locked_dirs.insert(norm.clone(), token);
        Ok(SimDirLock {
            state: Rc::clone(&self.state),
            dir: norm,
            token,
        })
    }

    fn current_pid(&self) -> u32 {
        self.state.borrow().pid
    }

    fn exists(&self, path: &str) -> Result<bool, FsError> {
        let norm = normalize_path(path)?;
        let mut st = self.state.borrow_mut();
        if st.crashed {
            return Err(FsError::Io("disk crashed".to_string()));
        }
        if let Some(fault) = st.take_matching_fault(SyscallOp::Exists, &norm) {
            return Err(fault_to_err(fault, "exists", &norm));
        }
        Ok(st.resolve_volatile(&norm).is_some())
    }

    fn read_file(&self, path: &str, max_len: usize) -> Result<Vec<u8>, FsError> {
        let norm = normalize_path(path)?;
        let mut st = self.state.borrow_mut();
        if st.crashed {
            return Err(FsError::Io("disk crashed".to_string()));
        }
        if let Some(fault) = st.take_matching_fault(SyscallOp::Read, &norm) {
            return Err(fault_to_err(fault, "read", &norm));
        }
        let ino = st.resolve_volatile_file(&norm)?;
        let file = st.files.get(&ino).ok_or(FsError::NotFound(norm))?;
        copy_within_limit(&file.volatile_data, max_len, path)
    }

    fn write_file_and_sync(&mut self, path: &str, data: &[u8]) -> Result<(), FsError> {
        self.write_file_unsynced(path, data)?;
        self.sync_file(path)?;
        Ok(())
    }

    fn mkdir_all_and_sync_new(
        &mut self,
        root: &str,
        rel_dir: &str,
    ) -> Result<Vec<String>, FsError> {
        let to_sync = self.mkdir_all_unsynced(root, rel_dir)?;
        for dir in to_sync.iter().rev() {
            self.sync_dir(dir)?;
        }
        Ok(to_sync)
    }

    fn rename(&mut self, from: &str, to: &str) -> Result<(), FsError> {
        let from_norm = normalize_path(from)?;
        let to_norm = normalize_path(to)?;
        {
            let mut st = self.state.borrow_mut();
            if st.crashed {
                return Err(FsError::Io("disk crashed".to_string()));
            }
            if let Some(fault) = st.take_matching_fault(SyscallOp::Rename, &to_norm) {
                return Err(fault_to_err(fault, "rename", &to_norm));
            }
            let (from_parent_path, from_name) = split_parent_name(&from_norm)?;
            let (to_parent_path, to_name) = split_parent_name(&to_norm)?;
            let from_parent_ino = st.resolve_volatile_dir(from_parent_path)?;
            let to_parent_ino = st.resolve_volatile_dir(to_parent_path)?;

            let target = st
                .dirs
                .get_mut(&from_parent_ino)
                .and_then(|d| {
                    let t = d.volatile_entries.remove(from_name)?;
                    d.dirty = true;
                    Some(t)
                })
                .ok_or_else(|| FsError::NotFound(from_norm.clone()))?;

            if let Some(to_parent) = st.dirs.get_mut(&to_parent_ino) {
                to_parent
                    .volatile_entries
                    .insert(to_name.to_string(), target);
                to_parent.dirty = true;
            }
        }
        self.after_mutating_syscall(SyscallOp::Rename, &to_norm)
    }

    fn remove_file(&mut self, path: &str) -> Result<(), FsError> {
        let norm = normalize_path(path)?;
        {
            let mut st = self.state.borrow_mut();
            if st.crashed {
                return Err(FsError::Io("disk crashed".to_string()));
            }
            if let Some(fault) = st.take_matching_fault(SyscallOp::RemoveFile, &norm) {
                return Err(fault_to_err(fault, "remove_file", &norm));
            }
            let (parent_path, name) = split_parent_name(&norm)?;
            let parent_ino = st.resolve_volatile_dir(parent_path)?;
            let parent = st
                .dirs
                .get_mut(&parent_ino)
                .ok_or_else(|| FsError::NotFound(parent_path.to_string()))?;
            match parent.volatile_entries.get(name) {
                Some(DirEntryTarget::File(_)) => {
                    parent.volatile_entries.remove(name);
                    parent.dirty = true;
                }
                Some(DirEntryTarget::Dir(_)) => {
                    return Err(FsError::Io(format!("cannot remove directory '{norm}'")));
                }
                None => return Err(FsError::NotFound(norm)),
            }
        }
        self.after_mutating_syscall(SyscallOp::RemoveFile, &norm)
    }

    fn sync_dir(&mut self, dir: &str) -> Result<(), FsError> {
        let norm = normalize_path(dir)?;
        {
            let mut st = self.state.borrow_mut();
            if st.crashed {
                return Err(FsError::Io("disk crashed".to_string()));
            }
            let ino = st.resolve_volatile_dir(&norm)?;
            if let Some(fault) = st.take_matching_fault(SyscallOp::SyncDir, &norm) {
                match fault {
                    InjectedFault::FsyncEioWithFalseSuccessTrap => {
                        if let Some(d) = st.dirs.get_mut(&ino) {
                            d.fsync_eio_trapped = true;
                        }
                        return Err(FsError::Io(format!("EIO on sync_dir '{norm}'")));
                    }
                    other => return Err(fault_to_err(other, "sync_dir", &norm)),
                }
            }

            let lying = matches!(st.lying_fsync, LyingFsyncMode::DropAll);
            let trap_hit = {
                let d = st
                    .dirs
                    .get_mut(&ino)
                    .ok_or_else(|| FsError::NotFound(norm.clone()))?;
                if d.fsync_eio_trapped {
                    d.fsync_eio_trapped = false;
                    d.dirty = false;
                    true
                } else {
                    if !lying {
                        d.durable_entries = d.volatile_entries.clone();
                        d.dirty = false;
                    }
                    false
                }
            };
            if trap_hit {
                st.false_success_trap_hits += 1;
            }
        }
        self.after_mutating_syscall(SyscallOp::SyncDir, &norm)
    }

    fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError> {
        let norm = normalize_path(dir)?;
        let mut st = self.state.borrow_mut();
        if st.crashed {
            return Err(FsError::Io("disk crashed".to_string()));
        }
        if let Some(fault) = st.take_matching_fault(SyscallOp::ListDir, &norm) {
            return Err(fault_to_err(fault, "list_dir", &norm));
        }
        let ino = st.resolve_volatile_dir(&norm)?;
        let d = st.dirs.get(&ino).ok_or(FsError::NotFound(norm))?;
        Ok(d.volatile_entries.keys().cloned().collect())
    }
}

/// Normalizes an absolute path, rejecting empty paths and `.` / `..` traversal components.
pub fn normalize_path(path: &str) -> Result<String, FsError> {
    if path.is_empty() {
        return Err(FsError::InvalidPath("empty path".to_string()));
    }
    if !path.starts_with('/') {
        return Err(FsError::InvalidPath(format!(
            "SimDisk requires absolute path, got '{path}'"
        )));
    }
    let trimmed = if path == "/" {
        "/"
    } else {
        let t = path.trim_end_matches('/');
        if t.is_empty() {
            "/"
        } else {
            t
        }
    };
    if trimmed == "/" {
        return Ok("/".to_string());
    }
    let mut parts = Vec::new();
    for comp in trimmed[1..].split('/') {
        if comp.is_empty() || comp == "." || comp == ".." {
            return Err(FsError::InvalidPath(format!(
                "disallowed path component in '{path}'"
            )));
        }
        parts.push(comp);
    }
    Ok(format!("/{}", parts.join("/")))
}

fn split_parent_name(norm: &str) -> Result<(&str, &str), FsError> {
    if norm == "/" {
        return Err(FsError::InvalidPath(
            "root directory has no parent".to_string(),
        ));
    }
    let idx = norm
        .rfind('/')
        .ok_or_else(|| FsError::InvalidPath(format!("missing slash in '{norm}'")))?;
    let parent = if idx == 0 { "/" } else { &norm[..idx] };
    let name = &norm[idx + 1..];
    if name.is_empty() {
        return Err(FsError::InvalidPath(format!("empty filename in '{norm}'")));
    }
    Ok((parent, name))
}
