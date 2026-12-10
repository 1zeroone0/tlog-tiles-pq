//! Object-capability filesystem abstraction ([`StoreFs`]) and zero-`unsafe` [`RealFs`].
//!
//! `LogStore` and the tile-based proof/audit functions operate exclusively through
//! [`StoreFs`], allowing `tlog-dst`'s deterministic `SimDisk` to execute the exact same
//! storage, crash-recovery, and proof code with zero ambient I/O or global state.

use std::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, ErrorKind, Write};
use std::path::Path;

/// Errors returned by [`StoreFs`] implementations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FsError {
    /// Target file or directory does not exist.
    NotFound(String),
    /// Directory lock is already held by another open store or process.
    AlreadyLocked(String),
    /// Access denied by the OS or capability boundary.
    PermissionDenied(String),
    /// Path is empty, non-UTF-8, or contains disallowed components (e.g. `..`).
    InvalidPath(String),
    /// Any other I/O error (e.g. `EIO`, `ENOSPC`, `EROFS`). Callers must fail-stop.
    Io(String),
}

impl fmt::Display for FsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotFound(msg) => write!(f, "not found: {msg}"),
            Self::AlreadyLocked(msg) => write!(f, "directory already locked: {msg}"),
            Self::PermissionDenied(msg) => write!(f, "permission denied: {msg}"),
            Self::InvalidPath(msg) => write!(f, "invalid path: {msg}"),
            Self::Io(msg) => write!(f, "filesystem I/O error: {msg}"),
        }
    }
}

impl std::error::Error for FsError {}

/// Explicit filesystem capability used by `LogStore`, proof builders, and offline auditors.
pub trait StoreFs {
    /// Opaque guard holding an exclusive lock on the log root directory fd until dropped.
    type DirLock;

    /// Acquire a non-blocking exclusive lock on `dir` (creating `dir` if needed).
    ///
    /// Locking the directory fd directly avoids `.lock` file unlink/replace races.
    fn lock_dir_exclusive(&mut self, dir: &str) -> Result<Self::DirLock, FsError>;

    /// Return the current process ID (used to detect `fork()` before any write).
    fn current_pid(&self) -> u32;

    /// Return `true` iff `path` exists, propagating real I/O or permission errors.
    fn exists(&self, path: &str) -> Result<bool, FsError>;

    /// Read the complete contents of the file at `path`.
    fn read_file(&self, path: &str) -> Result<Vec<u8>, FsError>;

    /// Write `data` to `path` (creating/truncating) and call `sync_all`.
    ///
    /// Implementations must NOT retry after an I/O error (`EIO`).
    fn write_file_and_sync(&mut self, path: &str, data: &[u8]) -> Result<(), FsError>;

    /// Create all missing directories along `rel_dir` under `root`.
    ///
    /// Returns the list of directories that require syncing (the existing parent of the first
    /// newly created directory plus every newly created directory).
    fn mkdir_all_and_sync_new(&mut self, root: &str, rel_dir: &str)
        -> Result<Vec<String>, FsError>;

    /// Atomically rename `from` to `to` within the same filesystem.
    fn rename(&mut self, from: &str, to: &str) -> Result<(), FsError>;

    /// Remove the file at `path`.
    fn remove_file(&mut self, path: &str) -> Result<(), FsError>;

    /// Flush directory metadata changes for `dir` to durable storage.
    fn sync_dir(&mut self, dir: &str) -> Result<(), FsError>;

    /// List immediate child entry names inside `dir`.
    fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError>;
}

impl<F: StoreFs + ?Sized> StoreFs for &mut F {
    type DirLock = F::DirLock;

    fn lock_dir_exclusive(&mut self, dir: &str) -> Result<Self::DirLock, FsError> {
        (**self).lock_dir_exclusive(dir)
    }

    fn current_pid(&self) -> u32 {
        (**self).current_pid()
    }

    fn exists(&self, path: &str) -> Result<bool, FsError> {
        (**self).exists(path)
    }

    fn read_file(&self, path: &str) -> Result<Vec<u8>, FsError> {
        (**self).read_file(path)
    }

    fn write_file_and_sync(&mut self, path: &str, data: &[u8]) -> Result<(), FsError> {
        (**self).write_file_and_sync(path, data)
    }

    fn mkdir_all_and_sync_new(
        &mut self,
        root: &str,
        rel_dir: &str,
    ) -> Result<Vec<String>, FsError> {
        (**self).mkdir_all_and_sync_new(root, rel_dir)
    }

    fn rename(&mut self, from: &str, to: &str) -> Result<(), FsError> {
        (**self).rename(from, to)
    }

    fn remove_file(&mut self, path: &str) -> Result<(), FsError> {
        (**self).remove_file(path)
    }

    fn sync_dir(&mut self, dir: &str) -> Result<(), FsError> {
        (**self).sync_dir(dir)
    }

    fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError> {
        (**self).list_dir(dir)
    }
}

/// Exclusive OS directory-descriptor lock returned by [`RealFs::lock_dir_exclusive`].
///
/// Releases the lock automatically when dropped.
#[derive(Debug)]
pub struct RealDirLock {
    _dir_file: File,
}

/// Production [`StoreFs`] backed by `std::fs` with zero `unsafe`.
///
/// Uses `File::try_lock()` (directory fd lock), `File::sync_all()` (`F_FULLFSYNC` on macOS,
/// `fsync` on Linux), and `std::process::id()`.
#[derive(Debug, Default, Clone, Copy)]
pub struct RealFs;

fn map_io_err(path: &str, err: io::Error) -> FsError {
    match err.kind() {
        ErrorKind::NotFound => FsError::NotFound(format!("{path}: {err}")),
        ErrorKind::PermissionDenied => FsError::PermissionDenied(format!("{path}: {err}")),
        _ => FsError::Io(format!("{path}: {err}")),
    }
}

impl StoreFs for RealFs {
    type DirLock = RealDirLock;

    fn lock_dir_exclusive(&mut self, dir: &str) -> Result<Self::DirLock, FsError> {
        if dir.is_empty() {
            return Err(FsError::InvalidPath("empty directory path".to_string()));
        }
        fs::create_dir_all(dir).map_err(|e| map_io_err(dir, e))?;
        let file = File::open(dir).map_err(|e| map_io_err(dir, e))?;
        match file.try_lock() {
            Ok(()) => Ok(RealDirLock { _dir_file: file }),
            Err(TryLockError::WouldBlock) => Err(FsError::AlreadyLocked(dir.to_string())),
            Err(TryLockError::Error(e)) => Err(map_io_err(dir, e)),
        }
    }

    fn current_pid(&self) -> u32 {
        std::process::id()
    }

    fn exists(&self, path: &str) -> Result<bool, FsError> {
        if path.is_empty() {
            return Err(FsError::InvalidPath("empty path".to_string()));
        }
        Path::new(path)
            .try_exists()
            .map_err(|e| map_io_err(path, e))
    }

    fn read_file(&self, path: &str) -> Result<Vec<u8>, FsError> {
        fs::read(path).map_err(|e| map_io_err(path, e))
    }

    fn write_file_and_sync(&mut self, path: &str, data: &[u8]) -> Result<(), FsError> {
        let mut file = OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .open(path)
            .map_err(|e| map_io_err(path, e))?;
        file.write_all(data).map_err(|e| map_io_err(path, e))?;
        // Never retry on EIO (Linux page-cache dirty-bit clearing).
        file.sync_all().map_err(|e| map_io_err(path, e))?;
        Ok(())
    }

    fn mkdir_all_and_sync_new(
        &mut self,
        root: &str,
        rel_dir: &str,
    ) -> Result<Vec<String>, FsError> {
        if root.is_empty() {
            return Err(FsError::InvalidPath("empty root directory".to_string()));
        }
        if rel_dir.is_empty() {
            return Ok(Vec::new());
        }
        if rel_dir.starts_with('/') {
            return Err(FsError::InvalidPath(format!(
                "rel_dir must be relative: '{rel_dir}'"
            )));
        }

        let mut cur = trim_trailing_slashes(root).to_string();
        let mut to_sync: Vec<String> = Vec::new();

        for comp in rel_dir.split('/') {
            if comp.is_empty() || comp == "." || comp == ".." {
                return Err(FsError::InvalidPath(format!(
                    "disallowed component in rel_dir: '{rel_dir}'"
                )));
            }
            let parent = cur.clone();
            let next = join_path(&cur, comp);
            let next_exists = Path::new(&next)
                .try_exists()
                .map_err(|e| map_io_err(&next, e))?;
            if !next_exists {
                match fs::create_dir(&next) {
                    Ok(()) => {
                        if !to_sync.iter().any(|d| d == &parent) {
                            to_sync.push(parent);
                        }
                        to_sync.push(next.clone());
                    }
                    Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
                    Err(e) => return Err(map_io_err(&next, e)),
                }
            }
            cur = next;
        }

        for dir in to_sync.iter().rev() {
            self.sync_dir(dir)?;
        }
        Ok(to_sync)
    }

    fn rename(&mut self, from: &str, to: &str) -> Result<(), FsError> {
        fs::rename(from, to).map_err(|e| map_io_err(to, e))
    }

    fn remove_file(&mut self, path: &str) -> Result<(), FsError> {
        fs::remove_file(path).map_err(|e| map_io_err(path, e))
    }

    fn sync_dir(&mut self, dir: &str) -> Result<(), FsError> {
        let file = File::open(dir).map_err(|e| map_io_err(dir, e))?;
        file.sync_all().map_err(|e| map_io_err(dir, e))
    }

    fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError> {
        let mut names = Vec::new();
        for entry in fs::read_dir(dir).map_err(|e| map_io_err(dir, e))? {
            let entry = entry.map_err(|e| map_io_err(dir, e))?;
            let name = entry.file_name().into_string().map_err(|_| {
                FsError::InvalidPath(format!("non-UTF-8 directory entry in '{dir}'"))
            })?;
            names.push(name);
        }
        names.sort();
        Ok(names)
    }
}

pub(crate) fn trim_trailing_slashes(path: &str) -> &str {
    if path == "/" {
        return "/";
    }
    let trimmed = path.trim_end_matches('/');
    if trimmed.is_empty() && path.starts_with('/') {
        "/"
    } else {
        trimmed
    }
}

pub(crate) fn join_path(base: &str, rel: &str) -> String {
    let base = trim_trailing_slashes(base);
    let rel = rel.trim_start_matches('/');
    if base.is_empty() {
        rel.to_string()
    } else if rel.is_empty() {
        base.to_string()
    } else if base == "/" {
        format!("/{rel}")
    } else {
        format!("{base}/{rel}")
    }
}

pub(crate) fn parent_dir(path: &str) -> Option<&str> {
    let trimmed = trim_trailing_slashes(path);
    if trimmed == "/" {
        return None;
    }
    let idx = trimmed.rfind('/')?;
    if idx == 0 {
        Some("/")
    } else {
        Some(&trimmed[..idx])
    }
}
