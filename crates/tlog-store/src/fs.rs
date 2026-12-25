//! Object-capability filesystem abstraction ([`StoreFs`]) and zero-`unsafe` [`RealFs`].
//!
//! `LogStore` and the tile-based proof/audit functions operate exclusively through
//! [`StoreFs`], allowing `tlog-dst`'s deterministic `SimDisk` to execute the exact same
//! storage, crash-recovery, and proof code with zero ambient I/O or global state.

use std::fmt;
use std::fs::{self, File, TryLockError};
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};

use cap_std::fs::{Dir, OpenOptions as CapOpenOptions};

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
    /// File is longer than the limit the caller gave to [`StoreFs::read_file`].
    TooLarge(String),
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
            Self::TooLarge(msg) => write!(f, "file too large: {msg}"),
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

    /// Read the whole file at `path`, refusing one longer than `max_len` bytes.
    ///
    /// Every C2SP object has a maximum size, so callers always state it. An oversized file in the
    /// log directory then costs an error instead of memory.
    fn read_file(&self, path: &str, max_len: usize) -> Result<Vec<u8>, FsError>;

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

    fn read_file(&self, path: &str, max_len: usize) -> Result<Vec<u8>, FsError> {
        (**self).read_file(path, max_len)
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

/// Production [`StoreFs`] backed by a [`cap_std::fs::Dir`] directory capability with zero `unsafe`.
///
/// After the single ambient open in [`RealFs::open_existing`] or [`RealFs::open_or_create`],
/// every filesystem operation executes strictly beneath the root directory descriptor
/// (`openat2(RESOLVE_BENEATH)` on Linux, component-wise `O_NOFOLLOW` traversal on macOS),
/// preventing TOCTOU symlink escapes between `staging/` and `public/`.
///
/// Uses `File::try_lock()` (directory fd lock), `File::sync_all()` (`F_FULLFSYNC` on macOS,
/// `fsync` on Linux), and `std::process::id()`.
#[derive(Debug)]
pub struct RealFs {
    root_prefix: String,
    root_dir: Dir,
}

impl RealFs {
    /// Opens an existing directory as a confined OS directory capability (`openat` root).
    pub fn open_existing(root: impl AsRef<Path>) -> Result<Self, FsError> {
        let root_path = root.as_ref();
        let root_str = root_path
            .to_str()
            .ok_or_else(|| FsError::InvalidPath("non-UTF-8 root path".to_string()))?;
        if root_str.is_empty() {
            return Err(FsError::InvalidPath("empty root path".to_string()));
        }
        let root_prefix = trim_trailing_slashes(root_str).to_string();
        let root_dir = Dir::open_ambient_dir(root_path, cap_std::ambient_authority())
            .map_err(|e| map_io_err(&root_prefix, e))?;
        Ok(Self {
            root_prefix,
            root_dir,
        })
    }

    /// Creates `root` (and any missing ancestor directories) if needed, `fsync`s the parent
    /// directory of the first newly created directory and every newly created directory, and
    /// opens `root` as a confined OS directory capability (`openat` root).
    pub fn open_or_create(root: impl AsRef<Path>) -> Result<Self, FsError> {
        let root_path = root.as_ref();
        let root_str = root_path
            .to_str()
            .ok_or_else(|| FsError::InvalidPath("non-UTF-8 root path".to_string()))?;
        if root_str.is_empty() {
            return Err(FsError::InvalidPath("empty root path".to_string()));
        }
        let root_prefix = trim_trailing_slashes(root_str).to_string();

        // Track any missing suffix so we can fsync the existing parent of the first newly
        // created directory as well as every newly created directory up through `root`.
        let mut missing_dirs: Vec<PathBuf> = Vec::new();
        let mut cur = PathBuf::from(&root_prefix);
        while !cur
            .try_exists()
            .map_err(|e| map_io_err(&cur.to_string_lossy(), e))?
        {
            missing_dirs.push(cur.clone());
            match cur.parent() {
                Some(p) if !p.as_os_str().is_empty() => cur = p.to_path_buf(),
                _ => break,
            }
        }

        if !missing_dirs.is_empty() {
            fs::create_dir_all(&root_prefix).map_err(|e| map_io_err(&root_prefix, e))?;
            // Sync newly created directories deepest-first, then the existing parent directory.
            for dir in &missing_dirs {
                let d_str = dir.to_string_lossy();
                let f = File::open(dir).map_err(|e| map_io_err(&d_str, e))?;
                f.sync_all().map_err(|e| map_io_err(&d_str, e))?;
            }
            if let Some(first_created) = missing_dirs.last() {
                if let Some(existing_parent) = first_created.parent() {
                    if !existing_parent.as_os_str().is_empty() {
                        let p_str = existing_parent.to_string_lossy();
                        let f = File::open(existing_parent).map_err(|e| map_io_err(&p_str, e))?;
                        f.sync_all().map_err(|e| map_io_err(&p_str, e))?;
                    }
                }
            }
        }

        let root_dir = Dir::open_ambient_dir(&root_prefix, cap_std::ambient_authority())
            .map_err(|e| map_io_err(&root_prefix, e))?;
        Ok(Self {
            root_prefix,
            root_dir,
        })
    }

    /// Returns the normalized root path prefix bound to this directory capability.
    #[must_use]
    pub fn root_path(&self) -> &str {
        &self.root_prefix
    }

    /// Converts an incoming `StoreFs` path into a strictly relative path beneath `self.root_dir`.
    fn rel_path<'a>(&self, path: &'a str) -> Result<&'a str, FsError> {
        if path.is_empty() {
            return Err(FsError::InvalidPath("empty path".to_string()));
        }
        let norm = trim_trailing_slashes(path);
        if norm == self.root_prefix {
            return Ok(".");
        }
        let rest = if self.root_prefix == "/" {
            norm.strip_prefix('/')
        } else {
            norm.strip_prefix(&self.root_prefix)
                .and_then(|s| s.strip_prefix('/'))
        }
        .ok_or_else(|| {
            FsError::PermissionDenied(format!(
                "path '{path}' escapes confined root capability '{}'",
                self.root_prefix
            ))
        })?;
        if rest.is_empty() {
            return Ok(".");
        }
        for comp in rest.split('/') {
            if comp.is_empty() || comp == "." || comp == ".." {
                return Err(FsError::InvalidPath(format!(
                    "disallowed path component in '{path}'"
                )));
            }
        }
        Ok(rest)
    }

    fn open_dir_as_file(&self, rel: &str, label: &str) -> Result<File, FsError> {
        // Use `Dir::open` (O_RDONLY via openat2/O_NOFOLLOW) rather than `open_dir`, because
        // `cap_std::fs::Dir` uses `O_PATH` on Linux where `flock`/`fsync` return `EBADF`.
        let cap_file = self.root_dir.open(rel).map_err(|e| map_io_err(label, e))?;
        Ok(cap_file.into_std())
    }
}

fn map_io_err(path: &str, err: io::Error) -> FsError {
    match err.kind() {
        ErrorKind::NotFound => FsError::NotFound(format!("{path}: {err}")),
        ErrorKind::PermissionDenied => FsError::PermissionDenied(format!("{path}: {err}")),
        ErrorKind::FileTooLarge => FsError::TooLarge(format!("{path}: {err}")),
        _ => FsError::Io(format!("{path}: {err}")),
    }
}

/// Read all of `reader`, buffering at most `max_len + 1` bytes. Longer input is an error.
pub fn read_at_most(reader: impl Read, max_len: usize) -> io::Result<Vec<u8>> {
    let mut data = Vec::new();
    reader
        .take((max_len as u64).saturating_add(1))
        .read_to_end(&mut data)?;
    if data.len() > max_len {
        return Err(io::Error::new(
            ErrorKind::FileTooLarge,
            format!("longer than the {max_len}-byte limit"),
        ));
    }
    Ok(data)
}

impl StoreFs for RealFs {
    type DirLock = RealDirLock;

    fn lock_dir_exclusive(&mut self, dir: &str) -> Result<Self::DirLock, FsError> {
        let rel = self.rel_path(dir)?;
        let file = self.open_dir_as_file(rel, dir)?;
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
        let rel = self.rel_path(path)?;
        self.root_dir
            .try_exists(rel)
            .map_err(|e| map_io_err(path, e))
    }

    fn read_file(&self, path: &str, max_len: usize) -> Result<Vec<u8>, FsError> {
        let rel = self.rel_path(path)?;
        self.root_dir
            .open(rel)
            .and_then(|file| read_at_most(file, max_len))
            .map_err(|e| map_io_err(path, e))
    }

    fn write_file_and_sync(&mut self, path: &str, data: &[u8]) -> Result<(), FsError> {
        let rel = self.rel_path(path)?;
        let mut opts = CapOpenOptions::new();
        opts.write(true).create(true).truncate(true);
        let mut file = self
            .root_dir
            .open_with(rel, &opts)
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
        // Verify `root` itself lies inside our confined capability.
        let _ = self.rel_path(root)?;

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
            let next_rel = self.rel_path(&next)?;
            let next_exists = self
                .root_dir
                .try_exists(next_rel)
                .map_err(|e| map_io_err(&next, e))?;
            if !next_exists {
                match self.root_dir.create_dir(next_rel) {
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
        let from_rel = self.rel_path(from)?;
        let to_rel = self.rel_path(to)?;
        self.root_dir
            .rename(from_rel, &self.root_dir, to_rel)
            .map_err(|e| map_io_err(to, e))
    }

    fn remove_file(&mut self, path: &str) -> Result<(), FsError> {
        let rel = self.rel_path(path)?;
        self.root_dir
            .remove_file(rel)
            .map_err(|e| map_io_err(path, e))
    }

    fn sync_dir(&mut self, dir: &str) -> Result<(), FsError> {
        let rel = self.rel_path(dir)?;
        let file = self.open_dir_as_file(rel, dir)?;
        file.sync_all().map_err(|e| map_io_err(dir, e))
    }

    fn list_dir(&self, dir: &str) -> Result<Vec<String>, FsError> {
        let rel = self.rel_path(dir)?;
        let mut names = Vec::new();
        for entry in self
            .root_dir
            .read_dir(rel)
            .map_err(|e| map_io_err(dir, e))?
        {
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
