//! File-system abstraction. All durable state goes through a [`Vfs`] so that
//! the same engine runs on real files ([`StdVfs`]) and on a deterministic,
//! crash-simulating in-memory file system ([`SimVfs`]).
//!
//! Durability contract (what the engine relies on, and what `SimVfs` models):
//! * `VFile::sync` makes all previous writes to that file durable.
//! * `Vfs::sync_dir` makes previous creations and removals durable.
//! * Anything not yet synced may, at a crash, be lost, applied, or torn at
//!   sector (512 B) granularity, independently per write.
//!
//! [`SyncMode::Barrier`] weakens the first two to ordering: what a sync
//! covers reaches the device before anything written after it, but may still
//! be in the device's cache when the sync returns. A power loss then leaves
//! the files as a crash at some earlier sync would have, so recovery returns
//! an older prefix of the commit history (see DESIGN.md, Trust ledger).
#![expect(clippy::disallowed_methods, clippy::disallowed_types, reason = "driver: listed in checks/effects.txt")]
use rustix::fs::{openat, AtFlags, Mode, OFlags};
use std::collections::{HashMap, HashSet};
use std::io;
use std::sync::{Arc, Mutex};

#[allow(clippy::len_without_is_empty)] // a file's length is an I/O call; emptiness is not a separate question
pub trait VFile: Send + Sync {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize>;
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()>;
    /// Make every completed write durable (for real files, see [`SyncMode`]).
    fn sync(&self) -> io::Result<()>;
    fn len(&self) -> io::Result<u64>;

    /// Recovery needs the entire file. A prefix can itself be a valid
    /// shorter log, so a failed read must never look like a shorter file.
    fn read_all(&self) -> io::Result<Vec<u8>> {
        read_whole_file(self)
    }
}

/// Keep recovery independent of backend overrides of the convenience
/// method. A stale length can hide a suffix of acknowledged commits.
pub(crate) fn read_whole_file<F: VFile + ?Sized>(file: &F) -> io::Result<Vec<u8>> {
    let n = usize::try_from(file.len()?).map_err(|_| io::ErrorKind::FileTooLarge)?;
    let mut buf = Vec::new();
    buf.try_reserve_exact(n).map_err(|_| io::ErrorKind::OutOfMemory)?;
    buf.resize(n, 0);
    read_extent(file, 0, &mut buf, true)?;
    Ok(buf)
}

/// A page is an extent inside a file. More data after it is expected.
pub(crate) fn read_exact_at<F: VFile + ?Sized>(file: &F, off: u64, buf: &mut [u8]) -> io::Result<()> {
    read_extent(file, off, buf, false)
}

pub(crate) fn read_extent<F: VFile + ?Sized>(file: &F, base: u64, buf: &mut [u8], check_end: bool) -> io::Result<()> {
    use clank_durable::model::{read_progress, ReadProgress};
    let mut filled = 0;
    let mut probe = [0];
    loop {
        let expected = buf.len();
        let tail = buf.get_mut(filled..).ok_or(io::ErrorKind::InvalidData)?;
        let dst = if !tail.is_empty() {
            tail
        } else if check_end {
            &mut probe[..]
        } else {
            return Ok(());
        };
        let delta = u64::try_from(filled).map_err(|_| io::ErrorKind::InvalidData)?;
        let off = base.checked_add(delta).ok_or(io::ErrorKind::InvalidData)?;
        let n = match file.read_at(off, dst) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            r => r?,
        };
        match read_progress(expected, filled, n) {
            ReadProgress::More(next) => filled = next,
            ReadProgress::Complete => return Ok(()),
            ReadProgress::EarlyEnd => {
                return Err(io::ErrorKind::UnexpectedEof.into()); // trust-site:read.eof
            },
            ReadProgress::Invalid => {
                return Err(io::ErrorKind::InvalidData.into()); // trust-site:read.extent
            },
        }
    }
}

/// Dropping the guard releases exclusive access to this database.
pub type DatabaseLock = Arc<dyn Send + Sync>;

fn busy() -> io::Error {
    io::Error::new(io::ErrorKind::WouldBlock, "database is already open")
}

pub trait Vfs: Send + Sync {
    /// Acquire before recovery or cache creation. All handles on the same
    /// storage must contend for this lock, including VFS decorators.
    fn lock_database(&self) -> io::Result<DatabaseLock>;

    /// Open an existing file for reading and writing.
    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>>;
    /// Create (or truncate) a file.
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>>;
    /// Create a file without replacing an existing one. The caller holds
    /// the database lock across both operations in this fallback.
    fn create_new(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        match self.open(name) {
            Ok(_) => Err(io::ErrorKind::AlreadyExists.into()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => self.create(name),
            Err(e) => Err(e),
        }
    }
    fn exists(&self, name: &str) -> bool;
    fn remove(&self, name: &str) -> io::Result<()>;
    fn list(&self) -> io::Result<Vec<String>>;
    /// Make directory-entry changes durable.
    fn sync_dir(&self) -> io::Result<()>;
}

// ---------------------------------------------------------------- StdVfs

/// What a sync waits for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SyncMode {
    /// The device has stored every earlier write (F_FULLFSYNC on macOS,
    /// fdatasync on Linux). A commit survives power loss once it returns.
    #[default]
    Full,
    /// On macOS, F_BARRIERFSYNC: earlier writes reach the device before
    /// later ones, but may still be in its cache. About ten times faster
    /// than `Full`. After a power loss, recovery can miss the last commits
    /// that returned, never an earlier one without them; a crash of the
    /// process alone loses nothing. Other systems sync as with `Full`.
    Barrier,
}

/// Real files in one directory. Each must be a regular file with one
/// name. A hard-linked copy could share data under a different LOCK.
///
/// Before creating LOCK, first open requires read and sync access to the
/// canonical directory's ancestors. Keep the namespace stable during
/// setup. The caller must durably establish aliases, traversal through
/// `..`, and any existing placement of a directory containing LOCK.
pub struct StdVfs {
    dir: std::fs::File,
    mode: SyncMode,
}

impl StdVfs {
    pub fn new(dir: impl Into<std::path::PathBuf>) -> io::Result<StdVfs> {
        StdVfs::with_sync(dir, SyncMode::Full)
    }

    pub fn with_sync(dir: impl Into<std::path::PathBuf>, mode: SyncMode) -> io::Result<StdVfs> {
        Self::open_directory(dir.into(), mode, std::fs::File::sync_all)
    }

    fn open_directory(
        path: std::path::PathBuf,
        mode: SyncMode,
        mut sync_parent: impl FnMut(&std::fs::File) -> io::Result<()>,
    ) -> io::Result<Self> {
        let path = std::path::absolute(path)?;
        std::fs::create_dir_all(&path)?;
        let dir = std::fs::File::open(&path)?; // trust-site:open.directory
        let vfs = Self { dir, mode };
        // LOCK is never removed. Its absence also covers a retry after a
        // failed sync left some or all of these directories in place.
        if !vfs.exists("LOCK") {
            // Publish every name leading to this directory before LOCK can
            // be created, even in Barrier mode (a later reopen may use Full).
            // Count canonical parents, since '..' and symlinks change depth
            // and bind mounts can repeat inode numbers before the root.
            let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC;
            let mut child = vfs.dir.try_clone()?;
            for _ in path.canonicalize()?.ancestors().skip(1) {
                child = openat(&child, "..", flags, Mode::empty())?.into();
                sync_parent(&child)?; // trust-site:open.parent
            }
        }
        Ok(vfs)
    }

    fn file(&self, name: &str, flags: OFlags) -> io::Result<std::fs::File> {
        use std::os::unix::fs::MetadataExt;

        // Open without truncating and without waiting for a FIFO peer. Check
        // the descriptor itself so the check and subsequent writes agree.
        let flags = flags | OFlags::RDWR | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::NOCTTY;
        let file: std::fs::File = openat(&self.dir, name, flags, Mode::from_raw_mode(0o666))?.into(); // trust-site:open.relative

        // Exclusive creation already establishes both properties. No
        // fallible operations after creating a fresh durable file.
        if flags.contains(OFlags::CREATE | OFlags::EXCL) {
            return Ok(file);
        }
        let meta = file.metadata()?;
        if !meta.is_file() || meta.nlink() != 1 {
            let msg = format!("{name} must be a regular file with a single link");
            return Err(io::Error::other(msg)); // trust-site:open.unique
        }
        Ok(file)
    }
}

/// Sync `f` as `mode` says; `full` is the `Full` sync for its kind of file.
fn sync_file(f: &std::fs::File, mode: SyncMode, full: fn(&std::fs::File) -> io::Result<()>) -> io::Result<()> {
    match mode {
        #[cfg(target_os = "macos")]
        SyncMode::Barrier => match barrier_fsync(f) {
            // A file system without barriers (some network shares): the
            // stronger sync keeps the contract.
            Err(e) if matches!(e.raw_os_error(), Some(EINVAL | ENOTSUP)) => full(f),
            r => r,
        },
        _ => full(f),
    }
}

// From the macOS SDK's <sys/fcntl.h> and <sys/errno.h>.
#[cfg(target_os = "macos")]
const F_BARRIERFSYNC: i32 = 85;
#[cfg(target_os = "macos")]
const EINVAL: i32 = 22;
#[cfg(target_os = "macos")]
const ENOTSUP: i32 = 45;

#[cfg(target_os = "macos")]
extern "C" {
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
}

/// `fcntl(fd, F_BARRIERFSYNC)`. std has no wrapper, and a crate that has
/// one would bring far more unsafe code than this call.
#[cfg(target_os = "macos")]
#[expect(unsafe_code, reason = "listed in checks/allows.txt")]
fn barrier_fsync(f: &std::fs::File) -> io::Result<()> {
    use std::os::fd::AsRawFd;
    // SAFETY: the descriptor is open for the whole call, because `f`
    // borrows it, and this command reads and writes no memory of this
    // process.
    match unsafe { fcntl(f.as_raw_fd(), F_BARRIERFSYNC) } {
        -1 => Err(io::Error::last_os_error()),
        _ => Ok(()),
    }
}

struct StdFile(std::fs::File, SyncMode);

#[cfg(unix)]
impl VFile for StdFile {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        std::os::unix::fs::FileExt::read_at(&self.0, buf, off)
    }

    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        std::os::unix::fs::FileExt::write_all_at(&self.0, data, off)
    }

    fn sync(&self) -> io::Result<()> {
        // std uses F_FULLFSYNC on Apple platforms and fdatasync on Linux.
        sync_file(&self.0, self.1, std::fs::File::sync_data)
    }

    fn len(&self) -> io::Result<u64> {
        Ok(self.0.metadata()?.len())
    }
}

#[cfg(unix)]
impl Vfs for StdVfs {
    fn lock_database(&self) -> io::Result<DatabaseLock> {
        // Never unlink the lock file. Competing openers must lock one inode.
        let file = self.file("LOCK", OFlags::CREATE)?;
        match file.try_lock() {
            Ok(()) => Ok(Arc::new(file)),
            Err(std::fs::TryLockError::WouldBlock) => Err(busy()),
            Err(std::fs::TryLockError::Error(e)) => Err(e),
        }
    }

    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(Arc::new(StdFile(self.file(name, OFlags::empty())?, self.mode)))
    }

    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        match self.create_new(name) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {},
            result => return result,
        }
        let file = self.file(name, OFlags::empty())?;
        file.set_len(0)?;
        Ok(Arc::new(StdFile(file, self.mode)))
    }

    fn create_new(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(Arc::new(StdFile(self.file(name, OFlags::CREATE | OFlags::EXCL)?, self.mode)))
    }

    fn exists(&self, name: &str) -> bool {
        rustix::fs::statat(&self.dir, name, AtFlags::SYMLINK_NOFOLLOW).is_ok()
    }

    fn remove(&self, name: &str) -> io::Result<()> {
        Ok(rustix::fs::unlinkat(&self.dir, name, AtFlags::empty())?)
    }

    fn list(&self) -> io::Result<Vec<String>> {
        let mut v = Vec::new();
        for entry in rustix::fs::Dir::read_from(&self.dir)? {
            if let Ok(n) = entry?.file_name().to_str() {
                if n != "." && n != ".." {
                    v.push(n.to_owned());
                }
            }
        }
        Ok(v)
    }

    fn sync_dir(&self) -> io::Result<()> {
        sync_file(&self.dir, self.mode, std::fs::File::sync_all)
    }
}

// ---------------------------------------------------------------- SimVfs

const SECTOR: usize = 512;

#[derive(Clone, Default)]
struct SimFile {
    /// What reads observe (the "page cache").
    data: Vec<u8>,
    /// What survives a crash for sure.
    durable: Vec<u8>,
    /// Writes since the last sync, in order.
    unsynced: Vec<(u64, Vec<u8>)>,
    /// A truncation since the last sync, so `sync` copies `data` whole
    /// instead of applying `unsynced` to `durable`.
    truncated: bool,
}

#[derive(Default)]
struct SimState {
    owner: std::sync::Weak<()>,
    files: HashMap<String, SimFile>,
    /// Names whose existence is durable.
    durable_names: HashSet<String>,
    /// Durable files removed since the last directory sync (may reappear).
    graveyard: HashMap<String, SimFile>,
    ops: u64,
    fail_after: Option<u64>,
}

impl SimState {
    fn tick(&mut self) -> io::Result<()> {
        if let Some(n) = self.fail_after {
            if self.ops >= n {
                return Err(io::Error::other("simulated power failure"));
            }
        }
        self.ops += 1;
        Ok(())
    }
}

/// Deterministic in-memory file system with crash simulation.
#[derive(Clone, Default)]
pub struct SimVfs {
    st: Arc<Mutex<SimState>>,
}

struct SimHandle {
    st: Arc<Mutex<SimState>>,
    name: String,
}

fn write_into(buf: &mut Vec<u8>, off: u64, data: &[u8]) {
    let off = off as usize;
    if buf.len() < off + data.len() {
        buf.resize(off + data.len(), 0);
    }
    buf[off..off + data.len()].copy_from_slice(data);
}

/// Small deterministic PRNG (splitmix64) so crash images are reproducible.
pub struct SimRng(u64);

impl SimRng {
    pub fn new(seed: u64) -> SimRng {
        SimRng(seed)
    }

    #[allow(clippy::should_implement_trait)] // an infinite generator, not an Iterator
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n.max(1)
    }
}

impl SimVfs {
    pub fn new() -> SimVfs {
        SimVfs::default()
    }

    /// After `n` further mutating operations every operation fails, freezing
    /// the state as if power was cut at that instant.
    pub fn fail_after(&self, n: u64) {
        let mut st = self.st.lock().unwrap();
        st.fail_after = Some(st.ops + n);
    }

    pub fn ops(&self) -> u64 {
        self.st.lock().unwrap().ops
    }

    /// The file system as it could look after a power failure right now:
    /// durable contents plus an arbitrary (seeded) subset of unsynced writes,
    /// some torn at sector granularity; non-durable creations may vanish and
    /// non-durable removals may be undone.
    pub fn crash_image(&self, seed: u64) -> SimVfs {
        let st = self.st.lock().unwrap();
        let mut rng = SimRng::new(seed);
        let mut out = SimState::default();
        let mut names: Vec<&String> = st.files.keys().collect();
        names.sort();
        for name in names {
            let f = &st.files[name];
            if !st.durable_names.contains(name) && rng.below(2) == 0 {
                continue;
            }
            let mut data = f.durable.clone();
            for (off, w) in &f.unsynced {
                match rng.below(3) {
                    0 => {},
                    1 => write_into(&mut data, *off, w),
                    _ => {
                        // Torn: a random subset of the write's sectors lands.
                        let mut s = 0;
                        while s < w.len() {
                            let e = (s + SECTOR).min(w.len());
                            if rng.below(2) == 0 {
                                write_into(&mut data, *off + s as u64, &w[s..e]);
                            }
                            s = e;
                        }
                    },
                }
            }
            out.durable_names.insert(name.clone());
            out.files.insert(
                name.clone(),
                SimFile { data: data.clone(), durable: data, unsynced: vec![], truncated: false },
            );
        }
        let mut dead: Vec<&String> = st.graveyard.keys().collect();
        dead.sort();
        for name in dead {
            if !out.files.contains_key(name) && rng.below(2) == 0 {
                let f = &st.graveyard[name];
                out.durable_names.insert(name.clone());
                out.files.insert(
                    name.clone(),
                    SimFile { data: f.durable.clone(), durable: f.durable.clone(), unsynced: vec![], truncated: false },
                );
            }
        }
        SimVfs { st: Arc::new(Mutex::new(out)) }
    }
}

impl VFile for SimHandle {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        let st = self.st.lock().unwrap();
        let f = st.files.get(&self.name).ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        let off = off as usize;
        if off >= f.data.len() {
            return Ok(0);
        }
        let n = buf.len().min(f.data.len() - off);
        buf[..n].copy_from_slice(&f.data[off..off + n]);
        Ok(n)
    }

    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        let mut st = self.st.lock().unwrap();
        st.tick()?;
        let f = st.files.get_mut(&self.name).ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        write_into(&mut f.data, off, data);
        f.unsynced.push((off, data.to_vec()));
        Ok(())
    }

    fn sync(&self) -> io::Result<()> {
        let mut st = self.st.lock().unwrap();
        st.tick()?;
        let f = st.files.get_mut(&self.name).ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        // Apply the writes since the last sync, so that a sync costs what
        // was written, not the size of the file.
        if f.truncated {
            f.durable.clone_from(&f.data);
        } else {
            for (off, w) in &f.unsynced {
                write_into(&mut f.durable, *off, w);
            }
        }
        f.unsynced.clear();
        f.truncated = false;
        Ok(())
    }

    fn len(&self) -> io::Result<u64> {
        let st = self.st.lock().unwrap();
        let f = st.files.get(&self.name).ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        Ok(f.data.len() as u64)
    }
}

impl Vfs for SimVfs {
    fn lock_database(&self) -> io::Result<DatabaseLock> {
        let mut st = self.st.lock().map_err(|_| io::Error::other("simulated storage poisoned"))?;
        if st.owner.upgrade().is_some() {
            return Err(busy());
        }
        let guard = Arc::new(());
        st.owner = Arc::downgrade(&guard);
        Ok(guard)
    }

    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        let st = self.st.lock().unwrap();
        if !st.files.contains_key(name) {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        Ok(Arc::new(SimHandle { st: self.st.clone(), name: name.to_string() }))
    }

    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        let mut st = self.st.lock().unwrap();
        st.tick()?;
        let durable_named = st.durable_names.contains(name);
        let f = st.files.entry(name.to_string()).or_default();
        // Truncation is a metadata change: model it as an unsynced write of nothing
        // over a durable image that keeps the old bytes until sync.
        f.data.clear();
        if !durable_named {
            f.durable.clear();
        }
        f.unsynced.clear();
        // Old contents remain durable until the next sync of this file.
        f.truncated = durable_named;
        Ok(Arc::new(SimHandle { st: self.st.clone(), name: name.to_string() }))
    }

    fn exists(&self, name: &str) -> bool {
        self.st.lock().unwrap().files.contains_key(name)
    }

    fn remove(&self, name: &str) -> io::Result<()> {
        let mut st = self.st.lock().unwrap();
        st.tick()?;
        let f = st.files.remove(name).ok_or_else(|| io::Error::from(io::ErrorKind::NotFound))?;
        if st.durable_names.contains(name) {
            st.graveyard.insert(name.to_string(), f);
        }
        Ok(())
    }

    fn list(&self) -> io::Result<Vec<String>> {
        let mut v: Vec<String> = self.st.lock().unwrap().files.keys().cloned().collect();
        v.sort();
        Ok(v)
    }

    fn sync_dir(&self) -> io::Result<()> {
        let mut st = self.st.lock().unwrap();
        st.tick()?;
        st.durable_names = st.files.keys().cloned().collect();
        st.graveyard.clear();
        Ok(())
    }
}

#[test]
fn retry_publishes_all_parents_before_creating_lock() {
    use std::os::unix::fs::{symlink, MetadataExt};

    let root = tempfile::tempdir().unwrap();
    let real = root.path().join("real/sub");
    std::fs::create_dir_all(&real).unwrap();
    let link = root.path().join("link");
    symlink(&real, &link).unwrap();
    let path = link.join("../a/b/db");
    let canonical = root.path().canonicalize().unwrap().join("real/a/b/db");
    let id = |m: std::fs::Metadata| (m.dev(), m.ino());
    let mut trace = Vec::new();
    for fail_at in 0..canonical.ancestors().skip(1).count() {
        trace.clear();
        let result = StdVfs::open_directory(path.clone(), SyncMode::Barrier, |f| {
            trace.push(id(f.metadata()?));
            if trace.len() == fail_at + 1 {
                return Err(io::Error::other("injected parent sync failure"));
            }
            Ok(())
        });
        assert!(matches!(result, Err(e) if e.to_string() == "injected parent sync failure"));
        assert!(!canonical.join("LOCK").exists());
    }
    let parents: Vec<_> = canonical.ancestors().skip(1).map(|p| id(p.metadata().unwrap())).collect();
    assert_eq!(trace, parents);
    trace.clear();
    let vfs = StdVfs::open_directory(path.clone(), SyncMode::Full, |f| {
        trace.push(id(f.metadata()?));
        Ok(())
    })
    .unwrap();
    assert_eq!(trace, parents);
    drop(vfs.lock_database().unwrap());
    StdVfs::open_directory(path, SyncMode::Full, |_| panic!("already published")).unwrap();
}
