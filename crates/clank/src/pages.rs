//! The page cache: the driver that keeps the paged tree's leaves.
//!
//! [`PageCache`] implements `clank_store::Pages`. Each stored leaf gets a
//! new page number scoped to its cache and is never changed. A page lives
//! in a frame of the verified buffer pool (`clank_store::Pool`), in the page file, or in both.
//! A dirty frame is written to the file when the pool evicts it. When every
//! frame is pinned, a new page is written through and a loaded page is
//! returned without a frame.
//!
//! The page file is a cache for one process only. `open` truncates it,
//! nothing syncs it, and recovery rebuilds every table from the checkpoint
//! and the log. But a checkpoint is built from the leaves this cache
//! returns, so a wrong page would outlive the log that could repair it.
//! So each page starts with its page number, the extent map keeps a crc32c
//! of the whole extent as written, and `load` returns a leaf only if the
//! bytes it reads have that checksum and page number and the leaf has the
//! row count and first and last keys of the tree's reference. Anything
//! else is `StorageError::Corrupt`.
//!
//! The pool is split into shards by page number, so that threads that read
//! different leaves seldom wait for the same lock. Each shard is one `Pool`;
//! the shard lock is held for the file I/O of a miss or an eviction.
//!
//! What this driver must do for the pool's proofs to mean something (the
//! DESIGN.md trust ledger, and the `impl` line for `Pages::load` in
//! `checks/hypotheses.txt`): `load` returns the leaf that `store` was given
//! for the page; it fills a frame only with a leaf decoded from the bytes it
//! wrote for that page; it marks a frame clean only after its bytes are in
//! the file. The checks above turn a wrong read into `Corrupt`; the rest is
//! trusted.
#![expect(clippy::disallowed_methods, reason = "driver: listed in checks/effects.txt")]
pub mod image;
use crate::durability::FileKind;
use crate::vfs::{DatabaseLock, VFile, Vfs};
use clank_store::{Leaf, LeafRef, Pages, ShardPool, StorageError};
use clank_wal::crc32c;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, TryLockError};

// A synchronous scan can observe cache misses without a shared hot
// counter or a clock. Only deltas across that scan feed the optimizer.
// Nested work on the same thread can overestimate cost. Neither the
// count nor its availability affects which rows are returned.
thread_local! {
    static READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub(crate) fn page_reads() -> u64 {
    READS.try_with(std::cell::Cell::get).unwrap_or(0)
}

/// The page file in the database directory.
pub const PAGE_FILE: &str = "pages";

/// The most shards a cache has.
const SHARDS: usize = 256;

/// How many times a thread tries a held shard lock before it blocks.
const SPINS: u32 = 64;

/// The smallest extent of the page file, in bytes. Extents are powers of
/// two, so that a freed extent fits the next page of its size class.
const MIN_EXTENT: usize = 512;

/// The bytes before a page's leaf encoding: its page number.
const HEADER: usize = 8;

/// Where one written page is in the file.
#[derive(Clone, Copy)]
struct Extent {
    off: u64,
    /// The written length: the header and the leaf encoding.
    len: usize,
    /// The allocated size (a power of two).
    size: u64,
    /// The crc32c of the written bytes.
    crc: u32,
}

struct Shard {
    pool: ShardPool,
    /// The written pages of this shard.
    at: HashMap<u64, Extent>,
}

/// File space: the end of the file and the freed extents by size.
#[derive(Default)]
struct Space {
    end: u64,
    free: HashMap<u64, Vec<u64>>,
}

impl Space {
    fn alloc(&mut self, len: usize) -> Result<Extent, StorageError> {
        let size = len.max(MIN_EXTENT).checked_next_power_of_two().ok_or(StorageError::OutOfMemory)?;
        let size = u64::try_from(size).map_err(|_| StorageError::OutOfMemory)?;
        if let Some(off) = self.free.get_mut(&size).and_then(Vec::pop) {
            return Ok(Extent { off, len, size, crc: 0 });
        }
        let off = self.end;
        self.end = off.checked_add(size).ok_or(StorageError::OutOfMemory)?;
        Ok(Extent { off, len, size, crc: 0 })
    }

    fn free(&mut self, e: Extent) {
        self.free.entry(e.size).or_default().push(e.off);
    }
}

struct Shared {
    file: Arc<dyn VFile>,
    shards: Vec<Mutex<Shard>>,
    space: Mutex<Space>,
    next: AtomicU64,
    window: usize,
    frames: usize,
    /// In the simulator: count each page that fails validation.
    sim: bool,
    // Page handles share this owner even after the last cache handle drops.
    _lock: DatabaseLock,
}

/// A leaf is pinned while anyone besides the pool holds it.
fn pinned(l: &Arc<Leaf>) -> bool {
    Arc::strong_count(l) > 1
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Lock a shard. A hit holds the lock only for a hash lookup, so a thread
/// that finds it held spins a little before it blocks in the kernel.
fn lock_shard(m: &Mutex<Shard>) -> MutexGuard<'_, Shard> {
    for _ in 0..SPINS {
        match m.try_lock() {
            Ok(g) => return g,
            Err(TryLockError::Poisoned(p)) => return p.into_inner(),
            Err(TryLockError::WouldBlock) => std::hint::spin_loop(),
        }
    }
    lock(m)
}

impl Shared {
    fn shard(&self, pno: u64) -> Result<MutexGuard<'_, Shard>, StorageError> {
        let n = u64::try_from(self.shards.len()).map_err(|_| StorageError::Corrupt)?;
        let i = pno.checked_rem(n).and_then(|i| usize::try_from(i).ok());
        i.and_then(|i| self.shards.get(i)).map(lock_shard).ok_or(StorageError::Corrupt)
    }

    /// Write `leaf` as page `pno` to a new extent.
    fn write(&self, pno: u64, leaf: &Leaf) -> Result<Extent, StorageError> {
        let mut buf = pno.to_le_bytes().to_vec();
        leaf.encode(&mut buf);
        let mut e = lock(&self.space).alloc(buf.len())?;
        e.crc = crc32c(&buf);
        if self.file.write_at(e.off, &buf).is_err() {
            lock(&self.space).free(e);
            return Err(StorageError::Io);
        }
        Ok(e)
    }

    /// Read the page of `r` from `e`: the leaf, if the bytes are the ones
    /// written and it is the leaf `r` names.
    fn read(&self, r: &LeafRef<Page>, e: Extent) -> Result<Leaf, StorageError> {
        let buf = self.read_bytes(e)?;
        if crc32c(&buf) != e.crc {
            return Err(StorageError::Corrupt);
        }
        let leaf = match buf.split_first_chunk::<HEADER>() {
            Some((h, body)) if u64::from_le_bytes(*h) == r.page().pno => Leaf::decode(body)?,
            _ => return Err(StorageError::Corrupt),
        };
        // The tree's reference names the leaf it stored here.
        match leaf.ends() {
            Some((first, last)) if leaf.len() == r.len() && first == r.first() && last == r.last() => Ok(leaf),
            _ => Err(StorageError::Corrupt),
        }
    }

    /// Count `e` if it is a page that failed validation (in the simulator).
    fn detected(&self, e: StorageError) -> StorageError {
        if self.sim && e == StorageError::Corrupt {
            crate::sim::count(FileKind::Pages.corrupt_counter());
        }
        e
    }

    fn read_bytes(&self, e: Extent) -> Result<Vec<u8>, StorageError> {
        let mut buf = vec![0u8; e.len];
        crate::vfs::read_exact_at(self.file.as_ref(), e.off, &mut buf).map_err(|err| match err.kind() {
            std::io::ErrorKind::UnexpectedEof | std::io::ErrorKind::InvalidData => StorageError::Corrupt,
            _ => StorageError::Io,
        })?;
        Ok(buf)
    }

    fn record(&self, at: &mut HashMap<u64, Extent>, pno: u64, e: Extent) {
        if let Some(old) = at.insert(pno, e) {
            lock(&self.space).free(old);
        }
    }

    /// Free one frame of a full shard, writing it back first if it is dirty.
    /// Does nothing when every frame is pinned.
    fn make_room(&self, s: &mut Shard) -> Result<(), StorageError> {
        let pool = s.pool.clock();
        if !pool.is_full() {
            return Ok(());
        }
        let Some(i) = pool.victim(&pinned) else {
            return Ok(());
        };
        if let Some((pno, leaf)) = pool.dirty(i) {
            let e = self.write(pno, leaf)?;
            self.record(&mut s.at, pno, e);
            pool.cleaned(i);
        }
        drop(pool.evict(i, &pinned));
        Ok(())
    }
}

/// The engine's page store: a sharded buffer pool over the page file.
pub struct PageCache(Arc<Shared>);

/// A tree's handle on one page. Dropping the last handle deletes the page.
pub struct Page {
    pno: u64,
    cache: Arc<Shared>,
}

impl PageCache {
    /// Total frame capacity, independent of the window used to pin a scan.
    pub(crate) fn frames(&self) -> usize {
        self.0.frames
    }

    /// Cap scan pins even with a large cache. A zero-frame cache reads through.
    pub fn window(&self) -> usize {
        self.0.window
    }

    /// Create (or truncate) the page file in `vfs` and a cache of at most
    /// `frames` leaves in memory. In the simulator (`sim`), a page that
    /// fails validation is counted ([`FileKind::corrupt_counter`]).
    pub fn open(vfs: &Arc<dyn Vfs>, frames: usize, sim: bool) -> std::io::Result<PageCache> {
        let guard = vfs.lock_database()?; // trust-site:cache.lock
        Self::open_locked(vfs, frames, sim, guard)
    }

    /// Database startup already holds this VFS's lock through recovery.
    pub(crate) fn open_locked(
        vfs: &Arc<dyn Vfs>,
        frames: usize,
        sim: bool,
        guard: DatabaseLock,
    ) -> std::io::Result<PageCache> {
        let file = vfs.create(PAGE_FILE)?;
        let n = frames.clamp(1, SHARDS);
        let (each, extra) = (frames.checked_div(n).unwrap_or(0), frames.checked_rem(n).unwrap_or(0));
        let shards = (0..n)
            .map(|i| {
                let cap = if i < extra { each.saturating_add(1) } else { each };
                Mutex::new(Shard { pool: ShardPool::new(cap), at: HashMap::new() })
            })
            .collect();
        let space = Mutex::new(Space::default());
        Ok(PageCache(Arc::new(Shared {
            file,
            shards,
            space,
            frames,
            window: frames.clamp(1, 1024),
            next: AtomicU64::new(0),
            sim,
            _lock: guard,
        })))
    }
}

impl Pages for PageCache {
    type Page = Page;

    fn store(&self, leaf: Arc<Leaf>) -> Result<Arc<Page>, StorageError> {
        let c = &self.0;
        let pno = c
            .next
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| StorageError::Io)?;
        let mut s = c.shard(pno)?;
        let leaf = match s.pool.put_first(pno, leaf) {
            Ok(()) => return Ok(Arc::new(Page { pno, cache: c.clone() })),
            Err(leaf) => leaf,
        };
        c.make_room(&mut s)?;
        let Shard { pool, at } = &mut *s;
        let clock = pool.clock();
        if let Err(leaf) = clock.put(pno, leaf) {
            let e = c.write(pno, &leaf)?;
            c.record(at, pno, e);
            clock.wrote(pno, &leaf);
        }
        Ok(Arc::new(Page { pno, cache: c.clone() }))
    }

    fn load(&self, r: &LeafRef<Page>) -> Result<Arc<Leaf>, StorageError> {
        let c = &self.0;
        // Numbers and checksums are local to one cache. Check the owner
        // before both the resident hit and the on-disk extent lookup.
        if !Arc::ptr_eq(c, &r.page().cache) {
            return Err(StorageError::Corrupt);
        }
        let pno = r.page().pno;
        let mut s = c.shard(pno)?;
        if let Some(l) = s.pool.get(pno) {
            return Ok(l);
        }
        let e = *s.at.get(&pno).ok_or(StorageError::Corrupt)?;
        let leaf = Arc::new(c.read(r, e).map_err(|e| c.detected(e))?);
        let _ = READS.try_with(|n| n.set(n.get().saturating_add(1)));
        // A failed write-back leaves the victim dirty in its frame; the
        // leaf is then returned without a frame, so a read never fails
        // for want of room.
        if c.make_room(&mut s).is_ok() {
            s.pool.clock().fill(pno, leaf.clone());
        }
        Ok(leaf)
    }
}

impl Drop for Page {
    fn drop(&mut self) {
        let Ok(mut s) = self.cache.shard(self.pno) else {
            return;
        };
        let leaf = s.pool.remove(self.pno);
        let e = s.at.remove(&self.pno);
        drop(s);
        if let Some(e) = e {
            lock(&self.cache.space).free(e);
        }
        drop(leaf);
    }
}
