//! Deterministic simulation of the whole engine.
//!
//! With `Options::sim` the database starts no threads: a connection that
//! would wait steps the commit, log and checkpoint lanes itself, in an
//! order drawn from a seed. One seed drives everything: the SQL workload on
//! several connections (interleaved transactions, pending commits,
//! autocommit statements, explicit and size-triggered checkpoints), the
//! engine's interleaving, injected faults, power cuts, crash images, clean
//! shutdowns and recovery.
//!
//! Faults: in two of three cycles, one I/O operation of the live database
//! fails (a write, a sync, a file create or a page read), or one lane
//! panics at its next I/O after a seeded point ([`clank::sim::lane`]). A
//! client that retries after a conflict waits for the epoch it conflicted
//! with; the test may fail that epoch. Commits sent with
//! `Connection::commit_pending` wait in the commit lane's queue, so the
//! lane decides batches of several transactions, some of which conflict
//! with each other. A write returning an error may have applied nothing,
//! a nonempty prefix or the entire buffer, even before a crash.
//!
//! Corrupt reads: in one of three recoveries, one read of a seeded kind of
//! file returns wrong bytes, and in one of four cycles one page read does.
//! A corrupt read has a flipped bit, or the bytes at another offset of the
//! file, or stale bytes: the ones from before the latest write to them, as
//! if that write was lost. The next read of the same bytes is good, so an
//! open that a corrupt read fails is tried again. One case is left out: a
//! corrupt read of a log that recovery takes for the torn tail of a crash
//! (see [`FaultFile::taken_for_torn`]).
//!
//! Checked against an independent model:
//!   * every statement's outcome and affected-row count, and every read
//!     inside and outside a transaction. A read while commits are in flight
//!     sees the state after a prefix of them in send order;
//!   * serializability: committed writes, replayed on the model in the
//!     order they were sent, make the same statements fail;
//!   * every call returns: a correct answer, or an error that an injected
//!     fault or corrupt read explains. A failed commit leaves the database
//!     failed, and from then on no write commits;
//!   * a corrupt read that fails an open is counted under its kind of file
//!     (`FileKind::corrupt_counter`), and the database opens no file of no
//!     kind;
//!   * recovery gives the acknowledged state, or that state with a prefix,
//!     in send order, of the commits that failed. After a clean shutdown of
//!     a database with no failed commit, exactly the acknowledged state;
//!   * no wait stalls and no error is internal, except a lane's injected
//!     panic;
//!   * the counters ([`clank::sim`]) show that the default seeds reach each
//!     fault, each failure branch of the commit pipeline, the failure exit
//!     of each wait in `checks/waits.txt`, batches of two or more, and the
//!     detection of a corrupt read in each kind of file the database opens;
//!   * the same seed gives the same run.
#![expect(clippy::disallowed_methods, reason = "test driver")]

use crate::common::{gen_op, is_io, read_all, rows_of, Model, Op, SELECT_ALL};
use clank::durability::{file_id, FileKind};
use clank::error::PAGE_CORRUPT;
use clank::vfs::{SimRng, SimVfs, VFile, Vfs};
use clank::{Connection, Database, Error, Options, Output, PendingCommit};
use clank_durable::recovery::pick;
use clank_durable::FileId;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::sync::{Arc, Mutex, Once};

/// The counters that the default seeds must reach, each at least
/// [`MIN_REACH`] times. `cargo xtask lint` checks that each line of
/// `checks/waits.txt` names its `wait.` counters here, and that each
/// `wait.` entry here is named there.
const MUST_REACH: &[&str] = &[
    // The failure exit of each wait in checks/waits.txt.
    "wait.commit.drained",
    "wait.commit.closed",
    "wait.published",
    "wait.checkpoint",
    "wait.log_lane",
    "wait.ck_lane",
    "wait.commit_lane",
    "wait.shutdown",
    // Each failure branch of the commit pipeline.
    "commit.closed",
    "commit.refused",
    "commit.failed",
    "commit.corrupt",
    "log.io",
    "ckpt.image",
    "ckpt.io",
    "ckpt.stopped",
    "ckpt.unwaited",
    "ckpt.poisoned",
    "panic.commit",
    "panic.log",
    "panic.ckpt",
    // Batches of two or more, and a conflict within a batch.
    "batch.multi",
    "batch.conflict",
    // Each injected fault (counted by this test).
    "fault.write",
    "write.prefix",
    "write.complete",
    "fault.sync",
    "fault.create",
    "fault.read",
    "eof.manifest",
    "eof.log",
    "eof.ckpt",
    "length.manifest",
    "length.log",
    "length.ckpt",
    "fault.panic",
    // Each kind of corrupt read (counted by this test).
    "fault.flip",
    "fault.elsewhere",
    "fault.stale",
    // A corrupt read detected in each kind of file
    // (`FileKind::corrupt_counter`). The test checks that each kind of file
    // the database opens has its counter here.
    "corrupt.manifest",
    "corrupt.log",
    "corrupt.ckpt",
    "corrupt.pages",
    // A damaged synced block in a log, found by a later block of the same
    // log (`RFail::LogCut`; counted by this test).
    "corrupt.log_cut",
    // An open after one that a corrupt read of the manifest rolled back
    // (counted by this test).
    "corrupt.rollback_reopened",
];

// ---------------------------------------------------------------- faults

/// The payload of an injected panic.
const INJECTED: &str = "injected lane panic";

/// The lanes, by their thread names.
const LANES: [&str; 3] = ["clank-commit", "clank-log", "clank-ckpt"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Write,
    WriteTo(FileKind),
    /// A file sync or a directory sync.
    Sync,
    Create,
    Read,
    /// Any other operation (never injected).
    Other,
    /// A panic in the named lane, at its next I/O.
    Panic(&'static str),
}

impl Kind {
    fn counter(self) -> &'static str {
        match self {
            Kind::Write | Kind::WriteTo(_) => "fault.write",
            Kind::Sync => "fault.sync",
            Kind::Create => "fault.create",
            Kind::Read => "fault.read",
            Kind::Other => "fault.other",
            Kind::Panic(_) => "fault.panic",
        }
    }
}

/// How a corrupt read differs from the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bad {
    /// One bit is flipped.
    Flip,
    /// The bytes at another offset of the file.
    Elsewhere,
    /// The bytes from before the latest write to them: a lost write.
    Stale,
}

impl Bad {
    fn draw(rng: &mut SimRng) -> Bad {
        [Bad::Flip, Bad::Elsewhere, Bad::Stale][rng.below(3) as usize]
    }

    fn counter(self) -> &'static str {
        match self {
            Bad::Flip => "fault.flip",
            Bad::Elsewhere => "fault.elsewhere",
            Bad::Stale => "fault.stale",
        }
    }
}

/// Each kind of file the database opens.
const KINDS: [FileKind; 4] = [FileKind::Manifest, FileKind::Log, FileKind::Ckpt, FileKind::Pages];

/// The block size of a kind of file: where a read from another offset
/// starts. A new kind of file fails to compile here until the test covers
/// it.
fn block(kind: FileKind) -> u64 {
    match kind {
        FileKind::Manifest | FileKind::Log | FileKind::Ckpt => 4096,
        FileKind::Pages => 512,
    }
}

/// A planned corrupt read: of a file of `kind`, after `skip` reads of that
/// kind.
#[derive(Clone, Copy)]
struct Corrupt {
    kind: FileKind,
    skip: u64,
    bad: Bad,
    /// Picks the bit or the offset.
    r: u64,
}

impl Corrupt {
    fn draw(rng: &mut SimRng, kind: FileKind, skips: u64) -> Corrupt {
        Corrupt { kind, skip: rng.below(skips), bad: Bad::draw(rng), r: rng.next() }
    }
}

#[derive(Clone, Copy, Default)]
enum WriteEffect {
    #[default]
    None,
    Prefix(u64),
    Complete,
}

impl WriteEffect {
    fn bytes(self, len: usize) -> usize {
        match self {
            Self::None => 0,
            Self::Prefix(n) if len > 1 => 1 + n as usize % (len - 1),
            Self::Prefix(_) => 0,
            Self::Complete => len,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cleanup {
    List,
    Remove,
    SyncDir,
}

#[derive(Default)]
struct Faults {
    /// Inject one cleanup failure only after the next successful manifest sync.
    cleanup: Option<Cleanup>,
    switched: bool,
    /// Operations so far.
    ops: u64,
    /// The fault to inject: at the first operation of its kind from
    /// operation `at` on.
    plan: Option<(u64, Kind)>,
    /// Matching operations to let through before injecting the fault.
    skip_matches: u64,
    /// The fault injected.
    fired: Option<Kind>,
    /// Bytes to leave behind when a planned write fails.
    write_effect: WriteEffect,
    applied: Option<&'static str>,
    /// Fail one nonempty recovery read without changing the file size.
    eof: Option<FileKind>,
    early_end: Option<FileKind>,
    /// Understate a nonempty file's length while reads remain truthful.
    short_len: Option<FileKind>,
    understated: Option<FileKind>,
    /// The corrupt read to return.
    corrupt: Option<Corrupt>,
    /// The kind of file a corrupt read was returned from.
    corrupted: Option<FileKind>,
    /// A corrupt read of the manifest made it name an older superblock.
    rolled: bool,
}

/// What the test keeps across the cycles of a scenario.
#[derive(Default)]
struct Past {
    /// For each file, each write since the file was created: its offset
    /// and the bytes it replaced.
    writes: HashMap<String, Vec<(u64, Vec<u8>)>>,
    /// The corrupt-read counter of each kind of file the database opened.
    kinds: BTreeSet<&'static str>,
    /// This test's counts of corrupt reads, by how they are bad.
    counts: BTreeMap<&'static str, u64>,
}

/// A `Vfs` that injects one planned fault and one planned corrupt read.
#[derive(Clone)]
struct FaultVfs {
    inner: SimVfs,
    f: Arc<Mutex<Faults>>,
    past: Arc<Mutex<Past>>,
}

struct FaultFile {
    inner: Arc<dyn VFile>,
    f: Arc<Mutex<Faults>>,
    name: String,
    kind: FileKind,
    /// The file system, to read other files.
    fs: SimVfs,
    past: Arc<Mutex<Past>>,
}

/// Count an operation of `kind`, and fail it if it is the planned fault.
fn tick(f: &Mutex<Faults>, kind: Kind) -> io::Result<()> {
    let mut g = f.lock().unwrap();
    g.ops += 1;
    let Some((at, want)) = g.plan else { return Ok(()) };
    let hit = match want {
        Kind::Panic(lane) => clank::sim::lane() == Some(lane),
        Kind::Write => matches!(kind, Kind::WriteTo(_)),
        k => k == kind,
    };
    if g.ops < at || !hit {
        return Ok(());
    }
    if g.skip_matches > 0 {
        g.skip_matches -= 1;
        return Ok(());
    }
    g.plan = None;
    g.fired = Some(want);
    drop(g);
    if let Kind::Panic(_) = want {
        std::panic::panic_any(INJECTED);
    }
    Err(io::Error::other("injected fault"))
}

impl FaultVfs {
    fn cleanup(&self, op: Cleanup) -> io::Result<()> {
        let mut f = self.f.lock().unwrap();
        if f.switched && f.cleanup == Some(op) {
            if f.skip_matches == 0 {
                f.cleanup = None;
                return Err(io::Error::other("injected cleanup failure"));
            }
            f.skip_matches -= 1;
        }
        Ok(())
    }

    fn new(inner: SimVfs, past: &Arc<Mutex<Past>>) -> FaultVfs {
        FaultVfs { inner, f: Arc::default(), past: past.clone() }
    }

    /// The kind of the file `name`, which the database opens. Every file it
    /// opens must have one, so that its reads are corrupted here and their
    /// detection is counted.
    fn kind(&self, name: &str) -> FileKind {
        let k = FileKind::of(name).unwrap_or_else(|| panic!("the database opened {name}, a file of no FileKind"));
        self.past.lock().unwrap().kinds.insert(k.corrupt_counter());
        k
    }

    fn wrap(&self, name: &str, kind: FileKind, f: Arc<dyn VFile>) -> Arc<dyn VFile> {
        Arc::new(FaultFile {
            inner: f,
            f: self.f.clone(),
            name: name.to_string(),
            kind,
            fs: self.inner.clone(),
            past: self.past.clone(),
        })
    }
}

impl Vfs for FaultVfs {
    fn lock_database(&self) -> io::Result<clank::vfs::DatabaseLock> {
        self.inner.lock_database()
    }

    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        let kind = self.kind(name);
        Ok(self.wrap(name, kind, self.inner.open(name)?))
    }
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        let kind = self.kind(name);
        tick(&self.f, Kind::Create)?;
        let f = self.inner.create(name)?;
        self.past.lock().unwrap().writes.remove(name);
        Ok(self.wrap(name, kind, f))
    }
    fn exists(&self, name: &str) -> bool {
        self.inner.exists(name)
    }
    fn remove(&self, name: &str) -> io::Result<()> {
        tick(&self.f, Kind::Other)?;
        self.cleanup(Cleanup::Remove)?;
        self.inner.remove(name)?;
        self.past.lock().unwrap().writes.remove(name);
        Ok(())
    }
    fn list(&self) -> io::Result<Vec<String>> {
        self.cleanup(Cleanup::List)?;
        self.inner.list()
    }
    fn sync_dir(&self) -> io::Result<()> {
        tick(&self.f, Kind::Sync)?;
        self.cleanup(Cleanup::SyncDir)?;
        self.inner.sync_dir()
    }
}

/// The bytes of the file `name`; none if it does not exist.
fn contents(fs: &SimVfs, name: &str) -> Vec<u8> {
    let Ok(f) = fs.open(name) else { return Vec::new() };
    f.read_all().unwrap_or_default()
}

impl FaultFile {
    /// Whether recovery would take `out`, read at `off` in place of the
    /// bytes of this file, for the torn tail of a crash: this is a log, its
    /// records stop earlier with `out`, no valid block after them was
    /// written when more blocks were synced ([`clank_wal::tail_witness`]),
    /// and no later log holds a record. Then recovery loses the records
    /// past the bad block without an error. Each later batch of the log
    /// shows the bad block, so it is in the last batch of the last log
    /// with records (DESIGN.md, "Corrupt reads").
    fn taken_for_torn(&self, off: u64, out: &[u8]) -> bool {
        let Some(FileId::Log(g)) = file_id(&self.name) else { return false };
        let good = contents(&self.fs, &self.name);
        let mut bad = good.clone();
        let at = off as usize;
        bad[at..at + out.len()].copy_from_slice(out);
        let n = clank_wal::recover(g, &bad).1;
        if n >= clank_wal::recover(g, &good).1 || clank_wal::tail_witness(g, &bad, n).is_some() {
            return false;
        }
        let names = self.fs.list().unwrap_or_default();
        !names.iter().any(|n| match file_id(n) {
            Some(FileId::Log(h)) if h > g => !clank_wal::recover(h, &contents(&self.fs, n)).0.is_empty(),
            _ => false,
        })
    }

    /// The planned corrupt read, if this read of `n` bytes may be it. The
    /// plan is used up only when [`FaultFile::corrupt`] returns bad bytes.
    fn planned(&self, n: usize) -> Option<Corrupt> {
        let mut g = self.f.lock().unwrap();
        let c = g.corrupt?;
        if c.kind != self.kind || n == 0 {
            return None;
        }
        if c.skip > 0 {
            g.corrupt = Some(Corrupt { skip: c.skip - 1, ..c });
            return None;
        }
        Some(c)
    }

    /// The bytes at another block of the file, in place of `good` read at
    /// `off`.
    fn elsewhere(&self, r: u64, off: u64, good: &[u8]) -> Option<Vec<u8>> {
        let b = block(self.kind);
        let data = contents(&self.fs, &self.name);
        let blocks = data.len() as u64 / b;
        if blocks < 2 {
            return None;
        }
        let mut at = r % blocks * b;
        if at == off {
            at = (at + b) % (blocks * b);
        }
        let mut out = vec![0u8; good.len()];
        let from = &data[at as usize..];
        let k = out.len().min(from.len());
        out[..k].copy_from_slice(&from[..k]);
        (out != good).then_some(out)
    }

    /// `good`, read at `off`, with the bytes that the latest write to them
    /// replaced.
    fn stale(&self, off: u64, good: &[u8]) -> Option<Vec<u8>> {
        let past = self.past.lock().unwrap();
        let end = off + good.len() as u64;
        let (at, old) =
            past.writes.get(&self.name)?.iter().rev().find(|(w, old)| *w < end && w + old.len() as u64 > off)?;
        let mut out = good.to_vec();
        for (p, b) in (*at..).zip(old) {
            if (off..end).contains(&p) {
                out[(p - off) as usize] = *b;
            }
        }
        (out != good).then_some(out)
    }

    /// `good` with one bit flipped. In the manifest, in the part of a slot
    /// that its checksum covers.
    fn flip(&self, r: u64, good: &[u8]) -> Vec<u8> {
        let n = good.len() as u64;
        let pos = match self.kind {
            FileKind::Manifest => r % 2 * 4096 + r / 2 % 52,
            _ => r % n,
        };
        let mut out = good.to_vec();
        out[pos.min(n - 1) as usize] ^= 1 << (r / 128 % 8);
        out
    }

    /// Corrupt `buf`, the bytes read at `off`, as `c` plans. Not if
    /// recovery would take the bad bytes for the torn tail of a crash: then
    /// the read is good, and the plan stays for a later read.
    fn corrupt(&self, c: Corrupt, off: u64, buf: &mut [u8]) {
        let good = buf.to_vec();
        let (bad, out) = match c.bad {
            Bad::Elsewhere => (Bad::Elsewhere, self.elsewhere(c.r, off, &good)),
            Bad::Stale => (Bad::Stale, self.stale(off, &good)),
            Bad::Flip => (Bad::Flip, None),
        };
        let (bad, out) = match out {
            Some(out) => (bad, out),
            None => (Bad::Flip, self.flip(c.r, &good)),
        };
        if self.taken_for_torn(off, &out) {
            *self.past.lock().unwrap().counts.entry("skip.torn_tail").or_default() += 1;
            return;
        }
        {
            let mut g = self.f.lock().unwrap();
            g.corrupt = None;
            g.corrupted = Some(self.kind);
        }
        buf.copy_from_slice(&out);
        *self.past.lock().unwrap().counts.entry(bad.counter()).or_default() += 1;
        if self.kind == FileKind::Manifest && off == 0 {
            let now = pick(&out);
            if now.is_some() && now != pick(&good) {
                self.f.lock().unwrap().rolled = true;
            }
        }
    }
}

impl VFile for FaultFile {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        tick(&self.f, Kind::Read)?;
        let n = self.inner.read_at(off, buf)?;
        {
            let mut g = self.f.lock().unwrap();
            if g.eof == Some(self.kind) && n > 0 {
                g.early_end = g.eof.take();
                return Ok(0);
            }
        }
        if let Some(c) = self.planned(n) {
            self.corrupt(c, off, &mut buf[..n]);
        }
        Ok(n)
    }
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        let result = tick(&self.f, Kind::WriteTo(self.kind));
        let len = data.len();
        let data = if result.is_err() {
            let n = self.f.lock().unwrap().write_effect.bytes(len);
            if n == 0 {
                return result;
            }
            &data[..n]
        } else {
            data
        };
        let mut old = vec![0u8; data.len()];
        let _ = self.inner.read_at(off, &mut old);
        self.inner.write_at(off, data)?;
        self.past.lock().unwrap().writes.entry(self.name.clone()).or_default().push((off, old));
        if result.is_err() {
            self.f.lock().unwrap().applied = Some(if data.len() < len { "write.prefix" } else { "write.complete" });
        }
        result
    }
    fn sync(&self) -> io::Result<()> {
        tick(&self.f, Kind::Sync)?;
        self.inner.sync()?;
        if self.kind == FileKind::Manifest {
            let mut f = self.f.lock().unwrap();
            f.switched = f.cleanup.is_some();
        }
        Ok(())
    }
    fn len(&self) -> io::Result<u64> {
        let n = self.inner.len()?;
        let mut g = self.f.lock().unwrap();
        if n > 0 && g.short_len == Some(self.kind) {
            g.understated = g.short_len.take();
            return Ok(n.saturating_sub(4096));
        }
        Ok(n)
    }
}

/// Keep injected panics out of the test output; report any other.
fn quiet_injected_panics() {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if info.payload().downcast_ref::<&str>() != Some(&INJECTED) {
                prev(info);
            }
        }));
    });
}

// ---------------------------------------------------------------- the run

#[derive(Default)]
struct Stats {
    crashes: u64,
    clean: u64,
    commits: u64,
    txn_commits: u64,
    conflicts: u64,
    checkpoints: u64,
    checkpoints_failed: u64,
    auto_rotations: u64,
    pending_won: u64,
    pending_lost: u64,
    /// Opens that a corrupt read failed.
    detected: u64,
    /// Opens that a corrupt read of the manifest rolled back.
    rollbacks: u64,
    /// The corrupt-read counter of each kind of file the database opened.
    opened: BTreeSet<&'static str>,
    /// The engine's counters and this test's, over every seed.
    counts: BTreeMap<&'static str, u64>,
}

/// A fingerprint of a run's observable outcomes.
struct Trace(u64);

impl Trace {
    fn note(&mut self, x: u64) {
        self.0 = (self.0 ^ x).wrapping_mul(0x0100_0000_01b3);
    }
}

/// An open transaction: its snapshot, its view of the table and its
/// statements, with whether each succeeded.
struct Open {
    snap: Model,
    view: Model,
    ops: Vec<(Op, bool)>,
}

struct Conn {
    c: Connection,
    txn: Option<Open>,
}

/// A commit or a read whose outcome is not yet checked, in send order.
/// `late`: sent after the test saw the database fail.
enum Flight {
    /// A transaction's commit, with its handle until its outcome is taken.
    Txn { t: Open, late: bool, p: Option<PendingCommit>, r: Option<Result<(), Error>> },
    /// An autocommit statement and its result.
    Auto { op: Op, late: bool, r: Result<Output, Error> },
    /// A read of the table outside a transaction, or the snapshot of a
    /// transaction begun before the commits sent earlier were checked.
    Read { late: bool, r: Result<Model, Error> },
}

/// Apply `op` to `m`: the rows it affects, or `None` if it must fail.
fn affected(op: &Op, m: &mut Model) -> Option<u64> {
    let n = match op {
        Op::Insert(..) => 1,
        Op::Update { lo, hi, .. } | Op::Delete { lo, hi } => m.range(*lo..=*hi).count() as u64,
    };
    op.apply(m).then_some(n)
}

/// One cycle's live database and what the test knows of it.
struct Cycle<'a> {
    seed: u64,
    db: &'a Database,
    vfs: &'a SimVfs,
    faults: &'a Mutex<Faults>,
    /// The power fails once the file system has done this many operations.
    cut_at: Option<u64>,
    /// The database has failed (seen by a probe).
    dead: bool,
    /// A write commit failed in this cycle.
    errored: bool,
    flights: Vec<Flight>,
}

impl Cycle<'_> {
    /// Whether `e` is an error that the injected faults explain. Panics on
    /// an error that nothing explains, and on an internal error other than
    /// a lane's injected panic.
    fn io(&self, e: &Error) -> bool {
        let (fired, corrupted) = {
            let g = self.faults.lock().unwrap();
            (g.fired, g.corrupted)
        };
        let panicked = matches!(fired, Some(Kind::Panic(_)));
        let seed = self.seed;
        let ok = match e {
            Error::Io(m) if m.contains("internal") => {
                assert!(panicked && m.contains("panicked"), "seed {seed}: {m}");
                true
            },
            Error::Closed => {
                assert!(panicked, "seed {seed}: closed, and no lane panicked");
                true
            },
            Error::Corrupt(m) => {
                assert!(
                    corrupted == Some(FileKind::Pages) && m == PAGE_CORRUPT,
                    "seed {seed}: {m}, and no page read was corrupt"
                );
                true
            },
            e => is_io(e),
        };
        let cut = self.cut_at.is_some_and(|c| self.vfs.ops() >= c);
        assert!(!ok || fired.is_some() || corrupted.is_some() || cut, "seed {seed}: {e}, and no fault was injected");
        ok
    }

    /// Whether the database has failed: a failed database refuses `BEGIN`.
    fn probe(&mut self) -> bool {
        if !self.dead {
            self.dead = self.db.connect().execute("BEGIN").is_err();
        }
        self.dead
    }

    /// Take every outcome (in a random order), then check them in send
    /// order. `model` is the acknowledged state; `cands` the states that
    /// recovery may give instead.
    fn settle(&mut self, rng: &mut SimRng, tr: &mut Trace, model: &mut Model, cands: &mut Cands, st: &mut Stats) {
        let mut todo: Vec<usize> = (0..self.flights.len()).collect();
        while !todo.is_empty() {
            let i = todo.swap_remove(rng.below(todo.len() as u64) as usize);
            if let Some(Flight::Txn { p, r, .. }) = self.flights.get_mut(i) {
                if let Some(p) = p.take() {
                    *r = Some(p.outcome());
                }
            }
        }
        let seed = self.seed;
        // The acknowledged states that a statement may have read: the model
        // after each earlier commit, in send order. A failed commit's state
        // may be published too (it is durable, and then the database fails
        // before it is acknowledged): a candidate.
        let mut states = vec![model.clone()];
        let seen =
            |states: &[Model], cands: &Cands, ok: &dyn Fn(&Model) -> bool| states.iter().chain(&cands.states).any(ok);
        for f in std::mem::take(&mut self.flights) {
            match f {
                Flight::Txn { t, late, r, .. } => {
                    let r = r.expect("taken");
                    let wrote = t.view != t.snap;
                    let mut after = model.clone();
                    let same = t.ops.iter().all(|(op, ok)| op.apply(&mut after) == *ok);
                    match r {
                        Ok(()) if !wrote => tr.note(1),
                        Ok(()) => {
                            assert!(!late && !self.errored, "seed {seed}: a write committed after a failure");
                            assert!(same, "seed {seed}: not serializable: {:?}", t.ops);
                            *model = after;
                            states.push(model.clone());
                            st.commits += 1;
                            st.txn_commits += 1;
                            tr.note(2);
                        },
                        Err(Error::Conflict) => {
                            st.conflicts += 1;
                            tr.note(3);
                        },
                        Err(e) if self.io(&e) => {
                            tr.note(6);
                            assert!(self.probe(), "seed {seed}: a commit failed ({e}), and the database did not");
                            if wrote && !late {
                                self.errored = true;
                                cands.extend(model, |c| t.ops.iter().all(|(op, ok)| op.apply(c) == *ok));
                            }
                        },
                        Err(e) => panic!("seed {seed}: COMMIT -> {e}"),
                    }
                },
                Flight::Auto { op, late, r } => match r {
                    Ok(Output::Affected(n)) if n > 0 => {
                        // A write: it commits in send order.
                        assert!(!self.errored, "seed {seed}: a write committed after a failure");
                        let mut after = model.clone();
                        assert_eq!(affected(&op, &mut after), Some(n), "seed {seed}: {op:?} in send order");
                        *model = after;
                        states.push(model.clone());
                        st.commits += 1;
                        tr.note(4);
                    },
                    Ok(Output::Affected(_)) => {
                        // Read only: it commits at its snapshot.
                        let read = seen(&states, cands, &|s| affected(&op, &mut s.clone()) == Some(0));
                        assert!(read, "seed {seed}: {op:?} changed no row in any state it could read");
                        tr.note(5);
                    },
                    Err(Error::Constraint(_)) => {
                        let read = seen(&states, cands, &|s| affected(&op, &mut s.clone()).is_none());
                        assert!(read, "seed {seed}: {op:?} failed in every state it could read");
                        tr.note(7);
                    },
                    Err(Error::Conflict) => {
                        st.conflicts += 1;
                        tr.note(9);
                    },
                    Err(e) if self.io(&e) => {
                        tr.note(8);
                        // It failed in its statement (nothing sent), or in
                        // its commit, which fails the database.
                        if self.probe() && !late {
                            self.errored = true;
                            cands.extend(model, |c| op.apply(c));
                        }
                    },
                    other => panic!("seed {seed}: {op:?} -> {other:?}"),
                },
                Flight::Read { late, r } => match r {
                    Ok(rows) => {
                        assert!(!late, "seed {seed}: a read after a failure");
                        let read = seen(&states, cands, &|s| *s == rows);
                        assert!(read, "seed {seed}: a read saw a state that no prefix of the commits gives: {rows:?}");
                        tr.note(10);
                    },
                    Err(e) if self.io(&e) => {
                        // A failed page read, or a failed database.
                        self.probe();
                        tr.note(11);
                    },
                    Err(e) => panic!("seed {seed}: read -> {e}"),
                },
            }
        }
    }

    /// `BEGIN` on `conn`. After a settle, the snapshot is the model.
    /// Otherwise it can be any state that the commits sent so far give: the
    /// test reads it in the transaction and checks it at the next settle.
    fn begin(&mut self, conn: &mut Conn, model: &Model, settled: bool) {
        let seed = self.seed;
        let late = self.dead;
        match conn.c.execute("BEGIN") {
            Ok(_) => {
                assert!(!late, "seed {seed}: BEGIN after a failure");
                let snap = if settled {
                    model.clone()
                } else {
                    match conn.c.query(SELECT_ALL, &[]) {
                        Ok(r) => {
                            let rows = rows_of(r);
                            self.flights.push(Flight::Read { late, r: Ok(rows.clone()) });
                            rows
                        },
                        Err(e) if self.io(&e) => {
                            conn.c.execute("ROLLBACK").unwrap();
                            self.probe();
                            return;
                        },
                        Err(e) => panic!("seed {seed}: read -> {e}"),
                    }
                };
                conn.txn = Some(Open { snap: snap.clone(), view: snap, ops: Vec::new() });
            },
            Err(e) if self.io(&e) => assert!(self.probe(), "seed {seed}: BEGIN failed ({e})"),
            Err(e) => panic!("seed {seed}: BEGIN -> {e}"),
        }
    }
}

/// The states that recovery may give besides the acknowledged one. The
/// failed write commits that are durable are a prefix of them in send
/// order: `states` holds the state after each one in turn. The chain is
/// `open` until a failed commit could not have committed (replayed, its
/// statements give other outcomes); then no later one did either.
struct Cands {
    states: Vec<Model>,
    open: bool,
}

impl Cands {
    fn new() -> Cands {
        Cands { states: Vec::new(), open: true }
    }

    /// A failed write commit: add the state it leaves after the ones before
    /// it. `apply` replays it on a state; `false` if it could not commit.
    fn extend(&mut self, model: &Model, apply: impl FnOnce(&mut Model) -> bool) {
        if !self.open {
            return;
        }
        let mut c = self.states.last().unwrap_or(model).clone();
        if apply(&mut c) {
            self.states.push(c);
        } else {
            self.open = false;
        }
    }
}

/// After recovery: the state is the acknowledged one or a candidate.
fn recovered(seed: u64, cycle: u64, got: Model, model: &mut Model, cands: &Cands, st: &mut Stats) {
    let v = &cands.states;
    if got == *model {
        if !v.is_empty() {
            st.pending_lost += 1;
        }
    } else if v.contains(&got) {
        st.pending_won += 1;
        *model = got;
    } else {
        panic!(
            "seed {seed} cycle {cycle}: recovered state is neither the acknowledged state nor a failed commit's\n\
             acked: {model:?}\ncandidates: {v:?}\ngot:   {got:?}"
        );
    }
}

/// Open the database on `fv`, and the number of records it replayed. An
/// open that a corrupt read fails must have counted it under its kind of
/// file; it is tried again, and the next read is good. An open that a
/// corrupt read of the manifest rolled back to an older superblock is
/// also tried again: its recovery removed the newer checkpoint, and with
/// the manifest read well, the database must open to the same state.
fn open(seed: u64, cycle: u64, fv: &FaultVfs, opts: &Options, st: &mut Stats) -> (Database, u64) {
    let counts = || KINDS.map(|k| clank::sim::counted(k.corrupt_counter()));
    // The state of an open that a corrupt read of the manifest rolled back.
    let mut rolled_to: Option<Model> = None;
    loop {
        let before = counts();
        let r = Database::open_info(Arc::new(fv.clone()), opts.clone());
        let understated = fv.f.lock().unwrap().understated.take();
        if let Some(kind) = understated {
            assert!(
                matches!(r, Err(Error::Io(_))),
                "seed {seed} cycle {cycle}: short length on {kind:?} must fail open"
            );
            let counter = match kind {
                FileKind::Log => "length.log",
                FileKind::Manifest => "length.manifest",
                FileKind::Ckpt => "length.ckpt",
                FileKind::Pages => unreachable!(),
            };
            *st.counts.entry(counter).or_default() += 1;
            continue;
        }
        let early_end = fv.f.lock().unwrap().early_end.take();
        if let Some(kind) = early_end {
            assert!(matches!(r, Err(Error::Io(_))), "seed {seed} cycle {cycle}: EOF on {kind:?} must fail open");
            let counter = match kind {
                FileKind::Log => "eof.log",
                FileKind::Manifest => "eof.manifest",
                FileKind::Ckpt => "eof.ckpt",
                FileKind::Pages => unreachable!(),
            };
            *st.counts.entry(counter).or_default() += 1;
            continue;
        }
        let (corrupted, rolled) = {
            let mut g = fv.f.lock().unwrap();
            (g.corrupted.take(), std::mem::take(&mut g.rolled))
        };
        let rose: Vec<FileKind> = KINDS
            .into_iter()
            .zip(counts().into_iter().zip(before))
            .filter(|(_, (a, b))| a != b)
            .map(|(k, _)| k)
            .collect();
        match r {
            Ok((db, info)) => {
                assert!(rose.is_empty(), "seed {seed} cycle {cycle}: opened, and counted a corrupt read in {rose:?}");
                if let Some(s) = rolled_to.take() {
                    assert_eq!(read_all(&db), s, "seed {seed} cycle {cycle}: the open after a rollback");
                    *st.counts.entry("corrupt.rollback_reopened").or_default() += 1;
                }
                if rolled {
                    st.rollbacks += 1;
                    rolled_to = Some(read_all(&db));
                    continue;
                }
                return (db, info.replayed_records);
            },
            Err(Error::Corrupt(m)) if corrupted.is_some() => {
                let one = counts().into_iter().zip(before).all(|(a, b)| a - b <= 1);
                assert!(
                    one && rose == corrupted.into_iter().collect::<Vec<_>>(),
                    "seed {seed} cycle {cycle}: a corrupt read of the {corrupted:?} failed the open ({m}), counted in {rose:?}"
                );
                st.detected += 1;
                if m.contains("blocks were synced") {
                    *st.counts.entry("corrupt.log_cut").or_default() += 1;
                }
            },
            Err(e) => panic!("seed {seed} cycle {cycle}: recovery failed: {e}"),
        }
    }
}

/// One seeded run: several cycles of work, each ending in a crash or a
/// clean shutdown, then recovery. Returns the run's fingerprint.
fn scenario(seed: u64, st: &mut Stats) -> u64 {
    let past = Arc::new(Mutex::new(Past::default()));
    let tr = cycles(seed, st, &past);
    let past = past.lock().unwrap();
    st.opened.extend(&past.kinds);
    for (k, v) in &past.counts {
        *st.counts.entry(k).or_default() += v;
    }
    tr
}

fn cycles(seed: u64, st: &mut Stats, past: &Arc<Mutex<Past>>) -> u64 {
    quiet_injected_panics();
    let mut rng = SimRng::new(seed);
    let opts = Options {
        checkpoint_bytes: match rng.below(3) {
            0 => u64::MAX,
            1 => 256 + rng.below(1024),
            _ => 2048 + rng.below(16384),
        },
        max_batch: 1 + rng.below(4) as usize,
        history_epochs: 2 + rng.below(64) as usize,
        sim: Some(rng.next()),
        // A buffer pool smaller than the data: leaves go through the page file.
        pool_pages: (seed % 4) as usize,
        ..Options::default()
    };
    let mut tr = Trace(0xcbf2_9ce4_8422_2325);
    let mut vfs = SimVfs::new();
    let mut model: Model = BTreeMap::new();
    let mut cands = Cands::new();
    let mut created = false;

    for cycle in 0..5 {
        let fvfs = FaultVfs::new(vfs.clone(), past);
        let faults = fvfs.f.clone();
        if created && rng.below(3) == 0 {
            let kind = KINDS[rng.below(KINDS.len() as u64) as usize];
            faults.lock().unwrap().corrupt = Some(Corrupt::draw(&mut rng, kind, 2));
        }
        // Preserve the seeded workload and existing corrupt-read schedule.
        // Retry the same intact disk and check the recovered model below.
        if created && faults.lock().unwrap().corrupt.is_none() {
            let slot = seed.wrapping_add(cycle) % 9;
            faults.lock().unwrap().short_len = match slot {
                3 => Some(FileKind::Manifest),
                4 => Some(FileKind::Log),
                5 => Some(FileKind::Ckpt),
                _ => None,
            };
            faults.lock().unwrap().eof = match slot {
                0 => Some(FileKind::Manifest),
                1 => Some(FileKind::Log),
                2 => Some(FileKind::Ckpt),
                _ => None,
            };
        }
        let (db, replayed) = open(seed, cycle, &fvfs, &opts, st);
        faults.lock().unwrap().eof = None;
        faults.lock().unwrap().short_len = None;
        faults.lock().unwrap().corrupt = None;
        tr.note(replayed);
        if created {
            recovered(seed, cycle, read_all(&db), &mut model, &cands, st);
        } else {
            // Table creation is itself a commit; make it before any fault.
            db.connect().execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
            created = true;
        }
        cands = Cands::new();
        if cycle == 4 {
            break;
        }
        faults.lock().unwrap().corrupt = (rng.below(4) == 0).then(|| Corrupt::draw(&mut rng, FileKind::Pages, 50));

        // Preserve the existing seed's workload and scheduling draws.
        faults.lock().unwrap().write_effect = match seed.wrapping_add(cycle) % 3 {
            0 => WriteEffect::None,
            1 => WriteEffect::Prefix(SimRng::new(seed.rotate_left(32) ^ cycle).next()),
            _ => WriteEffect::Complete,
        };
        if rng.below(3) != 0 {
            let at = faults.lock().unwrap().ops + rng.below(200);
            let kind = match rng.below(7) {
                0 => Kind::Write,
                1 => Kind::Sync,
                2 => Kind::Create,
                3 => Kind::Read,
                k => Kind::Panic(LANES[k as usize - 4]),
            };
            faults.lock().unwrap().plan = Some((at, kind));
        }
        let power_cut = rng.below(3) == 0;
        let cut_at = power_cut.then(|| {
            let n = 1 + rng.below(120);
            vfs.fail_after(n);
            vfs.ops() + n
        });
        let mut cy = Cycle {
            seed,
            db: &db,
            vfs: &vfs,
            faults: &faults,
            cut_at,
            dead: false,
            errored: false,
            flights: Vec::new(),
        };
        let mut conns: Vec<Conn> = (0..1 + rng.below(4)).map(|_| Conn { c: db.connect(), txn: None }).collect();
        let mut log_bytes = db.log_bytes();
        for _ in 0..1 + rng.below(100) {
            let i = rng.below(conns.len() as u64) as usize;
            let conn = &mut conns[i];
            let action = rng.below(17);
            tr.note(action);
            if action == 0 {
                // Explicit checkpoint. Failure loses nothing.
                let dead = cy.dead;
                match db.checkpoint() {
                    Ok(()) => {
                        assert!(!dead, "seed {seed}: a checkpoint after a failure");
                        st.checkpoints += 1;
                    },
                    Err(e) if cy.io(&e) => {
                        cy.probe();
                        st.checkpoints_failed += 1;
                    },
                    Err(e) => panic!("seed {seed}: checkpoint -> {e}"),
                }
            } else if let Some(mut t) = conn.txn.take() {
                match action {
                    1..=7 => {
                        let op = gen_op(&mut rng);
                        let (sql, params) = op.sql();
                        let mut view = t.view.clone();
                        let want = affected(&op, &mut view);
                        match conn.c.execute_with(&sql, &params) {
                            Ok(Output::Affected(n)) => {
                                assert_eq!(Some(n), want, "seed {seed}: {op:?} in a transaction");
                                t.view = view;
                                tr.note(n);
                            },
                            Err(Error::Constraint(_)) => assert!(want.is_none(), "seed {seed}: {op:?} failed"),
                            Err(e) if cy.io(&e) => {
                                // A page read or write failed: give up the transaction.
                                conn.c.execute("ROLLBACK").unwrap();
                                cy.probe();
                                continue;
                            },
                            other => panic!("seed {seed}: {op:?} -> {other:?}"),
                        }
                        t.ops.push((op, want.is_some()));
                        conn.txn = Some(t);
                    },
                    8 => {
                        match conn.c.query(SELECT_ALL, &[]) {
                            Ok(r) => assert_eq!(rows_of(r), t.view, "seed {seed}: a transaction's read differs"),
                            Err(e) if cy.io(&e) => {},
                            Err(e) => panic!("seed {seed}: read -> {e}"),
                        }
                        conn.txn = Some(t);
                    },
                    9 => {
                        conn.c.execute("ROLLBACK").unwrap();
                    },
                    10..=12 => {
                        // Commit and wait. Its outcome is checked with the
                        // commits sent before it.
                        let late = cy.dead;
                        let r = conn.c.execute("COMMIT").map(|_| ());
                        let conflict = matches!(r, Err(Error::Conflict));
                        cy.flights.push(Flight::Txn { t, late, p: None, r: Some(r) });
                        if conflict && rng.below(2) == 0 {
                            // Retry at once. The new snapshot waits for the
                            // epoch the commit conflicted with; perhaps fail
                            // that epoch.
                            let mut g = faults.lock().unwrap();
                            if g.fired.is_none() && rng.below(4) != 0 {
                                let kind = [Kind::Write, Kind::Sync, Kind::Panic("clank-log")][rng.below(3) as usize];
                                g.plan = Some((g.ops, kind));
                            }
                            drop(g);
                            cy.begin(conn, &model, false);
                        }
                    },
                    _ => {
                        // Commit without waiting.
                        let late = cy.dead;
                        let p =
                            conn.c.commit_pending().unwrap_or_else(|e| panic!("seed {seed}: commit_pending -> {e}"));
                        cy.flights.push(Flight::Txn { t, late, p: Some(p), r: None });
                    },
                }
            } else {
                match action {
                    1..=4 => {
                        let settled = rng.below(2) == 0;
                        if settled {
                            cy.settle(&mut rng, &mut tr, &mut model, &mut cands, st);
                        }
                        cy.begin(conn, &model, settled);
                    },
                    5 => {
                        // A read: of the model after a settle, else of a
                        // state that the commits sent so far give.
                        if rng.below(2) == 0 {
                            cy.settle(&mut rng, &mut tr, &mut model, &mut cands, st);
                        }
                        let late = cy.dead;
                        let r = conn.c.query(SELECT_ALL, &[]).map(rows_of);
                        cy.flights.push(Flight::Read { late, r });
                    },
                    _ => {
                        // Autocommit: it commits after the pending commits.
                        let op = gen_op(&mut rng);
                        let (sql, params) = op.sql();
                        let late = cy.dead;
                        let r = conn.c.execute_with(&sql, &params);
                        assert!(!late || r.is_err(), "seed {seed}: {op:?} ran after a failure");
                        cy.flights.push(Flight::Auto { op, late, r });
                        cy.settle(&mut rng, &mut tr, &mut model, &mut cands, st);
                    },
                }
            }
            let now = db.log_bytes();
            if now < log_bytes && action != 0 {
                // Rotated by the size trigger, not by an explicit checkpoint.
                st.auto_rotations += 1;
            }
            log_bytes = now;
        }
        cy.settle(&mut rng, &mut tr, &mut model, &mut cands, st);
        let failed = cy.errored;
        tr.note(db.epoch());
        tr.note(vfs.ops());
        if let Some(counter) = faults.lock().unwrap().applied {
            *st.counts.entry(counter).or_default() += 1;
        }
        if let Some(k) = faults.lock().unwrap().fired {
            *st.counts.entry(k.counter()).or_default() += 1;
        }

        if !power_cut && rng.below(2) == 0 {
            // Clean shutdown: everything acknowledged is on disk, and
            // nothing else, unless a commit failed.
            drop(conns);
            drop(db);
            vfs = vfs.crash_image(rng.next());
            st.clean += 1;
            let fv = FaultVfs::new(vfs.clone(), past);
            let (db, _) = open(seed, cycle, &fv, &opts, st);
            let got = read_all(&db);
            if !failed {
                assert_eq!(got, model, "seed {seed} cycle {cycle}: state after a clean shutdown");
            }
            recovered(seed, cycle, got, &mut model, &cands, st);
        } else {
            // Crash: an image of the running system.
            let image = vfs.crash_image(rng.next());
            drop(conns);
            drop(db);
            vfs = image;
            st.crashes += 1;
        }
    }
    tr.0
}

/// The seeds of a default run. A run takes about 1.7 ms per seed.
const DEFAULT_SEEDS: u64 = 3000;

/// How many times the default seeds must reach each counter of
/// [`MUST_REACH`]. A counter that the seeds reach only once or twice goes to
/// zero when an unrelated change shifts the random stream, and fails that
/// change. With this margin, a change that makes a branch rare fails here,
/// in the change that made it rare. The rarest counter, `wait.published`,
/// is reached 34 times.
const MIN_REACH: u64 = 5;

fn seeds() -> u64 {
    std::env::var("CLANK_SIM_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(DEFAULT_SEEDS)
}

#[test]
fn simulation_matches_model() {
    let n = seeds();
    let mut st = Stats::default();
    let _ = clank::sim::take_counts();
    for seed in 0..n {
        scenario(seed, &mut st);
        let counts = clank::sim::take_counts();
        assert!(!counts.keys().any(|k| k.starts_with("internal.")), "seed {seed}: {counts:?}");
        for (k, v) in counts {
            *st.counts.entry(k).or_default() += v;
        }
    }
    eprintln!(
        "simulation: {n} seeds, {} crashes, {} clean shutdowns, {} commits ({} multi-statement), {} conflicts, \
         {} checkpoints ({} failed), {} size-triggered rotations, failed commit survived {} / lost {}, \
         {} opens failed by a corrupt read, {} rolled back\ncounters: {:?}",
        st.crashes,
        st.clean,
        st.commits,
        st.txn_commits,
        st.conflicts,
        st.checkpoints,
        st.checkpoints_failed,
        st.auto_rotations,
        st.pending_won,
        st.pending_lost,
        st.detected,
        st.rollbacks,
        st.counts,
    );
    assert!(st.crashes > 0 && st.clean > 0 && st.conflicts > 0 && st.auto_rotations > 0);
    let uncovered: Vec<&str> = st.opened.iter().copied().filter(|c| !MUST_REACH.contains(c)).collect();
    assert!(
        uncovered.is_empty(),
        "the database opened kinds of file whose counters are not in MUST_REACH: {uncovered:?}"
    );
    // The margin scales with the number of seeds, and is at least one.
    let min = (MIN_REACH * n / DEFAULT_SEEDS).max(1);
    let rare: Vec<(&str, u64)> =
        MUST_REACH.iter().map(|&c| (c, st.counts.get(c).copied().unwrap_or(0))).filter(|&(_, v)| v < min).collect();
    assert!(rare.is_empty(), "{n} seeds reach these counters fewer than {min} times: {rare:?}");
}

#[test]
fn simulation_is_deterministic() {
    let mut st = Stats::default();
    for seed in 0..seeds().min(50) {
        assert_eq!(scenario(seed, &mut st), scenario(seed, &mut st), "seed {seed}: two runs differ");
    }
}

/// A lane that panics in the simulator fails the database: commits,
/// checkpoints and shutdown return an error instead of stalling.
#[test]
fn lane_panic_ends_every_wait() {
    quiet_injected_panics();
    for (lane, counter) in LANES.into_iter().zip(["panic.commit", "panic.log", "panic.ckpt"]) {
        let _ = clank::sim::take_counts();
        let vfs = FaultVfs::new(SimVfs::new(), &Arc::default());
        let faults = vfs.f.clone();
        // No buffer pool: the commit lane writes each new leaf to the page file.
        let opts = Options { sim: Some(7), pool_pages: 0, ..Options::default() };
        let db = Database::open_with(Arc::new(vfs), opts).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
        faults.lock().unwrap().plan = Some((0, Kind::Panic(lane)));
        let mut k = 0i64;
        while faults.lock().unwrap().fired.is_none() && k < 100 {
            k += 1;
            let _ = c.execute_with("INSERT INTO t (id, a, b) VALUES (?, ?, 'x')", &[k.into(), k.into()]);
            let _ = db.checkpoint();
        }
        assert_eq!(faults.lock().unwrap().fired, Some(Kind::Panic(lane)), "{lane} did no I/O");
        assert!(db.checkpoint().is_err(), "{lane}: a checkpoint after the panic");
        assert!(
            c.execute("INSERT INTO t (id, a, b) VALUES (1000, 1, 'x')").is_err(),
            "{lane}: a commit after the panic"
        );
        drop(c);
        drop(db);
        let counts = clank::sim::take_counts();
        assert!(!counts.keys().any(|k| k.starts_with("internal.")), "{lane}: {counts:?}");
        assert_eq!(counts.get(counter), Some(&1), "{lane}: {counts:?}");
        assert!(counts.contains_key("wait.shutdown"), "{lane}: {counts:?}");
    }
}

/// A reported cleanup error leaves the new cut durable and the writer on its
/// new log. Removed files may come back independently until the directory sync.
#[test]
fn checkpoint_cleanup_failure_keeps_the_new_cut_and_writer() {
    use clank::durability::{ckpt_name, log_name, MANIFEST};
    for (fault, skip, retained) in
        [(Cleanup::List, 0, 2), (Cleanup::Remove, 0, 2), (Cleanup::Remove, 1, 1), (Cleanup::SyncDir, 0, 0)]
    {
        let disk = SimVfs::new();
        let fv = FaultVfs::new(disk.clone(), &Arc::default());
        let faults = fv.f.clone();
        let opts = Options { sim: Some(7), pool_pages: 0, checkpoint_bytes: u64::MAX, ..Options::default() };
        let db = Database::open_with(Arc::new(fv), opts.clone()).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER, b TEXT); INSERT INTO t VALUES (1,10,'old')")
            .unwrap();
        db.checkpoint().unwrap();
        let root = || pick(&contents(&disk, MANIFEST)).unwrap();
        let old = root();
        c.execute("INSERT INTO t VALUES (2,20,'cut')").unwrap();
        let files = [ckpt_name(old.ckpt_id), log_name(old.log_gen)];
        let remaining = |fs: &SimVfs| files.iter().filter(|n| fs.exists(n)).count();
        assert_eq!(remaining(&disk), 2);
        {
            let mut f = faults.lock().unwrap();
            f.cleanup = Some(fault);
            f.skip_matches = skip;
        }
        assert!(matches!(db.checkpoint(), Err(Error::Io(_))));
        assert!(faults.lock().unwrap().cleanup.is_none());
        let new = root();
        assert!(new.seq > old.seq && new.log_gen > old.log_gen);
        assert_eq!(new.ckpt_epoch, db.epoch());
        assert_eq!(remaining(&disk), retained);
        c.execute("INSERT INTO t VALUES (3,30,'suffix')").unwrap();
        let expected = Model::from([
            (1, (Some(10), Some("old".into()))),
            (2, (Some(20), Some("cut".into()))),
            (3, (Some(30), Some("suffix".into()))),
        ]);
        assert_eq!(read_all(&db), expected);
        let mut seen = BTreeSet::new();
        for seed in 0..16 {
            let image = disk.crash_image(seed);
            assert_eq!(pick(&contents(&image, MANIFEST)), Some(new));
            seen.insert(files.each_ref().map(|name| image.exists(name)));
            let (recovered, info) = Database::open_info(Arc::new(image), opts.clone()).unwrap();
            assert_eq!(info.replayed_records, 1);
            assert_eq!(read_all(&recovered), expected);
        }
        // Each unsynced removal both survives and rolls back, independently.
        assert_eq!(seen.len(), 1 << (files.len() - retained));
        db.checkpoint().unwrap();
        assert!(root().seq > new.seq);
        assert_eq!(remaining(&disk), 0);
        assert!(!disk.exists(&log_name(new.log_gen)));
        drop((c, db));
        let (reopened, info) = Database::open_info(Arc::new(disk), opts).unwrap();
        assert_eq!(info.replayed_records, 0);
        assert_eq!(read_all(&reopened), expected);
    }
}

#[test]
fn failed_writes_with_visible_bytes_preserve_acknowledged_rows() {
    for kind in [FileKind::Log, FileKind::Ckpt, FileKind::Manifest] {
        for effect in [WriteEffect::Prefix(0), WriteEffect::Prefix(511), WriteEffect::Complete] {
            let disk = SimVfs::new();
            let fv = FaultVfs::new(disk.clone(), &Arc::default());
            let faults = fv.f.clone();
            let opts = Options { sim: Some(7), checkpoint_bytes: u64::MAX, ..Options::default() };
            let db = Database::open_with(Arc::new(fv), opts.clone()).unwrap();
            let mut c = db.connect();
            c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a INTEGER, b TEXT)").unwrap();
            c.execute("INSERT INTO t VALUES (1, 10, 'saved')").unwrap();
            db.checkpoint().unwrap();
            c.execute("INSERT INTO t VALUES (2, 20, 'saved')").unwrap();
            let expected = read_all(&db);
            let mut committed = expected.clone();
            let payload = "x".repeat(8192);
            committed.insert(3, (Some(30), Some(payload.clone())));
            committed.insert(4, (Some(40), Some("pending".into())));
            {
                let mut g = faults.lock().unwrap();
                g.plan = Some((0, Kind::WriteTo(kind)));
                g.write_effect = effect;
            }
            let r = if kind == FileKind::Log {
                c.execute_with("INSERT INTO t VALUES (3, 30, ?), (4, 40, 'pending')", &[payload.into()]).map(|_| ())
            } else {
                db.checkpoint()
            };
            assert!(matches!(r, Err(Error::Io(_))), "{kind:?}: {r:?}");
            assert!(faults.lock().unwrap().applied.is_some());
            // A failed log append may be recovered in full. No other change
            // to the acknowledged rows is legal, even after another restart.
            for seed in 0..8 {
                let image = Arc::new(disk.crash_image(seed));
                let recovered = Database::open_with(image.clone(), opts.clone()).unwrap();
                let before = read_all(&recovered);
                assert!(
                    before == expected || (kind == FileKind::Log && before == committed),
                    "lost acknowledged rows or partially replayed a transaction after {kind:?} error, seed {seed}"
                );
                drop(recovered);
                assert_eq!(read_all(&Database::open_with(image, opts.clone()).unwrap()), before);
            }
            // Without a power cut the next opener sees every written byte.
            drop((c, db));
            let reopened = Database::open_with(Arc::new(disk), opts).unwrap();
            let full = kind == FileKind::Log && matches!(effect, WriteEffect::Complete);
            assert_eq!(read_all(&reopened), if full { committed } else { expected });
        }
    }
}

/// A terminal statement on an index-free table first builds its leaf
/// in the commit lane. A page failure there precedes WAL submission,
/// even if another table in the batch has already been materialized.
#[test]
fn terminal_page_failure_aborts_the_whole_epoch() {
    for sql in ["INSERT INTO t VALUES (3,30,'new')", "UPDATE t SET id=3 WHERE id=2", "DELETE FROM t WHERE id=2"] {
        for skip in [0, 1] {
            for effect in [WriteEffect::None, WriteEffect::Prefix(0), WriteEffect::Complete] {
                let disk = SimVfs::new();
                let fv = FaultVfs::new(disk.clone(), &Arc::default());
                let faults = fv.f.clone();
                let opts = Options {
                    sim: Some(33),
                    pool_pages: 0,
                    max_batch: 2,
                    checkpoint_bytes: u64::MAX,
                    ..Options::default()
                };
                let db = Database::open_with(Arc::new(fv), opts.clone()).unwrap();
                let mut c = db.connect();
                c.execute(
                    "CREATE TABLE peer(id INTEGER PRIMARY KEY);
                           CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER, b TEXT);
                           INSERT INTO t VALUES (1,10,'checkpoint')",
                )
                .unwrap();
                db.checkpoint().unwrap();
                c.execute("INSERT INTO t VALUES (2,20,'log')").unwrap();
                let rows = read_all(&db);
                let before = (db.epoch(), db.log_bytes());

                // In simulation no lane runs until the first wait. The
                // two pending writers touch separate single-leaf tables.
                let mut peer = db.connect();
                peer.execute("BEGIN; INSERT INTO peer VALUES (9)").unwrap();
                let pending = peer.commit_pending().unwrap();
                let _ = clank::sim::take_counts();
                {
                    let mut g = faults.lock().unwrap();
                    g.plan = Some((0, Kind::WriteTo(FileKind::Pages)));
                    g.skip_matches = skip;
                    g.write_effect = effect;
                }
                assert!(matches!(c.execute(sql), Err(Error::Io(_))), "{sql}, skip {skip}");
                assert!(matches!(pending.outcome(), Err(Error::Io(_))));
                assert_eq!(clank::sim::counted("commit.failed"), 1);
                {
                    let g = faults.lock().unwrap();
                    assert_eq!(g.fired, Some(Kind::WriteTo(FileKind::Pages)));
                    assert_eq!(
                        g.applied,
                        match effect {
                            WriteEffect::None => None,
                            WriteEffect::Prefix(_) => Some("write.prefix"),
                            WriteEffect::Complete => Some("write.complete"),
                        }
                    );
                }
                assert_eq!((db.epoch(), db.log_bytes()), before);
                assert!(db.checkpoint().is_err());
                assert!(c.execute("INSERT INTO peer VALUES (10)").is_err());

                let check = |vfs| {
                    let reopened = Database::open_with(Arc::new(vfs), opts.clone()).unwrap();
                    assert_eq!(reopened.epoch(), before.0);
                    assert_eq!(read_all(&reopened), rows);
                    assert!(reopened.connect().query("SELECT id FROM peer", &[]).unwrap().rows.is_empty());
                };
                for seed in 0..4 {
                    check(disk.crash_image(seed));
                }
                drop((c, peer, db));
                check(disk);
            }
        }
    }
}

/// A failed first materialization must leave the entire pending write map
/// available for retry. A commit failure must publish none of it.
#[test]
fn deferred_page_failure_preserves_private_map_and_atomic_publication() {
    for during_commit in [false, true] {
        for effect in [WriteEffect::None, WriteEffect::Prefix(0), WriteEffect::Complete] {
            let disk = SimVfs::new();
            let fv = FaultVfs::new(disk.clone(), &Arc::default());
            let faults = fv.f.clone();
            let opts = Options { sim: Some(43), pool_pages: 0, checkpoint_bytes: u64::MAX, ..Options::default() };
            let db = Database::open_with(Arc::new(fv), opts.clone()).unwrap();
            let mut c = db.connect();
            c.execute(
                "CREATE TABLE t(id INTEGER PRIMARY KEY, a INTEGER, b TEXT);
                INSERT INTO t VALUES (1,10,'checkpoint')",
            )
            .unwrap();
            db.checkpoint().unwrap();
            let before = (db.epoch(), db.log_bytes());
            c.execute(
                "BEGIN; INSERT INTO t VALUES (7,70,'seven');
                INSERT INTO t VALUES (3,30,'three'); UPDATE t SET a=11 WHERE id=1",
            )
            .unwrap();
            {
                let mut g = faults.lock().unwrap();
                g.plan = Some((0, Kind::WriteTo(FileKind::Pages)));
                g.write_effect = effect;
            }
            let sql = if during_commit { "COMMIT" } else { "SELECT count(*) FROM t" };
            assert!(matches!(c.execute(sql), Err(Error::Io(_))));
            assert_eq!(faults.lock().unwrap().fired, Some(Kind::WriteTo(FileKind::Pages)));
            assert_eq!((db.epoch(), db.log_bytes()), before);
            if !during_commit {
                assert_eq!(c.query("SELECT sum(a) FROM t", &[]).unwrap().rows, vec![vec![clank::Value::Int(111)]]);
                c.execute("COMMIT").unwrap();
            }
            drop((c, db));
            let reopened = Database::open_with(Arc::new(disk), opts).unwrap();
            let expected = if during_commit { 10 } else { 111 };
            assert_eq!(
                reopened.connect().query("SELECT sum(a) FROM t", &[]).unwrap().rows,
                vec![vec![clank::Value::Int(expected)]]
            );
        }
    }
}
