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
//! with each other.
//!
//! Checked against an independent model:
//!   * every statement's outcome and affected-row count, and every read
//!     inside and outside a transaction. A read while commits are in flight
//!     sees the state after a prefix of them in send order;
//!   * serializability: committed writes, replayed on the model in the
//!     order they were sent, make the same statements fail;
//!   * every call returns: a correct answer, or an error that an injected
//!     fault explains. A failed commit leaves the database failed, and
//!     from then on no write commits;
//!   * recovery gives the acknowledged state, or that state with a prefix,
//!     in send order, of the commits that failed. After a clean shutdown of
//!     a database with no failed commit, exactly the acknowledged state;
//!   * no wait stalls and no error is internal, except a lane's injected
//!     panic;
//!   * the counters ([`clank::sim`]) show that the default seeds reach each
//!     fault, each failure branch of the commit pipeline, the failure exit
//!     of each wait in `checks/waits.txt`, and batches of two or more;
//!   * the same seed gives the same run.
#![expect(clippy::disallowed_methods, reason = "test driver")]
mod common;

use clank::vfs::{SimRng, SimVfs, VFile, Vfs};
use clank::{Connection, Database, Error, Options, Output, PendingCommit};
use common::{gen_op, is_io, read_all, rows_of, Model, Op, SELECT_ALL};
use std::collections::BTreeMap;
use std::io;
use std::sync::{Arc, Mutex, Once};

/// The counters that the default seeds must reach. `cargo xtask lint`
/// checks that each line of `checks/waits.txt` names its `wait.` counters
/// here, and that each `wait.` entry here is named there.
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
    "fault.sync",
    "fault.create",
    "fault.read",
    "fault.panic",
];

// ---------------------------------------------------------------- faults

/// The payload of an injected panic.
const INJECTED: &str = "injected lane panic";

/// The lanes, by their thread names.
const LANES: [&str; 3] = ["clank-commit", "clank-log", "clank-ckpt"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Write,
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
            Kind::Write => "fault.write",
            Kind::Sync => "fault.sync",
            Kind::Create => "fault.create",
            Kind::Read => "fault.read",
            Kind::Other => "fault.other",
            Kind::Panic(_) => "fault.panic",
        }
    }
}

#[derive(Default)]
struct Faults {
    /// Operations so far.
    ops: u64,
    /// The fault to inject: at the first operation of its kind from
    /// operation `at` on.
    plan: Option<(u64, Kind)>,
    /// The fault injected.
    fired: Option<Kind>,
}

/// A `Vfs` that injects one planned fault.
struct FaultVfs {
    inner: SimVfs,
    f: Arc<Mutex<Faults>>,
}

struct FaultFile {
    inner: Arc<dyn VFile>,
    f: Arc<Mutex<Faults>>,
}

/// Count an operation of `kind`, and fail it if it is the planned fault.
fn tick(f: &Mutex<Faults>, kind: Kind) -> io::Result<()> {
    let mut g = f.lock().unwrap();
    g.ops += 1;
    let Some((at, want)) = g.plan else { return Ok(()) };
    let hit = match want {
        Kind::Panic(lane) => clank::sim::lane() == Some(lane),
        k => k == kind,
    };
    if g.ops < at || !hit {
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
    fn wrap(&self, f: Arc<dyn VFile>) -> Arc<dyn VFile> {
        Arc::new(FaultFile { inner: f, f: self.f.clone() })
    }
}

impl Vfs for FaultVfs {
    fn open(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        Ok(self.wrap(self.inner.open(name)?))
    }
    fn create(&self, name: &str) -> io::Result<Arc<dyn VFile>> {
        tick(&self.f, Kind::Create)?;
        Ok(self.wrap(self.inner.create(name)?))
    }
    fn exists(&self, name: &str) -> bool {
        self.inner.exists(name)
    }
    fn remove(&self, name: &str) -> io::Result<()> {
        tick(&self.f, Kind::Other)?;
        self.inner.remove(name)
    }
    fn list(&self) -> io::Result<Vec<String>> {
        self.inner.list()
    }
    fn sync_dir(&self) -> io::Result<()> {
        tick(&self.f, Kind::Sync)?;
        self.inner.sync_dir()
    }
}

impl VFile for FaultFile {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        tick(&self.f, Kind::Read)?;
        self.inner.read_at(off, buf)
    }
    fn write_at(&self, off: u64, data: &[u8]) -> io::Result<()> {
        tick(&self.f, Kind::Write)?;
        self.inner.write_at(off, data)
    }
    fn sync(&self) -> io::Result<()> {
        tick(&self.f, Kind::Sync)?;
        self.inner.sync()
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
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
        let fired = self.faults.lock().unwrap().fired;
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
            e => is_io(e),
        };
        let cut = self.cut_at.is_some_and(|c| self.vfs.ops() >= c);
        assert!(!ok || fired.is_some() || cut, "seed {seed}: {e}, and no fault was injected");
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

fn open(seed: u64, cycle: u64, vfs: Arc<dyn Vfs>, opts: &Options) -> (Database, u64) {
    let (db, info) = Database::open_info(vfs, opts.clone())
        .unwrap_or_else(|e| panic!("seed {seed} cycle {cycle}: recovery failed: {e}"));
    (db, info.replayed_records)
}

/// One seeded run: several cycles of work, each ending in a crash or a
/// clean shutdown, then recovery. Returns the run's fingerprint.
fn scenario(seed: u64, st: &mut Stats) -> u64 {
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
        let faults = Arc::new(Mutex::new(Faults::default()));
        let fvfs = FaultVfs { inner: vfs.clone(), f: faults.clone() };
        let (db, replayed) = open(seed, cycle, Arc::new(fvfs), &opts);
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
            let (db, _) = open(seed, cycle, Arc::new(vfs.clone()), &opts);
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

fn seeds() -> u64 {
    std::env::var("CLANK_SIM_SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(300)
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
         {} checkpoints ({} failed), {} size-triggered rotations, failed commit survived {} / lost {}\ncounters: {:?}",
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
        st.counts,
    );
    assert!(st.crashes > 0 && st.clean > 0 && st.conflicts > 0 && st.auto_rotations > 0);
    let missing: Vec<&str> = MUST_REACH.iter().copied().filter(|c| st.counts.get(c).is_none_or(|&v| v == 0)).collect();
    assert!(missing.is_empty(), "the seeds reach none of {missing:?}");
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
        let faults = Arc::new(Mutex::new(Faults::default()));
        let vfs = FaultVfs { inner: SimVfs::new(), f: faults.clone() };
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
