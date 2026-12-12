//! The commit pipeline: the driver of the verified engine machine
//! (`clank_durable::engine`).
//!
//! ```text
//!  txns ─CMsg─▶ commit lane ──submit──▶ Engine ──LCmd──▶ log lane: write, fsync,
//!               (epoch.rs: validate,    committer,               publish, ack
//!                apply, encode)         log writer,  ──KCmd──▶ checkpoint lane:
//!                                       checkpointer             image, write
//! ```
//!
//! The engine decides everything durable: epoch order, group commit, when a
//! checkpoint starts and where its boundary is, every write and fsync, when
//! an epoch is published and acknowledged. Each lane asks the engine for its
//! next command, executes it (I/O and image building outside the lock) and
//! reports the result. Snapshots are published only after their epoch is
//! durable, so no reader ever observes state that a crash could lose.
//!
//! Two drivers run the same lane steps: one thread per lane, each sleeping
//! on a condition variable while its lane is idle; or, with
//! [`crate::Options::sim`], no threads at all: a caller that would block
//! steps a lane chosen by a seeded random generator until it can go on.
//! Nothing reads a clock. The simulator takes the commit lane's decision
//! and its submission as two steps, so that other lanes run in between; it
//! catches a lane's panic as the thread driver's guard does; and it counts
//! the branches that the simulation test must reach ([`crate::sim`]).
//!
//! Only the database may hand recovered files to the commit pipeline.
//! ```compile_fail,E0603
//! use clank::commit::start;
//! ```
#![expect(clippy::disallowed_methods, clippy::disallowed_types, reason = "driver: listed in checks/effects.txt")]
use crate::durability::{checkpoint_records, Files, Recovered};
use crate::epoch::{Built, EpochBuilder};
use crate::error::{Error, Result, PAGE_CORRUPT};
use crate::state::DbState;
use crate::txn::Txn;
use crate::vfs::SimRng;
use arc_swap::ArcSwap;
use clank_durable::ckpt::{ImageEvent, ImagePart};
use clank_durable::engine::{Engine, KCmd, KFail, LCmd};
use clank_durable::model::Res;
use clank_durable::writer::WFail;
use clank_durable::{FileId, Io};
use clank_spec::{KeyOp, TableDef};
use clank_txn::CommitRequest;
use std::collections::{BTreeMap, VecDeque};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, Sender, SyncSender, TryRecvError};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;

pub enum Ddl {
    Create(TableDef),
    Drop(u32),
}

pub type Ack = SyncSender<Result<u64>>;

pub struct CommitJob {
    pub req: CommitRequest,
    pub ddl: Vec<Ddl>,
    /// Per table (ascending id), strictly key-sorted ops.
    pub ops: Vec<(u32, Vec<KeyOp>)>,
    pub reply: Ack,
}

pub enum CMsg {
    Commit(CommitJob),
    Shutdown,
}

/// A commit on its way: its outcome, or the receiver it comes on.
pub enum Pending {
    Done(Result<u64>),
    Sent(Receiver<Result<u64>>),
}

/// A panic elsewhere does not stop the pipeline from reporting.
fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn reply_all(acks: Vec<Ack>, e: &Error) {
    for a in acks {
        let _ = a.send(Err(e.clone()));
    }
}

/// Set once on the first failure; every later commit fails. The flag is
/// checked lock-free on every statement; the message is behind a mutex,
/// read only on the failure path.
#[derive(Default)]
struct Poison {
    set: AtomicBool,
    msg: Mutex<Option<String>>,
}

impl Poison {
    fn set(&self, msg: String) {
        let mut g = lock(&self.msg);
        if g.is_none() {
            *g = Some(msg);
        }
        self.set.store(true, Ordering::Release);
    }

    fn is_set(&self) -> bool {
        self.set.load(Ordering::Acquire)
    }

    fn check(&self) -> Result<()> {
        if !self.is_set() {
            return Ok(());
        }
        match &*lock(&self.msg) {
            None => Ok(()),
            Some(m) => Err(Error::Io(format!("database poisoned by earlier failure: {m}"))),
        }
    }
}

/// Epoch progress, for waiting on publication. After a conflict, a retry
/// that starts from a snapshot older than the conflicting commit is certain
/// to conflict again, so it first waits for that commit to be published.
#[derive(Default)]
struct EpochSignal {
    /// Latest epoch decided by the commit lane (possibly not yet durable).
    validated: AtomicU64,
    published: Mutex<u64>,
    cv: Condvar,
}

impl EpochSignal {
    fn publish(&self, epoch: u64) {
        let mut g = lock(&self.published);
        *g = (*g).max(epoch);
        self.cv.notify_all();
    }

    /// Wake every waiter (after the pipeline is poisoned).
    fn wake(&self) {
        let _g = lock(&self.published);
        self.cv.notify_all();
    }
}

pub(crate) struct Tunables {
    pub max_batch: usize,
    /// Keep at most this many epochs of write sets...
    pub history_epochs: usize,
    /// ...and at most this many keys in total.
    pub history_keys: usize,
    /// Start a checkpoint once the log has grown by this many bytes.
    pub checkpoint_bytes: u64,
}

/// A checkpoint run some `checkpoint` call waits for.
struct Waiting {
    callers: usize,
    result: Option<Result<()>>,
}

/// Everything the lanes share, behind one lock.
struct Shared {
    eng: Engine,
    /// Submitted epochs not yet acknowledged, oldest first.
    pending: VecDeque<(Arc<DbState>, Vec<Ack>)>,
    /// The state at the boundary of the last rotation, until its
    /// checkpoint image is built.
    cut: Option<Arc<DbState>>,
    /// Checkpoint runs that callers wait for, by run number.
    waiting: BTreeMap<u64, Waiting>,
    closing: bool,
}

/// The log lane: the log file and the outstanding command.
struct LogLane {
    files: Files,
    io: Option<Io>,
}

/// The checkpoint lane: the manifest and checkpoint files and the
/// outstanding command.
struct CkLane {
    files: Files,
    io: Option<Io>,
}

/// The simulator: every lane, stepped by one thread.
struct Sim {
    rng: SimRng,
    jobs: VecDeque<CommitJob>,
    builder: EpochBuilder,
    /// A batch the commit lane has decided and not yet submitted.
    built: Option<Built>,
    log: LogLane,
    ck: CkLane,
    /// Lanes that panicked. They never step again.
    dead: Vec<LaneId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LaneId {
    Commit,
    Log,
    Ckpt,
}

impl LaneId {
    /// The lane's thread name, and the counter of its panics.
    fn names(self) -> (&'static str, &'static str) {
        match self {
            LaneId::Commit => ("clank-commit", "panic.commit"),
            LaneId::Log => ("clank-log", "panic.log"),
            LaneId::Ckpt => ("clank-ckpt", "panic.ckpt"),
        }
    }
}

/// The running pipeline.
pub struct Pipeline {
    sh: Mutex<Shared>,
    log_cv: Condvar,
    ck_cv: Condvar,
    done_cv: Condvar,
    state: ArcSwap<DbState>,
    poison: Poison,
    signal: EpochSignal,
    max_batch: usize,
    sim: Option<Mutex<Sim>>,
}

/// A started pipeline: commit requests go to `tx`.
pub(crate) struct Started {
    pub pipe: Arc<Pipeline>,
    pub tx: Sender<CMsg>,
    pub threads: Vec<JoinHandle<()>>,
}

/// Start the pipeline on what recovery left: one thread per lane, or with
/// `sim` (a seed) none.
pub(crate) fn start(rec: Recovered, tun: Tunables, sim: Option<u64>) -> Result<Started> {
    let Recovered { state, writer, log, ckpt, ckpt_files, .. } = rec;
    let head = Arc::new(state);
    let eng = Engine::new(writer, ckpt, tun.checkpoint_bytes); // trust-site:recovery.handoff
    let builder = EpochBuilder::new(head.clone(), tun.history_epochs, tun.history_keys);
    let signal = EpochSignal::default();
    signal.validated.store(head.epoch, Ordering::Release);
    signal.publish(head.epoch);
    let log = LogLane { files: log, io: None };
    let ck = CkLane { files: ckpt_files, io: None };
    let (tx, rx) = std::sync::mpsc::channel();
    let shared = Shared { eng, pending: VecDeque::new(), cut: None, waiting: BTreeMap::new(), closing: false };
    let mut pipe = Pipeline {
        sh: Mutex::new(shared),
        log_cv: Condvar::new(),
        ck_cv: Condvar::new(),
        done_cv: Condvar::new(),
        state: ArcSwap::new(head),
        poison: Poison::default(),
        signal,
        max_batch: tun.max_batch.max(1),
        sim: None,
    };
    if let Some(seed) = sim {
        let s = Sim { rng: SimRng::new(seed), jobs: VecDeque::new(), builder, built: None, log, ck, dead: Vec::new() };
        pipe.sim = Some(Mutex::new(s));
        return Ok(Started { pipe: Arc::new(pipe), tx, threads: Vec::new() });
    }
    let pipe = Arc::new(pipe);
    // The only place a lane thread starts, so every lane runs under a guard.
    type Task = Box<dyn FnOnce(&Pipeline) + Send>;
    let spawn = |lane: LaneId, f: Task| {
        #[cfg(test)]
        if FAIL_SPAWN.get() == Some(lane) {
            return Err(std::io::Error::other("injected spawn failure"));
        }
        let p = pipe.clone();
        std::thread::Builder::new().name(lane.names().0.into()).spawn(move || LaneGuard(&p).run(f))
    };
    // Commit starts first so shutdown can close every successfully started
    // prefix. A detached lane could retain the database lock after open fails.
    let lanes: [(LaneId, Task); 3] = [
        (LaneId::Commit, Box::new(move |p| p.commit_loop(rx, builder))),
        (LaneId::Log, Box::new(move |p| p.log_loop(log))),
        (LaneId::Ckpt, Box::new(move |p| p.ck_loop(ck))),
    ];
    let mut threads = Vec::with_capacity(lanes.len());
    for (lane, task) in lanes {
        match spawn(lane, task) {
            Ok(thread) => threads.push(thread),
            Err(e) => {
                pipe.shutdown(&tx, threads);
                return Err(e.into());
            },
        }
    }
    Ok(Started { pipe, tx, threads })
}

/// Runs a lane thread. If the lane panics (a bug, or a panicking `Vfs`),
/// the guard poisons the pipeline and closes it while the thread unwinds,
/// so no client, checkpoint or shutdown waits for a lane that is gone.
struct LaneGuard<'a>(&'a Pipeline);

impl LaneGuard<'_> {
    fn run(self, f: impl FnOnce(&Pipeline)) {
        f(self.0);
    }
}

impl Drop for LaneGuard<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let name = std::thread::current().name().unwrap_or("a lane").to_owned();
            self.0.lane_died(&name);
        }
    }
}

impl Pipeline {
    /// The latest durable, published state.
    pub fn state(&self) -> &ArcSwap<DbState> {
        &self.state
    }

    /// Fails once the database is poisoned.
    pub fn check(&self) -> Result<()> {
        self.poison.check()
    }

    /// Latest epoch decided by the commit lane (possibly not yet durable).
    pub fn validated(&self) -> u64 {
        self.signal.validated.load(Ordering::Acquire)
    }

    /// Bytes written to the log since the last rotation.
    pub fn log_bytes(&self) -> u64 {
        lock(&self.sh).eng.log_bytes()
    }

    /// Send a transaction to the commit lane. A read-only transaction
    /// commits at its snapshot without it.
    pub fn send(&self, t: Txn, tx: &Sender<CMsg>) -> Pending {
        self.send_finished(t.finish(), tx)
    }

    pub(crate) fn send_finished(&self, t: crate::txn::Finished, tx: &Sender<CMsg>) -> Pending {
        let epoch = t.epoch();
        if t.is_read_only() {
            return Pending::Done(Ok(epoch));
        }
        if !t.tracks_reads() {
            // A query's transaction wrote: without its reads it cannot be
            // validated.
            return Pending::Done(Err(Error::Txn("a query cannot write".into())));
        }
        let (rtx, rrx) = std::sync::mpsc::sync_channel(1);
        let Some(job) = t.into_job(rtx) else { return Pending::Done(Ok(epoch)) };
        let sent = match &self.sim {
            None => tx.send(CMsg::Commit(job)).is_ok(),
            Some(sim) => {
                let mut s = lock(sim);
                let alive = !s.dead.contains(&LaneId::Commit);
                if alive {
                    s.jobs.push_back(job);
                }
                alive
            },
        };
        if sent {
            Pending::Sent(rrx)
        } else {
            // The commit lane is gone (it panicked).
            self.count("commit.closed");
            Pending::Done(Err(Error::Closed))
        }
    }

    /// Wait for a sent commit's outcome: its epoch once it is durable, or
    /// why it failed.
    pub fn outcome(&self, p: Pending) -> Result<u64> {
        let rrx = match p {
            Pending::Done(r) => return r,
            Pending::Sent(rrx) => rrx,
        };
        let Some(sim) = &self.sim else {
            // A dropped sender: the lane that held the reply is gone.
            return rrx.recv().unwrap_or_else(|_| Err(self.closed()));
        };
        let mut s = lock(sim);
        self.pump(&mut s, |_, _| match rrx.try_recv() {
            Ok(r) => Some(r),
            Err(TryRecvError::Empty) => None,
            Err(TryRecvError::Disconnected) => Some(Err(self.closed())),
        })?
    }

    /// Wait until `epoch` is published or the database is poisoned.
    pub fn wait_published(&self, epoch: u64) {
        let Some(sim) = &self.sim else {
            let mut g = lock(&self.signal.published);
            while !self.published_exit(*g, epoch) {
                g = self.signal.cv.wait(g).unwrap_or_else(PoisonError::into_inner);
            }
            return;
        };
        let mut s = lock(sim);
        let r = self.pump(&mut s, |_, _| self.published_exit(*lock(&self.signal.published), epoch).then_some(()));
        if let Err(e) = r {
            // A stall: the next statement reports it.
            let mut g = lock(&self.sh);
            let _ = g.eng.poison();
            self.fail(&mut g, e);
        }
    }

    /// Whether a wait for `epoch` to be published ends, given the published
    /// epoch: it is published, or the pipeline is poisoned (a poisoned
    /// pipeline never publishes again).
    fn published_exit(&self, published: u64, epoch: u64) -> bool {
        if published >= epoch {
            return true;
        }
        let failed = self.poison.is_set();
        if failed {
            self.count("wait.published");
        }
        failed
    }

    /// Write a checkpoint now (a new run of the checkpoint lane) and
    /// garbage-collect old log generations.
    pub fn checkpoint(&self) -> Result<()> {
        if let Err(e) = self.poison.check() {
            self.count("ckpt.poisoned");
            return Err(e);
        }
        let n = {
            let mut g = lock(&self.sh);
            let n = g.eng.request();
            let w = g.waiting.entry(n).or_insert(Waiting { callers: 0, result: None });
            w.callers = w.callers.saturating_add(1);
            n
        };
        self.ck_cv.notify_one();
        let r = match &self.sim {
            Some(sim) => {
                let mut s = lock(sim);
                self.pump(&mut s, |g, _| self.checkpoint_exit(g, n)).and_then(|r| r)
            },
            None => {
                let mut g = lock(&self.sh);
                loop {
                    if let Some(r) = self.checkpoint_exit(&g, n) {
                        break r;
                    }
                    g = self.done_cv.wait(g).unwrap_or_else(PoisonError::into_inner);
                }
            },
        };
        let mut g = lock(&self.sh);
        if let Some(w) = g.waiting.get_mut(&n) {
            w.callers = w.callers.saturating_sub(1);
            if w.callers == 0 {
                g.waiting.remove(&n);
            }
        }
        r
    }

    /// How a wait for checkpoint run `n` ends: with the run's result, or
    /// with the poison error, as the run may never end if its lane is gone.
    fn checkpoint_exit(&self, g: &Shared, n: u64) -> Option<Result<()>> {
        if let Some(r) = g.waiting.get(&n).and_then(|w| w.result.clone()) {
            return Some(r);
        }
        let e = self.poison.check().err()?;
        self.count("wait.checkpoint");
        Some(Err(e))
    }

    /// Stop: no new checkpoint runs; the lanes finish what is queued and
    /// end.
    pub fn shutdown(&self, tx: &Sender<CMsg>, threads: Vec<JoinHandle<()>>) {
        let Some(sim) = &self.sim else {
            let _ = tx.send(CMsg::Shutdown);
            for h in threads {
                let _ = h.join();
            }
            return;
        };
        use LaneId::{Ckpt, Commit, Log};
        let mut s = lock(sim);
        // As the commit lane does on `Shutdown`: decide what is queued, then
        // close. A stall is counted as internal; shutdown goes on.
        let _ = self
            .pump(&mut s, |_, s| (s.dead.contains(&Commit) || (s.jobs.is_empty() && s.built.is_none())).then_some(()));
        self.close();
        let over = |g: &Shared, s: &Sim| {
            (s.dead.contains(&Log) || self.log_over(g)) && (s.dead.contains(&Ckpt) || self.ck_over(g))
        };
        if self.pump(&mut s, |g, s| over(g, s).then_some(())).is_ok() {
            if !s.dead.contains(&Log) {
                self.ended("wait.log_lane");
            }
            if !s.dead.contains(&Ckpt) {
                self.ended("wait.ck_lane");
            }
        }
        if !s.dead.is_empty() {
            // A dead lane is not waited for.
            self.count("wait.shutdown");
        }
    }

    /// The log lane ends: closing, and nothing left to write (a failed
    /// engine has nothing left).
    fn log_over(&self, g: &Shared) -> bool {
        g.closing && g.eng.log_idle()
    }

    /// The checkpoint lane ends: closing, and no run in progress.
    fn ck_over(&self, g: &Shared) -> bool {
        g.closing && !g.eng.ck_busy()
    }

    fn close(&self) {
        let mut g = lock(&self.sh);
        g.eng.close();
        g.closing = true;
        drop(g);
        self.log_cv.notify_all();
        self.ck_cv.notify_all();
    }

    /// The error behind a stopped engine.
    fn stopped(&self) -> Error {
        self.poison.check().err().unwrap_or_else(|| Error::Io("the database has failed".into()))
    }

    /// Count `what` in the simulator ([`crate::sim`]).
    fn count(&self, what: &'static str) {
        if self.sim.is_some() {
            crate::sim::count(what);
        }
    }

    /// A bug: an error the simulation test must never see.
    fn internal(&self, what: &'static str, msg: String) -> Error {
        self.count(what);
        Error::Io(format!("internal: {msg}"))
    }

    /// A lane ended: count `what` if it ended after a failure.
    fn ended(&self, what: &'static str) {
        if self.poison.is_set() {
            self.count(what);
        }
    }

    /// A commit's reply was dropped: the commit lane is gone.
    fn closed(&self) -> Error {
        self.count("wait.commit.closed");
        Error::Closed
    }

    /// A lane panicked (a bug, or a panicking `Vfs`): poison the pipeline
    /// and close it, so that no client, checkpoint or shutdown waits for
    /// the lane.
    fn lane_died(&self, name: &str) {
        {
            let mut g = lock(&self.sh);
            let _ = g.eng.poison();
            self.fail(&mut g, Error::Io(format!("internal: {name} panicked")));
        }
        self.close();
    }

    /// Poison the pipeline with `e` and fail every unacknowledged epoch.
    fn fail(&self, g: &mut Shared, e: Error) {
        self.poison.set(e.to_string());
        for (_, acks) in g.pending.drain(..) {
            self.count("wait.commit.drained");
            reply_all(acks, &e);
        }
        self.signal.wake();
        self.log_cv.notify_all();
        self.ck_cv.notify_all();
        self.done_cv.notify_all();
    }

    // ---------------------------------------------------------- lane steps

    /// Commit lane: decide a batch (validate it and apply its epoch).
    /// `None`: nothing to submit.
    fn decide(&self, b: &mut EpochBuilder, jobs: Vec<CommitJob>) -> Option<Built> {
        if jobs.is_empty() {
            return None;
        }
        if let Err(e) = self.poison.check() {
            // After a failure, the lane answers each commit with the error.
            self.count("wait.commit_lane");
            reply_all(jobs.into_iter().map(|j| j.reply).collect(), &e);
            return None;
        }
        let alone = self.alone_conflicts(b, &jobs);
        let built = b.build(jobs);
        if built.epoch.as_ref().is_some_and(|ep| ep.acks.len() >= 2) {
            self.count("batch.multi");
        }
        if alone.is_some_and(|a| built.conflicts.len() > a) {
            // A transaction conflicted with an earlier one in its batch.
            self.count("batch.conflict");
        }
        Some(built)
    }

    /// In the simulator, for a batch of two or more: how many of its
    /// transactions conflict with the history alone.
    fn alone_conflicts(&self, b: &EpochBuilder, jobs: &[CommitJob]) -> Option<usize> {
        if self.sim.is_none() || jobs.len() < 2 {
            return None;
        }
        Some(jobs.iter().filter(|j| b.conflicts_alone(&j.req)).count())
    }

    /// Commit lane: submit a decided batch's epoch to the engine and send
    /// the replies owed now.
    fn submit(&self, b: &EpochBuilder, built: Built) {
        let Built { epoch, conflicts, failed, spent } = built;
        {
            let mut g = lock(&self.sh);
            if let Some(ep) = epoch {
                if g.eng.submit(ep.payload) {
                    g.pending.push_back((ep.state, ep.acks));
                    self.log_cv.notify_one();
                } else {
                    // The engine failed, or it and the builder disagree on
                    // the next epoch (a bug). The builder's head has moved
                    // past an epoch that will never be published, so a
                    // reader waiting for it would hang: poison.
                    let e = match self.poison.check() {
                        Err(e) => {
                            self.count("commit.refused");
                            e
                        },
                        Ok(()) => self.internal("internal.refused", format!("the engine refused epoch {}", ep.epoch)),
                    };
                    let _ = g.eng.poison();
                    self.fail(&mut g, e.clone());
                    reply_all(ep.acks, &e);
                }
            }
            if let Some((e, acks)) = failed {
                // A failed page write is an I/O error, and a page that fails
                // validation when read is a corrupt read. Any other failure
                // is a bug if validation is sound; never let it go silent.
                // Poison before replying: a client that sees the error must
                // not be able to run a statement before the poison is set.
                let _ = g.eng.poison();
                let why = match &e {
                    Error::Io(_) => {
                        self.count("commit.failed");
                        e.clone()
                    },
                    Error::Corrupt(m) if m == PAGE_CORRUPT => {
                        self.count("commit.corrupt");
                        e.clone()
                    },
                    other => self.internal("internal.apply", format!("commit apply failed: {other}")),
                };
                self.fail(&mut g, why);
                reply_all(acks, &e);
            }
        }
        // Free the applied rows outside the lock, while the log lane writes.
        drop(spent);
        // Conflicts are reported after the head advances, so a conflicted
        // client can wait for everything it conflicted with to be published.
        self.signal.validated.store(b.head_epoch(), Ordering::Release);
        for r in conflicts {
            let _ = r.send(Err(Error::Conflict));
        }
    }

    /// Log lane: run the outstanding command, or take the next one. Returns
    /// whether the lane did anything.
    fn log_step<'a>(&'a self, lane: &mut LogLane, mut g: MutexGuard<'a, Shared>) -> (MutexGuard<'a, Shared>, bool) {
        let c = match lane.io.take() {
            Some(io) => {
                drop(g);
                let r = lane.files.run(io);
                let spare = lane.files.spare.take();
                g = lock(&self.sh);
                if let Some(v) = spare {
                    g.eng.recycle(v);
                }
                let c = g.eng.log_done(r);
                if g.eng.ck_wanted() {
                    self.ck_cv.notify_one();
                }
                c
            },
            None => g.eng.log_next(),
        };
        let busy = !matches!(c, LCmd::Idle);
        match c {
            LCmd::Idle => {},
            LCmd::Io(io) => lane.io = Some(io),
            LCmd::Publish(e) => match g.pending.iter().find(|(s, _)| s.epoch == e) {
                Some((s, _)) => {
                    self.state.store(s.clone());
                    self.signal.publish(e);
                },
                None => {
                    let _ = g.eng.poison();
                    let err = self.internal("internal.publish", format!("published epoch {e} is not pending"));
                    self.fail(&mut g, err);
                },
            },
            LCmd::Ack(e) => {
                while let Some((s, _)) = g.pending.front() {
                    if s.epoch > e {
                        break;
                    }
                    if let Some((s, acks)) = g.pending.pop_front() {
                        for a in acks {
                            let _ = a.send(Ok(s.epoch)); // trust-site:commit.ack
                        }
                    }
                }
            },
            LCmd::Rotated(gen, _) => {
                lane.files.close(FileId::Log(gen.saturating_sub(1)));
                // Every epoch up to the boundary is published, no later one.
                g.cut = Some(self.state.load_full());
                self.ck_cv.notify_one();
            },
            LCmd::Fail(why) => {
                let e = match why {
                    WFail::Io => {
                        self.count("log.io");
                        lane.files.take_err()
                    },
                    // Only `Engine::poison` returns `Poisoned`, and every
                    // caller here discards it.
                    WFail::Poisoned => self.internal("internal.log", "the log lane saw a poisoned engine".into()),
                    WFail::Protocol => self.internal("internal.log", "log writer protocol violation".into()),
                };
                self.fail(&mut g, e);
            },
        }
        (g, busy)
    }

    /// Keep a single record in flight. The engine lock protects only
    /// protocol transitions. Page loads, framing and writes can overlap
    /// commits on the next generation. Only Seal can issue the file sync.
    fn write_image(&self, files: &mut Files, state: &DbState, id: u64, create: Io) -> (KCmd, Option<Error>) {
        let mut reply = files.run(create);
        let mut first = 0;
        let mut stopped = None;
        let built = if matches!(reply, Res::Ok) {
            checkpoint_records(state, |ops| {
                let part = ImagePart::encode(id, state.epoch, first, ops)
                    .ok_or_else(|| Error::Io("checkpoint image too large".into()))?;
                first = part.next_block();
                let event = ImageEvent::Append(std::mem::replace(&mut reply, Res::Err), part);
                let cmd = lock(&self.sh).eng.ck_stream(event);
                let KCmd::Io(write) = cmd else {
                    stopped = Some(cmd);
                    return Err(Error::Io("checkpoint stopped".into()));
                };
                reply = files.run(write); // trust-site:checkpoint.append
                files.spare = None;
                if !matches!(reply, Res::Ok) {
                    return Err(files.take_err());
                }
                Ok(())
            })
        } else {
            Err(files.take_err())
        };
        if let Some(cmd) = stopped {
            files.close(FileId::Ckpt(id));
            return (cmd, None);
        }
        let event = if built.is_ok() {
            ImageEvent::Seal(reply)
        } else {
            files.close(FileId::Ckpt(id));
            self.count(if matches!(reply, Res::Ok) { "ckpt.image" } else { "ckpt.io" });
            ImageEvent::Abort(reply)
        };
        let cmd = lock(&self.sh).eng.ck_stream(event);
        (cmd, built.err())
    }

    /// Checkpoint lane: run the outstanding command, or take the next one.
    /// Returns whether the lane did anything.
    fn ck_step<'a>(&'a self, lane: &mut CkLane, mut g: MutexGuard<'a, Shared>) -> (MutexGuard<'a, Shared>, bool) {
        let mut c = match lane.io.take() {
            Some(io) => {
                drop(g);
                let synced = match io {
                    Io::Sync(f @ FileId::Ckpt(_)) => Some(f),
                    _ => None,
                };
                let r = lane.files.run(io);
                if let Some(f) = synced {
                    lane.files.close(f);
                }
                lane.files.spare = None;
                g = lock(&self.sh);
                g.eng.ck_done(r)
            },
            None => g.eng.ck_next(),
        };
        let mut source_error = None;
        if let KCmd::Image(id, b) = c {
            let Some(state) = g.cut.take().filter(|s| s.epoch == b) else {
                let e = self.internal("internal.cut", "no state at the checkpoint boundary".into());
                let n = g.eng.ck_fail();
                self.finish(&mut g, n, Err(e));
                return (g, true);
            };
            c = g.eng.ck_stream(ImageEvent::Start);
            if let KCmd::Io(create) = c {
                drop(g);
                (c, source_error) = self.write_image(&mut lane.files, &state, id, create);
                drop(state);
                g = lock(&self.sh);
            }
        }
        let busy = !matches!(c, KCmd::Idle);
        match c {
            KCmd::Idle | KCmd::Image(..) => {},
            KCmd::Sealed(_) => self.log_cv.notify_one(),
            KCmd::Io(io) => lane.io = Some(io),
            KCmd::Done(n, _) => self.finish(&mut g, n, Ok(())),
            KCmd::Fail(n, why) => {
                let e = match why {
                    KFail::Io => match source_error {
                        Some(e) => e,
                        None => {
                            self.count("ckpt.io");
                            lane.files.take_err()
                        },
                    },
                    KFail::Stopped => {
                        self.count("ckpt.stopped");
                        self.stopped()
                    },
                    KFail::Protocol => self.internal("internal.ckpt", "checkpoint protocol violation".into()),
                };
                self.finish(&mut g, n, Err(e));
            },
        }
        (g, busy)
    }

    /// Checkpoint run `n` ended with `r`.
    fn finish(&self, g: &mut Shared, n: u64, r: Result<()>) {
        match g.waiting.get_mut(&n) {
            Some(w) => {
                w.result = Some(r);
                self.done_cv.notify_all();
            },
            None => {
                if let Err(e) = r {
                    // Cleanup can fail after publication. An error alone
                    // does not tell us which manifest is durable.
                    self.count("ckpt.unwaited");
                    eprintln!("clank: checkpoint failed: {e}");
                }
            },
        }
    }

    // ---------------------------------------------------------- threads

    fn commit_loop(&self, rx: Receiver<CMsg>, mut b: EpochBuilder) {
        let mut stop = false;
        while !stop {
            let Ok(first) = rx.recv() else { break };
            // Gather everything already queued into one epoch (group commit).
            let mut jobs = Vec::new();
            let mut next = Some(first);
            while let Some(msg) = next.take() {
                match msg {
                    CMsg::Commit(j) => jobs.push(j),
                    CMsg::Shutdown => stop = true,
                }
                if !stop && jobs.len() < self.max_batch {
                    next = rx.try_recv().ok();
                }
            }
            if let Some(built) = self.decide(&mut b, jobs) {
                self.submit(&b, built);
            }
        }
        self.close();
    }

    fn log_loop(&self, mut lane: LogLane) {
        let mut g = lock(&self.sh);
        loop {
            let (g2, busy) = self.log_step(&mut lane, g);
            g = g2;
            if !busy {
                if self.log_over(&g) {
                    self.ended("wait.log_lane");
                    break;
                }
                g = self.log_cv.wait(g).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }

    fn ck_loop(&self, mut lane: CkLane) {
        let mut g = lock(&self.sh);
        loop {
            let (g2, busy) = self.ck_step(&mut lane, g);
            g = g2;
            if !busy {
                if self.ck_over(&g) {
                    self.ended("wait.ck_lane");
                    break;
                }
                g = self.ck_cv.wait(g).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }

    // ---------------------------------------------------------- simulator

    /// Step lanes chosen by the seed until `done` holds. A state where no
    /// lane can move and `done` does not hold is a liveness bug.
    fn pump<T>(&self, s: &mut Sim, mut done: impl FnMut(&Shared, &Sim) -> Option<T>) -> Result<T> {
        use LaneId::{Ckpt, Commit, Log};
        loop {
            if let Some(t) = done(&lock(&self.sh), s) {
                return Ok(t);
            }
            let order = match s.rng.below(6) {
                0 => [Commit, Log, Ckpt],
                1 => [Commit, Ckpt, Log],
                2 => [Log, Commit, Ckpt],
                3 => [Log, Ckpt, Commit],
                4 => [Ckpt, Commit, Log],
                _ => [Ckpt, Log, Commit],
            };
            let moved = order.into_iter().any(|l| self.sim_step(s, l));
            if !moved {
                return Err(self.internal("internal.stall", "simulation stalled".into()));
            }
        }
    }

    /// Step `lane`, unless it is dead. A panic kills the lane, as the
    /// thread driver's guard does for a lane thread.
    fn sim_step(&self, s: &mut Sim, lane: LaneId) -> bool {
        if s.dead.contains(&lane) {
            return false;
        }
        let (name, panicked) = lane.names();
        crate::sim::set_lane(Some(name));
        let r = catch_unwind(AssertUnwindSafe(|| self.sim_lane(s, lane)));
        crate::sim::set_lane(None);
        match r {
            Ok(moved) => moved,
            Err(_) => {
                self.count(panicked);
                s.dead.push(lane);
                if lane == LaneId::Commit {
                    // Their replies are dropped: each caller gets `Closed`.
                    s.jobs.clear();
                    s.built = None;
                }
                self.lane_died(name);
                true
            },
        }
    }

    fn sim_lane(&self, s: &mut Sim, lane: LaneId) -> bool {
        match lane {
            LaneId::Commit => {
                if let Some(built) = s.built.take() {
                    self.submit(&s.builder, built);
                    return true;
                }
                let n = s.jobs.len().min(self.max_batch);
                let jobs: Vec<CommitJob> = s.jobs.drain(..n).collect();
                if jobs.is_empty() {
                    return false;
                }
                s.built = self.decide(&mut s.builder, jobs);
                true
            },
            LaneId::Log => self.log_step(&mut s.log, lock(&self.sh)).1,
            LaneId::Ckpt => self.ck_step(&mut s.ck, lock(&self.sh)).1,
        }
    }
}

#[cfg(test)]
thread_local! {
    static FAIL_SPAWN: std::cell::Cell<Option<LaneId>> = const { std::cell::Cell::new(None) };
}

#[test]
fn failed_lane_start_releases_database_before_returning() {
    use crate::{vfs::SimVfs, Database, Options, Value};

    let vfs = Arc::new(SimVfs::new());
    let open = || Database::open_with(vfs.clone(), Options::default());
    open().unwrap().connect().execute("CREATE TABLE t(id INTEGER PRIMARY KEY); INSERT INTO t VALUES (7)").unwrap();
    for lane in [LaneId::Commit, LaneId::Log, LaneId::Ckpt] {
        FAIL_SPAWN.set(Some(lane));
        let result = open();
        FAIL_SPAWN.set(None);
        assert!(matches!(result, Err(Error::Io(msg)) if msg.contains("injected spawn failure")));
        let mut c = open().unwrap().connect();
        assert_eq!(c.query("SELECT id FROM t", &[]).unwrap().rows, vec![vec![Value::Int(7)]]);
    }
}

#[test]
fn pending_replies_match_published_and_recovered_epochs() {
    use crate::{vfs::SimVfs, Database, Options, Value};

    for (max_batch, duplicate) in [(1, 12), (2, 12), (4, 12), (4, 5)] {
        let vfs = Arc::new(SimVfs::new());
        let opts = Options { max_batch, sim: Some(31), pool_pages: 0, ..Options::default() };
        let db = Database::open_with(vfs.clone(), opts.clone()).unwrap();
        let mut c = db.connect();
        c.execute("CREATE TABLE t(id INTEGER PRIMARY KEY)").unwrap();
        let start = db.epoch();
        // No simulated lane runs until the first wait. The commit lane
        // drains max_batch jobs at a time, including the rejected duplicate.
        let mut pending = Vec::new();
        for (i, id) in (0..duplicate).chain([0]).chain(duplicate..12).enumerate() {
            c.execute("BEGIN").unwrap();
            c.execute_with("INSERT INTO t VALUES (?)", &[Value::Int(id as i64)]).unwrap();
            pending.push((i, c.commit_pending().unwrap()));
        }
        let (_, loser) = pending.remove(duplicate);
        drop(pending.remove(1)); // A lost receiver must not shift later replies.
        for (i, p) in pending {
            // The public outcome discards the reply's epoch.
            let reply = p.inner.pipe.outcome(p.p).unwrap();
            assert_eq!(reply, start + 1 + (i / max_batch) as u64);
            // Crash before waiting for any later reply. A single sync may
            // already have covered several epochs.
            let recovered = Database::open_with(Arc::new(vfs.crash_image(i as u64)), opts.clone()).unwrap();
            for snapshot in [&db, &recovered] {
                assert!(snapshot.epoch() >= reply);
                let submitted = ((snapshot.epoch() - start) as usize * max_batch).min(13);
                let n = submitted - usize::from(submitted > duplicate);
                let rows = snapshot.connect().query("SELECT id FROM t ORDER BY id", &[]).unwrap().rows;
                assert_eq!(rows, (0..n).map(|id| vec![Value::Int(id as i64)]).collect::<Vec<_>>());
            }
        }
        assert_eq!(loser.outcome(), Err(Error::Conflict));
    }
}
