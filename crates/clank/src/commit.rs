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
//! Nothing reads a clock.
#![expect(clippy::disallowed_methods, clippy::disallowed_types, reason = "driver: listed in checks/effects.txt")]
use crate::durability::{checkpoint_image, Files, Recovered};
use crate::epoch::{Built, EpochBuilder};
use crate::error::{Error, Result};
use crate::state::DbState;
use crate::txn::{self, Txn};
use crate::vfs::SimRng;
use arc_swap::ArcSwap;
use clank_durable::engine::{Engine, KCmd, KFail, LCmd};
use clank_durable::writer::WFail;
use clank_durable::{FileId, Io};
use clank_spec::{KeyOp, TableDef};
use clank_txn::CommitRequest;
use std::collections::{BTreeMap, VecDeque};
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

/// A panic elsewhere does not stop the pipeline from reporting.
fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn wait<'a, T>(cv: &Condvar, g: MutexGuard<'a, T>) -> MutexGuard<'a, T> {
    cv.wait(g).unwrap_or_else(PoisonError::into_inner)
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

    /// Block until `epoch` is published or the pipeline is poisoned (a
    /// poisoned pipeline never publishes again).
    fn wait(&self, epoch: u64, poison: &Poison) {
        let mut g = lock(&self.published);
        while *g < epoch && !poison.is_set() {
            g = wait(&self.cv, g);
        }
    }
}

pub struct Tunables {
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
    log: LogLane,
    ck: CkLane,
}

#[derive(Clone, Copy)]
enum LaneId {
    Commit,
    Log,
    Ckpt,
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
pub struct Started {
    pub pipe: Arc<Pipeline>,
    pub tx: Sender<CMsg>,
    pub threads: Vec<JoinHandle<()>>,
}

/// Start the pipeline on what recovery left: one thread per lane, or with
/// `sim` (a seed) none.
pub fn start(rec: Recovered, tun: Tunables, sim: Option<u64>) -> Result<Started> {
    let Recovered { state, writer, log, ckpt, ckpt_files, .. } = rec;
    let head = Arc::new(state);
    let eng = Engine::new(writer, ckpt, tun.checkpoint_bytes);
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
        let s = Sim { rng: SimRng::new(seed), jobs: VecDeque::new(), builder, log, ck };
        pipe.sim = Some(Mutex::new(s));
        return Ok(Started { pipe: Arc::new(pipe), tx, threads: Vec::new() });
    }
    let pipe = Arc::new(pipe);
    // The only place a lane thread starts, so every lane runs under a guard.
    let spawn = |name: &str, f: Box<dyn FnOnce(&Pipeline) + Send>| {
        let p = pipe.clone();
        std::thread::Builder::new().name(name.into()).spawn(move || LaneGuard(&p).run(f)).map_err(Error::from)
    };
    let threads = vec![
        spawn("clank-commit", Box::new(move |p| p.commit_loop(rx, builder)))?,
        spawn("clank-log", Box::new(move |p| p.log_loop(log)))?,
        spawn("clank-ckpt", Box::new(move |p| p.ck_loop(ck)))?,
    ];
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
            {
                let mut g = lock(&self.0.sh);
                let _ = g.eng.poison();
                self.0.fail(&mut g, Error::Io(format!("internal: {name} panicked")));
            }
            self.0.close();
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

    /// Commit a transaction; returns once it is durable (or failed).
    pub fn commit(&self, t: Txn, tx: &Sender<CMsg>) -> Result<u64> {
        let Some(sim) = &self.sim else { return txn::commit(t, tx) };
        let epoch = t.snap.epoch;
        let (rtx, rrx) = std::sync::mpsc::sync_channel(1);
        let Some(job) = t.into_job(rtx) else { return Ok(epoch) };
        let mut s = lock(sim);
        s.jobs.push_back(job);
        self.pump(&mut s, |_| match rrx.try_recv() {
            Ok(r) => Some(r),
            Err(TryRecvError::Empty) => None,
            Err(TryRecvError::Disconnected) => Some(Err(Error::Closed)),
        })?
    }

    /// Wait until `epoch` is published or the database is poisoned.
    pub fn wait_published(&self, epoch: u64) {
        match &self.sim {
            None => self.signal.wait(epoch, &self.poison),
            Some(sim) => {
                let mut s = lock(sim);
                if let Err(e) =
                    self.pump(&mut s, |_| (self.state.load().epoch >= epoch || self.poison.is_set()).then_some(()))
                {
                    // A stall: the next statement reports it.
                    let mut g = lock(&self.sh);
                    let _ = g.eng.poison();
                    self.fail(&mut g, e);
                }
            },
        }
    }

    /// Write a checkpoint now (a new run of the checkpoint lane) and
    /// garbage-collect old log generations.
    pub fn checkpoint(&self) -> Result<()> {
        self.poison.check()?;
        let n = {
            let mut g = lock(&self.sh);
            let n = g.eng.request();
            let w = g.waiting.entry(n).or_insert(Waiting { callers: 0, result: None });
            w.callers = w.callers.saturating_add(1);
            n
        };
        self.ck_cv.notify_one();
        let take = |g: &mut Shared| g.waiting.get(&n).and_then(|w| w.result.clone());
        let r = match &self.sim {
            Some(sim) => {
                let mut s = lock(sim);
                self.pump(&mut s, take).and_then(|r| r)
            },
            None => {
                let mut g = lock(&self.sh);
                loop {
                    if let Some(r) = take(&mut g) {
                        break r;
                    }
                    // The run may never end if its lane is gone.
                    if let Err(e) = self.poison.check() {
                        break Err(e);
                    }
                    g = wait(&self.done_cv, g);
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

    /// Stop: no new checkpoint runs; the lanes finish what is queued and
    /// end.
    pub fn shutdown(&self, tx: &Sender<CMsg>, threads: Vec<JoinHandle<()>>) {
        match &self.sim {
            None => {
                let _ = tx.send(CMsg::Shutdown);
                for h in threads {
                    let _ = h.join();
                }
            },
            Some(sim) => {
                self.close();
                let mut s = lock(sim);
                let _ = self.pump(&mut s, |g| (g.eng.log_idle() && !g.eng.ck_busy()).then_some(()));
            },
        }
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

    /// Poison the pipeline with `e` and fail every unacknowledged epoch.
    fn fail(&self, g: &mut Shared, e: Error) {
        self.poison.set(e.to_string());
        for (_, acks) in g.pending.drain(..) {
            reply_all(acks, &e);
        }
        self.signal.wake();
        self.log_cv.notify_all();
        self.ck_cv.notify_all();
        self.done_cv.notify_all();
    }

    // ---------------------------------------------------------- lane steps

    /// Commit lane: decide a batch and submit its epoch to the engine.
    fn commit_batch(&self, b: &mut EpochBuilder, jobs: Vec<CommitJob>) {
        if jobs.is_empty() {
            return;
        }
        if let Err(e) = self.poison.check() {
            reply_all(jobs.into_iter().map(|j| j.reply).collect(), &e);
            return;
        }
        let Built { epoch, conflicts, failed, spent } = b.build(jobs);
        {
            let mut g = lock(&self.sh);
            if let Some(ep) = epoch {
                if g.eng.submit(ep.epoch, ep.payload) {
                    g.pending.push_back((ep.state, ep.acks));
                    self.log_cv.notify_one();
                } else {
                    // The engine failed, or it and the builder disagree on
                    // the next epoch (a bug). The builder's head has moved
                    // past an epoch that will never be published, so a
                    // reader waiting for it would hang: poison.
                    let e = match self.poison.check() {
                        Err(e) => e,
                        Ok(()) => Error::Io(format!("internal: the engine refused epoch {}", ep.epoch)),
                    };
                    let _ = g.eng.poison();
                    self.fail(&mut g, e.clone());
                    reply_all(ep.acks, &e);
                }
            }
            if let Some((e, acks)) = failed {
                // A failed page write is an I/O error. Any other failure is
                // a bug if validation is sound; never let it go silent.
                // Poison before replying: a client that sees the error must
                // not be able to run a statement before the poison is set.
                let _ = g.eng.poison();
                let why = match &e {
                    Error::Io(_) => e.clone(),
                    other => Error::Io(format!("internal: commit apply failed: {other}")),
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
                    self.fail(&mut g, Error::Io(format!("internal: published epoch {e} is not pending")));
                },
            },
            LCmd::Ack(e) => {
                while let Some((s, _)) = g.pending.front() {
                    if s.epoch > e {
                        break;
                    }
                    if let Some((s, acks)) = g.pending.pop_front() {
                        for a in acks {
                            let _ = a.send(Ok(s.epoch));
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
                    WFail::Io => lane.files.take_err(),
                    WFail::Poisoned => self.stopped(),
                    WFail::Protocol => Error::Io("internal: log writer protocol violation".into()),
                };
                self.fail(&mut g, e);
            },
        }
        (g, busy)
    }

    /// Checkpoint lane: run the outstanding command, or take the next one.
    /// Returns whether the lane did anything.
    fn ck_step<'a>(&'a self, lane: &mut CkLane, mut g: MutexGuard<'a, Shared>) -> (MutexGuard<'a, Shared>, bool) {
        let mut c = match lane.io.take() {
            Some(io) => {
                drop(g);
                let r = lane.files.run(io);
                lane.files.spare = None;
                g = lock(&self.sh);
                g.eng.ck_done(r)
            },
            None => g.eng.ck_next(),
        };
        if let KCmd::Image(id, b) = c {
            // The state at the boundary, serialized outside the lock.
            let cut = g.cut.take();
            drop(g);
            let img = match cut {
                Some(s) if s.epoch == b => checkpoint_image(&s, id),
                _ => Err(Error::Io("internal: no state at the checkpoint boundary".into())),
            };
            g = lock(&self.sh);
            c = match img {
                Ok((image, blocks)) => g.eng.ck_image(image, blocks),
                Err(e) => {
                    let n = g.eng.ck_fail();
                    self.finish(&mut g, n, Err(e));
                    return (g, true);
                },
            };
        }
        let busy = !matches!(c, KCmd::Idle);
        match c {
            KCmd::Idle | KCmd::Image(..) => {},
            KCmd::Sealed(_) => self.log_cv.notify_one(),
            KCmd::Io(io) => lane.io = Some(io),
            KCmd::Done(n, _) => self.finish(&mut g, n, Ok(())),
            KCmd::Fail(n, why) => {
                let e = match why {
                    KFail::Io => lane.files.take_err(),
                    KFail::Stopped => self.stopped(),
                    KFail::Protocol => Error::Io("internal: checkpoint protocol violation".into()),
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
                    // A failed checkpoint loses nothing: the manifest still
                    // names the previous checkpoint and logs.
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
            self.commit_batch(&mut b, jobs);
        }
        self.close();
    }

    fn log_loop(&self, mut lane: LogLane) {
        let mut g = lock(&self.sh);
        loop {
            let (g2, busy) = self.log_step(&mut lane, g);
            g = g2;
            if !busy {
                if g.closing && g.eng.log_idle() {
                    break;
                }
                g = wait(&self.log_cv, g);
            }
        }
    }

    fn ck_loop(&self, mut lane: CkLane) {
        let mut g = lock(&self.sh);
        loop {
            let (g2, busy) = self.ck_step(&mut lane, g);
            g = g2;
            if !busy {
                if g.closing && !g.eng.ck_busy() {
                    break;
                }
                g = wait(&self.ck_cv, g);
            }
        }
    }

    // ---------------------------------------------------------- simulator

    /// Step lanes chosen by the seed until `done` holds. A state where no
    /// lane can move and `done` does not hold is a liveness bug.
    fn pump<T>(&self, s: &mut Sim, mut done: impl FnMut(&mut Shared) -> Option<T>) -> Result<T> {
        use LaneId::{Ckpt, Commit, Log};
        loop {
            if let Some(t) = done(&mut lock(&self.sh)) {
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
                return Err(Error::Io("internal: simulation stalled".into()));
            }
        }
    }

    fn sim_step(&self, s: &mut Sim, lane: LaneId) -> bool {
        match lane {
            LaneId::Commit => {
                let n = s.jobs.len().min(self.max_batch);
                let jobs: Vec<CommitJob> = s.jobs.drain(..n).collect();
                let moved = !jobs.is_empty();
                self.commit_batch(&mut s.builder, jobs);
                moved
            },
            LaneId::Log => self.log_step(&mut s.log, lock(&self.sh)).1,
            LaneId::Ckpt => self.ck_step(&mut s.ck, lock(&self.sh)).1,
        }
    }
}
