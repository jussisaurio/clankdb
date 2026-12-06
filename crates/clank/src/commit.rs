//! The commit pipeline: one committer thread (deterministic validation and
//! state construction) feeding one log-writer thread (group commit).
//!
//! ```text
//!  txns ──CMsg──▶ committer ──WMsg──▶ writer ──▶ publish snapshot + ack
//!                 validate_batch       LogWriter (verified machine):
//!                 coalesce, apply      frame_record, write, fsync
//! ```
//!
//! The committer is the only writer of the history and of the head state, so
//! commit order is a pure function of the order in which requests arrive.
//! Snapshots are published only after their epoch is durable, so no reader
//! ever observes state that could be lost in a crash.
#![expect(clippy::disallowed_methods, clippy::disallowed_types, reason = "driver: listed in checks/effects.txt")]
use crate::durability::Files;
use crate::error::{Error, Result};
use crate::state::{apply_log_ops, DbState};
use arc_swap::ArcSwap;
use clank_durable::model::Res;
use clank_durable::writer::{LogWriter, WCmd, WFail};
use clank_durable::FileId;
use clank_spec::{KeyOp, TableDef};
use clank_txn::{coalesce, validate_batch, CommitRequest, History};
use clank_wal::{encode_record, EpochRecord, LogOp};
use std::collections::{BTreeMap, VecDeque};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, Sender, SyncSender, TryRecvError};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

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
    /// Seal the current log generation at an epoch boundary and start the
    /// next one. Replies with the (durable) state at that boundary and the
    /// new generation number.
    Rotate(SyncSender<Result<(Arc<DbState>, u64)>>),
    Shutdown,
}

enum WMsg {
    Epoch { payload: Vec<u8>, state: Arc<DbState>, acks: Vec<Ack> },
    Rotate { gen: u64, reply: SyncSender<Result<()>> },
    Shutdown,
}

/// Set once on the first failed log write; every later commit fails.
/// `set` flag checked lock-free on every statement; the message behind a
/// mutex only on the failure path.
#[derive(Default)]
pub struct Poison {
    set: std::sync::atomic::AtomicBool,
    msg: Mutex<Option<String>>,
}

impl Poison {
    pub fn set(&self, msg: String) {
        let mut g = self.msg.lock().unwrap();
        if g.is_none() {
            *g = Some(msg);
        }
        self.set.store(true, Ordering::Release);
    }

    pub fn check(&self) -> Result<()> {
        if !self.set.load(Ordering::Acquire) {
            return Ok(());
        }
        match &*self.msg.lock().unwrap() {
            None => Ok(()),
            Some(m) => Err(Error::Io(format!("database poisoned by earlier failure: {m}"))),
        }
    }
}

/// Epoch progress, for waiting on publication. After a conflict, a retry
/// that starts from a snapshot older than the conflicting commit is certain
/// to conflict again, so it first waits for that commit to be published.
#[derive(Default)]
pub struct EpochSignal {
    validated: AtomicU64,
    published: Mutex<u64>,
    cv: Condvar,
}

impl EpochSignal {
    /// Latest epoch decided by the committer (possibly not yet durable).
    pub fn validated(&self) -> u64 {
        self.validated.load(Ordering::Acquire)
    }

    fn publish(&self, epoch: u64) {
        let mut g = self.published.lock().unwrap();
        *g = (*g).max(epoch);
        self.cv.notify_all();
    }

    /// Block until `epoch` is published, or `limit` elapses (a poisoned
    /// pipeline never publishes again).
    pub fn wait_published(&self, epoch: u64, limit: Duration) {
        let deadline = Instant::now() + limit;
        let mut g = self.published.lock().unwrap();
        while *g < epoch {
            let now = Instant::now();
            if now >= deadline {
                return;
            }
            g = self.cv.wait_timeout(g, deadline - now).unwrap().0;
        }
    }
}

pub struct Tunables {
    pub max_batch: usize,
    /// Keep at most this many epochs of write sets...
    pub history_epochs: usize,
    /// ...and at most this many keys in total.
    pub history_keys: usize,
}

pub struct Committer {
    rx: Receiver<CMsg>,
    head: Arc<DbState>,
    history: History,
    hist_sizes: VecDeque<usize>,
    hist_keys: usize,
    gen: u64,
    wtx: Sender<WMsg>,
    poison: Arc<Poison>,
    signal: Arc<EpochSignal>,
    tun: Tunables,
}

/// Spawn both pipeline threads. Returns their join handles.
#[allow(clippy::too_many_arguments)]
pub fn spawn(
    rx: Receiver<CMsg>,
    head: DbState,
    machine: LogWriter,
    files: Files,
    published: Arc<ArcSwap<DbState>>,
    poison: Arc<Poison>,
    log_bytes: Arc<AtomicU64>,
    signal: Arc<EpochSignal>,
    tun: Tunables,
) -> Vec<std::thread::JoinHandle<()>> {
    let (wtx, wrx) = std::sync::mpsc::channel();
    let history = History::new(head.epoch);
    let gen = machine.gen();
    signal.validated.store(head.epoch, Ordering::Release);
    signal.publish(head.epoch);
    let committer = Committer {
        rx,
        head: Arc::new(head),
        history,
        hist_sizes: VecDeque::new(),
        hist_keys: 0,
        gen,
        wtx,
        poison: poison.clone(),
        signal: signal.clone(),
        tun,
    };
    let writer = Writer { rx: wrx, m: machine, files, published, poison, log_bytes, signal, pending: VecDeque::new() };
    vec![
        std::thread::Builder::new().name("clank-commit".into()).spawn(move || committer.run()).unwrap(),
        std::thread::Builder::new().name("clank-log".into()).spawn(move || writer.run()).unwrap(),
    ]
}

impl Committer {
    fn run(mut self) {
        let mut jobs: Vec<CommitJob> = Vec::new();
        loop {
            let Ok(first) = self.rx.recv() else { break };
            let mut next = Some(first);
            // Gather everything already queued into one epoch (group commit).
            while let Some(msg) = next.take() {
                match msg {
                    CMsg::Commit(j) => jobs.push(j),
                    CMsg::Rotate(reply) => {
                        self.epoch(std::mem::take(&mut jobs));
                        self.rotate(reply);
                    },
                    CMsg::Shutdown => {
                        self.epoch(std::mem::take(&mut jobs));
                        let _ = self.wtx.send(WMsg::Shutdown);
                        return;
                    },
                }
                if jobs.len() < self.tun.max_batch {
                    match self.rx.try_recv() {
                        Ok(m) => next = Some(m),
                        Err(TryRecvError::Empty) => {},
                        Err(TryRecvError::Disconnected) => {},
                    }
                }
            }
            self.epoch(std::mem::take(&mut jobs));
        }
        let _ = self.wtx.send(WMsg::Shutdown);
    }

    fn rotate(&mut self, reply: SyncSender<Result<(Arc<DbState>, u64)>>) {
        if let Err(e) = self.poison.check() {
            let _ = reply.send(Err(e));
            return;
        }
        let gen = self.gen + 1;
        let (tx, rx) = std::sync::mpsc::sync_channel(1);
        if self.wtx.send(WMsg::Rotate { gen, reply: tx }).is_err() {
            let _ = reply.send(Err(Error::Closed));
            return;
        }
        match rx.recv() {
            Ok(Ok(())) => {
                self.gen = gen;
                let _ = reply.send(Ok((self.head.clone(), gen)));
            },
            Ok(Err(e)) => {
                let _ = reply.send(Err(e));
            },
            Err(_) => {
                let _ = reply.send(Err(Error::Closed));
            },
        }
    }

    /// Decide a batch, build its epoch record, advance the head state.
    fn epoch(&mut self, jobs: Vec<CommitJob>) {
        if jobs.is_empty() {
            return;
        }
        if let Err(e) = self.poison.check() {
            for j in jobs {
                let _ = j.reply.send(Err(e.clone()));
            }
            return;
        }
        let mut reqs = Vec::with_capacity(jobs.len());
        let mut rest = Vec::with_capacity(jobs.len());
        for j in jobs {
            reqs.push(j.req);
            rest.push((j.ddl, j.ops, j.reply));
        }
        // Verified: decisions are exactly `decisions(history, reqs)` and
        // `union` is the sorted union of the committed write sets.
        let (decided, union) = validate_batch(&self.history, &reqs);

        // Serial order = batch order. DML of consecutive committed txns is
        // merged per table (verified `coalesce`: later wins); a txn with DDL
        // is a barrier, so the record replays in true serial order.
        let mut ops: Vec<LogOp> = Vec::new();
        let mut acc: BTreeMap<u32, Vec<KeyOp>> = BTreeMap::new();
        let mut acks = Vec::new();
        let mut conflicted = Vec::new();
        for ((ddl, tops, reply), ok) in rest.into_iter().zip(decided) {
            if !ok {
                conflicted.push(reply);
                continue;
            }
            if !ddl.is_empty() {
                flush(&mut acc, &mut ops);
                for d in ddl {
                    ops.push(match d {
                        Ddl::Create(def) => LogOp::CreateTable(def),
                        Ddl::Drop(table) => LogOp::DropTable { table },
                    });
                }
            }
            for (t, v) in tops {
                match acc.get_mut(&t) {
                    Some(prev) => *prev = coalesce(prev, &v),
                    None => {
                        acc.insert(t, v);
                    },
                }
            }
            acks.push(reply);
        }
        flush(&mut acc, &mut ops);
        // Conflicts are reported after the head advances, so a conflicted
        // client can wait for everything it conflicted with to be published.
        let reply_conflicts = |s: &Self, v: Vec<Ack>| {
            s.signal.validated.store(s.head.epoch, Ordering::Release);
            for r in v {
                let _ = r.send(Err(Error::Conflict));
            }
        };
        if acks.is_empty() {
            reply_conflicts(self, conflicted);
            return;
        }

        let epoch = self.head.epoch + 1;
        let rec = EpochRecord { epoch, ops };
        let mut payload = Vec::new();
        encode_record(&rec, &mut payload);
        let mut next = (*self.head).clone();
        if let Err(e) = apply_log_ops(&mut next, rec.ops) {
            // Unreachable if validation is sound; never let it go silent.
            self.poison.set(format!("internal: commit apply failed: {e}"));
            for a in acks {
                let _ = a.send(Err(e.clone()));
            }
            return;
        }
        next.epoch = epoch;
        self.head = Arc::new(next);
        reply_conflicts(self, conflicted);

        let n = union.len();
        self.history.push(union);
        self.hist_sizes.push_back(n);
        self.hist_keys += n;
        self.prune();

        let msg = WMsg::Epoch { payload, state: self.head.clone(), acks };
        if let Err(std::sync::mpsc::SendError(WMsg::Epoch { acks, .. })) = self.wtx.send(msg) {
            for a in acks {
                let _ = a.send(Err(Error::Closed));
            }
        }
    }

    fn prune(&mut self) {
        let over = |s: &Self| s.hist_sizes.len() > s.tun.history_epochs || s.hist_keys > s.tun.history_keys;
        if !over(self) {
            return;
        }
        // Prune in bulk (down to half the budget) to amortize.
        let mut drop = 0usize;
        while self.hist_sizes.len() > 1
            && (self.hist_sizes.len() > self.tun.history_epochs / 2 || self.hist_keys > self.tun.history_keys / 2)
        {
            self.hist_keys -= self.hist_sizes.pop_front().unwrap();
            drop += 1;
        }
        let upto = self.history.base() + drop as u64;
        self.history.prune(upto);
    }
}

fn flush(acc: &mut BTreeMap<u32, Vec<KeyOp>>, ops: &mut Vec<LogOp>) {
    for (table, v) in std::mem::take(acc) {
        for op in v {
            ops.push(match op.row {
                Some(row) => LogOp::Put { table, key: op.key, row },
                None => LogOp::Del { table, key: op.key },
            });
        }
    }
}

/// Drives the verified log writer (`clank_durable::writer`): it frames each
/// epoch's payload and decides every write, fsync, publication and
/// acknowledgement; this thread executes its commands.
struct Writer {
    rx: Receiver<WMsg>,
    m: LogWriter,
    files: Files,
    published: Arc<ArcSwap<DbState>>,
    poison: Arc<Poison>,
    log_bytes: Arc<AtomicU64>,
    signal: Arc<EpochSignal>,
    /// Framed epochs not yet acknowledged, oldest first.
    pending: VecDeque<(Arc<DbState>, Vec<Ack>)>,
}

impl Writer {
    fn run(mut self) {
        loop {
            let Ok(first) = self.rx.recv() else { return };
            let mut next = Some(first);
            while let Some(msg) = next.take() {
                match msg {
                    WMsg::Epoch { payload, state, acks } => {
                        let e = state.epoch;
                        self.pending.push_back((state, acks));
                        let c = match self.poison.check() {
                            Ok(()) => self.m.commit(e, &payload),
                            Err(_) => self.m.poison(),
                        };
                        // `Idle`: framed and buffered; anything else started
                        // a batch (the buffer is full) or failed.
                        let more = matches!(c, WCmd::Idle);
                        let _ = self.drive(c);
                        if more {
                            if let Ok(m) = self.rx.try_recv() {
                                next = Some(m);
                            }
                        }
                    },
                    WMsg::Rotate { gen, reply } => {
                        self.flush();
                        let _ = reply.send(self.rotate(gen));
                    },
                    WMsg::Shutdown => {
                        self.flush();
                        return;
                    },
                }
            }
            self.flush();
        }
    }

    /// One write + one fsync for everything framed so far, then publish the
    /// newest state and acknowledge (in epoch order).
    fn flush(&mut self) {
        let c = match self.poison.check() {
            Ok(()) => self.m.flush(),
            Err(_) if self.pending.is_empty() => return,
            Err(_) => self.m.poison(),
        };
        let _ = self.drive(c);
    }

    fn rotate(&mut self, gen: u64) -> Result<()> {
        if let Err(e) = self.poison.check() {
            let c = self.m.poison();
            let _ = self.drive(c);
            return Err(e);
        }
        let c = self.m.rotate(gen);
        self.drive(c)
    }

    /// Carry out the machine's commands until it is idle or fails.
    fn drive(&mut self, mut c: WCmd) -> Result<()> {
        loop {
            c = match c {
                WCmd::Idle => return Ok(()),
                WCmd::Io(io) => {
                    let r = self.files.run(io);
                    if let Some(v) = self.files.spare.take() {
                        if matches!(r, Res::Ok) {
                            self.log_bytes.fetch_add(v.len() as u64, Ordering::Relaxed);
                        }
                        self.m.recycle(v);
                    }
                    self.m.io_done(r)
                },
                WCmd::Publish(e) => {
                    // Every framed epoch up to `e` is durable.
                    if let Some((state, _)) = self.pending.iter().rev().find(|(s, _)| s.epoch == e) {
                        self.published.store(state.clone());
                    }
                    self.signal.publish(e);
                    self.m.step()
                },
                WCmd::Ack(e) => {
                    while self.pending.front().is_some_and(|(s, _)| s.epoch <= e) {
                        let (state, acks) = self.pending.pop_front().unwrap();
                        for a in acks {
                            let _ = a.send(Ok(state.epoch));
                        }
                    }
                    self.m.step()
                },
                WCmd::Rotated(g) => {
                    self.files.close(FileId::Log(g.saturating_sub(1)));
                    self.log_bytes.store(0, Ordering::Relaxed);
                    self.m.step()
                },
                WCmd::Fail(why) => {
                    let e = match why {
                        WFail::Io => self.files.take_err(),
                        WFail::Poisoned => match self.poison.check() {
                            Err(e) => e,
                            Ok(()) => Error::Io("log writer failed".into()),
                        },
                        WFail::Protocol => Error::Io("internal: log writer protocol violation".into()),
                    };
                    self.poison.set(e.to_string());
                    for (_, acks) in self.pending.drain(..) {
                        for a in acks {
                            let _ = a.send(Err(e.clone()));
                        }
                    }
                    return Err(e);
                },
            }
        }
    }
}
