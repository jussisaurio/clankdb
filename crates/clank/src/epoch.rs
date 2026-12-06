//! Epoch construction: the pure part of the commit lane.
//!
//! A batch of commit requests is decided by the verified `validate_batch`
//! against the commit history. The committed transactions' writes become
//! one epoch record (DML merged per table by the verified `coalesce`, DDL a
//! barrier) and the next head state. Nothing here does I/O or blocks: the
//! commit lane (`commit.rs`) submits the record to the engine machine and
//! sends the replies.
//!
//! The builder is the only writer of the history and of the head state, so
//! commit order is a pure function of the order in which requests arrive.
use crate::commit::{Ack, CommitJob, Ddl};
use crate::error::Error;
use crate::state::{apply_log_ops, DbState};
use clank_spec::KeyOp;
use clank_txn::{coalesce, validate_batch, History};
use clank_wal::{encode_record, EpochRecord, LogOp};
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

/// The epoch of one batch's committed transactions.
pub struct Epoch {
    pub epoch: u64,
    /// The encoded epoch record.
    pub payload: Vec<u8>,
    /// The head state after the epoch.
    pub state: Arc<DbState>,
    /// The committed transactions' replies, owed the epoch once durable.
    pub acks: Vec<Ack>,
}

/// What a batch decided.
pub struct Built {
    pub epoch: Option<Epoch>,
    /// Replies owed `Error::Conflict`.
    pub conflicts: Vec<Ack>,
    /// Applying the epoch failed: a page write failed (`Error::Io`), or the
    /// batch does not apply (a bug if validation is sound). These replies
    /// are owed the error, and the database must stop.
    pub failed: Option<(Error, Vec<Ack>)>,
}

/// The head state and the commit history.
pub struct EpochBuilder {
    head: Arc<DbState>,
    history: History,
    hist_sizes: VecDeque<usize>,
    hist_keys: usize,
    /// Keep at most this many epochs of write sets...
    max_epochs: usize,
    /// ...and at most this many keys in total.
    max_keys: usize,
}

impl EpochBuilder {
    pub fn new(head: Arc<DbState>, max_epochs: usize, max_keys: usize) -> EpochBuilder {
        let history = History::new(head.epoch);
        EpochBuilder { head, history, hist_sizes: VecDeque::new(), hist_keys: 0, max_epochs, max_keys }
    }

    /// The epoch of the head state: the newest decided epoch.
    pub fn head_epoch(&self) -> u64 {
        self.head.epoch
    }

    /// Decide a batch, build its epoch record and advance the head state.
    pub fn build(&mut self, jobs: Vec<CommitJob>) -> Built {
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
        let mut conflicts = Vec::new();
        for ((ddl, tops, reply), ok) in rest.into_iter().zip(decided) {
            if !ok {
                conflicts.push(reply);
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
        if acks.is_empty() {
            return Built { epoch: None, conflicts, failed: None };
        }

        let epoch = self.head.epoch.saturating_add(1);
        let rec = EpochRecord { epoch, ops };
        let mut payload = Vec::new();
        encode_record(&rec, &mut payload);
        let mut next = (*self.head).clone();
        if let Err(e) = apply_log_ops(&mut next, rec.ops) {
            return Built { epoch: None, conflicts, failed: Some((e, acks)) };
        }
        next.epoch = epoch;
        self.head = Arc::new(next);

        let n = union.len();
        self.history.push(union);
        self.hist_sizes.push_back(n);
        self.hist_keys = self.hist_keys.saturating_add(n);
        self.prune();
        Built { epoch: Some(Epoch { epoch, payload, state: self.head.clone(), acks }), conflicts, failed: None }
    }

    fn prune(&mut self) {
        if self.hist_sizes.len() <= self.max_epochs && self.hist_keys <= self.max_keys {
            return;
        }
        // Prune in bulk (down to half the budget) to amortize.
        let mut dropped = 0u64;
        while self.hist_sizes.len() > 1
            && (self.hist_sizes.len() > self.max_epochs / 2 || self.hist_keys > self.max_keys / 2)
        {
            let Some(n) = self.hist_sizes.pop_front() else { break };
            self.hist_keys = self.hist_keys.saturating_sub(n);
            dropped = dropped.saturating_add(1);
        }
        let upto = self.history.base().saturating_add(dropped);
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
