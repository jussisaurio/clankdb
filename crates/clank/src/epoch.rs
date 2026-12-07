//! Epoch construction: the pure part of the commit lane.
//!
//! A batch of commit requests is decided by the verified `validate_batch`
//! against the commit history. The committed transactions' writes become
//! one epoch record (DML merged per table by the verified `coalesce`, DDL a
//! barrier) and the next head state. The record is kept in parts, which the
//! verified `parts_valid` checks (replay's `into_parts` gives back exactly
//! these parts), the verified `Payload::encode` encodes and `apply_parts`
//! applies, through the verified `Tables::apply_parts`, without copying
//! the rows. Both are specified by the same operations (`parts_ops`).
//! Nothing here does I/O or blocks: the commit lane (`commit.rs`) submits
//! the record to the engine machine and sends the replies.
//!
//! The builder is the only writer of the history and of the head state, so
//! commit order is a pure function of the order in which requests arrive.
use crate::commit::{Ack, CommitJob, Ddl};
use crate::error::Error;
use crate::state::{apply_parts, DbState};
use clank_durable::engine::Payload;
use clank_spec::KeyOp;
use clank_txn::{coalesce_checked, validate_batch, CommitRequest, History};
use clank_wal::{parts_valid, LogOp, RecordPart};
use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;

/// The epoch of one batch's committed transactions.
pub struct Epoch {
    pub epoch: u64,
    /// The encoded epoch record.
    pub payload: Payload,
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
    /// Applying the epoch failed: a page write failed (`Error::Io`), the
    /// batch does not apply (a bug if validation is sound), its record's
    /// parts are not well-formed (a bug; nothing is logged), or the epoch
    /// numbers have run out. These replies are owed the error, and the
    /// database must stop.
    pub failed: Option<(Error, Vec<Ack>)>,
    /// The record's parts. The commit lane frees them after it submits the
    /// record, so that the frees overlap the log write.
    pub spent: Vec<RecordPart>,
}

/// Records with at least this many operations are encoded on another
/// thread while they apply.
const PAR_OPS: usize = 4096;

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

    /// Whether `req` conflicts with the history alone (as a batch of one).
    pub fn conflicts_alone(&self, req: &CommitRequest) -> bool {
        let (decided, _) = validate_batch(&self.history, std::slice::from_ref(req));
        decided.first() != Some(&true)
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
        let mut parts: Vec<RecordPart> = Vec::new();
        let mut acc: BTreeMap<u32, Vec<KeyOp>> = BTreeMap::new();
        let mut acks = Vec::new();
        let mut conflicts = Vec::new();
        let mut unsorted = false;
        for ((ddl, tops, reply), ok) in rest.into_iter().zip(decided) {
            if !ok {
                conflicts.push(reply);
                continue;
            }
            if !ddl.is_empty() {
                flush(&mut acc, &mut parts);
                for d in ddl {
                    parts.push(RecordPart::Op(match d {
                        Ddl::Create(def) => LogOp::CreateTable(def),
                        Ddl::Drop(table) => LogOp::DropTable { table },
                    }));
                }
            }
            for (t, v) in tops {
                match acc.get_mut(&t) {
                    // `None` only for a batch that is not sorted, which
                    // `into_ops` rules out.
                    Some(prev) => match coalesce_checked(prev, &v) {
                        Some(m) => *prev = m,
                        None => unsorted = true,
                    },
                    None => {
                        acc.insert(t, v);
                    },
                }
            }
            acks.push(reply);
        }
        flush(&mut acc, &mut parts);
        if acks.is_empty() {
            return Built { epoch: None, conflicts, failed: None, spent: Vec::new() };
        }
        if unsorted {
            let e = Error::Corrupt("internal: unsorted write batch".to_owned());
            return Built { epoch: None, conflicts, failed: Some((e, acks)), spent: Vec::new() };
        }

        // Verified check (`parts_wf`): replay's `into_parts` of the logged
        // record gives back exactly these parts (`lemma_into_parts_inv`).
        if !parts_valid(&parts) {
            let e = Error::Corrupt("ill-formed epoch record parts".to_owned());
            return Built { epoch: None, conflicts, failed: Some((e, acks)), spent: Vec::new() };
        }
        let epoch = self.head.epoch.saturating_add(1);
        let n = parts.iter().fold(0usize, |n, p| {
            n.saturating_add(match p {
                RecordPart::Op(_) => 1,
                RecordPart::Writes { ops, .. } => ops.len(),
            })
        });
        // A guess at the size, so that the buffer rarely grows.
        let cap = n.saturating_mul(96);
        let mut next = (*self.head).clone();
        let (applied, payload) = if n < PAR_OPS {
            let payload = Payload::encode(epoch, &parts, cap);
            (apply_parts(&mut next, &parts), payload)
        } else {
            // The encoding and the application only read the parts.
            rayon::join(|| apply_parts(&mut next, &parts), || Payload::encode(epoch, &parts, cap))
        };
        if let Err(e) = applied {
            return Built { epoch: None, conflicts, failed: Some((e, acks)), spent: Vec::new() };
        }
        // The verified history refuses the write set when its latest epoch
        // is `u64::MAX`: the epoch numbers have run out.
        let n = union.len();
        if !self.history.push(union) {
            let e = Error::Corrupt("epoch numbers exhausted".to_owned());
            return Built { epoch: None, conflicts, failed: Some((e, acks)), spent: Vec::new() };
        }
        next.epoch = epoch;
        self.head = Arc::new(next);

        self.hist_sizes.push_back(n);
        self.hist_keys = self.hist_keys.saturating_add(n);
        self.prune();
        Built {
            epoch: Some(Epoch { epoch, payload, state: self.head.clone(), acks }),
            conflicts,
            failed: None,
            spent: parts,
        }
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

/// One nonempty writes part per table, in table order. The builder flushes
/// only before a DDL part and at the end, so the parts are well-formed
/// (`parts_valid`).
fn flush(acc: &mut BTreeMap<u32, Vec<KeyOp>>, parts: &mut Vec<RecordPart>) {
    for (table, ops) in std::mem::take(acc) {
        if !ops.is_empty() {
            parts.push(RecordPart::Writes { table, ops });
        }
    }
}
