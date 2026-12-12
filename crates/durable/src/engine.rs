//! The engine: the committer, the log writer and the checkpointer composed
//! into one sans-I/O machine that owns the checkpoint/rotation boundary and
//! the checkpoint trigger.
//!
//! Three lanes drive it; each takes one command at a time and reports its
//! completion:
//!
//! * the commit lane `submit`s each committed epoch's payload;
//! * the log lane runs `log_next`/`log_done`: the engine hands the queued
//!   epochs to the writer in order, flushes a batch when the queue is empty
//!   (group commit), and rotates the log when a checkpoint has sealed the
//!   queue and every epoch up to the boundary is acknowledged;
//! * the checkpoint lane runs `ck_next`/`ck_stream`/`ck_done`: a run seals
//!   the committer at the newest submitted epoch `b`, waits for the
//!   rotation to generation `g`, asks the driver for the image of the state
//!   at epoch `b` (`Image(g, b)`), and writes checkpoint `g` with
//!   `log_gen = g`.
//!
//! A run starts when the log has grown by `ckpt_bytes` since the last
//! rotation, or on `request`. Time is not an input: nothing here waits.
//!
//! THE ENGINE THEOREM (`Engine::lemma_safe`): each machine's safety
//! predicate holds for its whole trace (P1–P4, `co_props`); while nothing
//! failed, the writer has framed exactly the epochs the committer sent, on
//! the committer's generation, and the checkpoint's log generation is at
//! most the writer's (`aligned`); and the cut a checkpoint run writes is a
//! correct boundary: every epoch at or below `b` went to a generation below
//! `g`, every later epoch to `g` or later (`cut_ok`), and the request the
//! checkpointer runs is `(id g, epoch b, log_gen g)` (`ck_stream` or `ck_image`).
//!
//! THE LIFT (`Engine::lemma_lift`): the driver runs the two lanes' IO
//! concurrently, so their effects reach the disk in any order that keeps
//! each lane's own. A lane's effects are its machine's recorded
//! completions, then perhaps the completion, with any result, of the
//! command it was handed and has not reported yet (`owed`: each call that
//! hands out a command makes it the owed one, and the other lanes' calls
//! keep it). Started on one disk with no newer log generation or
//! checkpoint (`fresh_start`: what recovery leaves, given a listing of the
//! directory, `Recovery::finish`), the real disk after every interleaving of
//! such prefixes simulates the writer's ghost disk on every log
//! generation the checkpoint names, and the checkpointer's on the
//! manifest and every checkpoint (`lifted`, by induction:
//! `compose::lemma_lift`).
use crate::ckpt::*;
use crate::committer::*;
// Used only by proofs, which rustc builds erase: import it only when
// Verus keeps the ghost code.
#[cfg(verus_keep_ghost)]
use crate::compose::*;
use crate::model::*;
use crate::writer::*;
use clank_wal::*;
use vstd::prelude::*;

verus! {

/// Why a checkpoint run failed.
pub enum KFail {
    Io,
    /// A driver call out of protocol (a bug).
    Protocol,
    /// The engine has failed; no checkpoint is taken.
    Stopped,
}

/// A log-lane command.
pub enum LCmd {
    Idle,
    Io(Io),
    /// Every epoch up to this one is durable: publish it.
    Publish(u64),
    /// Acknowledge every epoch up to this one.
    Ack(u64),
    /// The log rotated to generation `g` (first) after boundary `b`
    /// (second): every epoch up to `b` is durable in older generations.
    Rotated(u64, u64),
    Fail(WFail),
}

/// A checkpoint-lane command. Runs are numbered from 1.
pub enum KCmd {
    Idle,
    /// The committer is sealed at this boundary; the log lane will rotate.
    Sealed(u64),
    /// Build the image of the state at epoch `b` (second) for checkpoint
    /// `g` (first), then call `ck_stream`, `ck_image`, or `ck_fail`.
    Image(u64, u64),
    Io(Io),
    /// Run `n` is complete; the manifest names this superblock.
    Done(u64, Superblock),
    /// Run `n` failed.
    Fail(u64, KFail),
}

enum Lane {
    /// The writer is idle or buffering.
    Ready,
    /// The writer published; `log_next` acknowledges.
    Step,
    /// An IO command of the writer is outstanding.
    Io,
}

enum KPhase {
    Idle,
    /// Sealed, waiting for the rotation.
    Sealed,
    /// Rotated, waiting for the driver to take the image request.
    Cut,
    /// The driver is building the image.
    Build,
    /// The checkpointer is running.
    Io,
}

/// The payloads `ps` submitted from epoch `e0 + 1` on encode the records
/// `hr`, one each, in epoch order.
pub open spec fn pays_rec(e0: u64, ps: Seq<Seq<u8>>, hr: Seq<RecordV>) -> bool {
    &&& hr.len() == ps.len()
    &&& forall|i: int|
        0 <= i < hr.len() ==> {
            &&& ps[i] == enc_record(#[trigger] hr[i])
            &&& record_encodable(hr[i])
            &&& hr[i].0 == e0 + i + 1
        }
}

/// An epoch's record, encoded: what the commit lane submits. It encodes
/// its record by construction, so the engine knows the records its
/// payloads carry (`Engine::recs`).
pub struct Payload {
    bytes: Vec<u8>,
    epoch: u64,
    rec: Ghost<RecordV>,
}

impl Payload {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.bytes@ == enc_record(self.rec@)
        &&& record_encodable(self.rec@)
        &&& self.rec@.0 == self.epoch
    }

    /// The record.
    pub closed spec fn rec(&self) -> RecordV {
        self.rec@
    }

    /// The record of epoch `epoch` whose operations are those of `parts`,
    /// encoded into a buffer of capacity `cap`.
    pub fn encode(epoch: u64, parts: &[RecordPart], cap: usize) -> (p: Payload)
        ensures
            p.rec() == (epoch, parts_ops(parts@)),
    {
        let mut bytes = Vec::with_capacity(cap);
        encode_parts(epoch, parts, &mut bytes);
        assert(bytes@ =~= enc_record((epoch, parts_ops(parts@))));
        Payload { bytes, epoch, rec: Ghost((epoch, parts_ops(parts@))) }
    }

    /// The epoch, and the encoded record.
    pub fn into_parts(self) -> (r: (u64, Vec<u8>))
        ensures
            r.0 == self.rec().0,
            r.1@ == enc_record(self.rec()),
            record_encodable(self.rec()),
    {
        proof {
            use_type_invariant(&self);
        }
        // Each field under another name: rustc then counts the ghost one
        // as read.
        let Payload { bytes: b, epoch: e, rec: _rec } = self;
        (e, b)
    }
}

/// The engine.
pub struct Engine {
    co: Committer,
    w: LogWriter,
    ck: Checkpointer,
    lane: Lane,
    kphase: KPhase,
    failed: bool,
    closed: bool,
    want: bool,
    runs: u64,
    /// The boundary of the current (or last) run.
    run_epoch: u64,
    cut_gen: u64,
    cut_epoch: u64,
    /// Bytes written to the log since the last rotation.
    log_bytes: u64,
    /// Bytes of the outstanding write.
    wbytes: u64,
    ckpt_bytes: u64,
    /// The records of the payloads submitted.
    recs: Ghost<Seq<RecordV>>,
}

// ------------------------------------------------------------- lemmas

pub proof fn lemma_pre_refl<A>(a: Seq<A>)
    ensures
        a.is_prefix_of(a),
{
    assert(a =~= a.subrange(0, a.len() as int));
}

pub proof fn lemma_pre_push<A>(a: Seq<A>, x: A)
    ensures
        a.is_prefix_of(a.push(x)),
{
    assert(a =~= a.push(x).subrange(0, a.len() as int));
}

pub proof fn lemma_pre_trans<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == c.subrange(0, a.len() as int)[i] by {
        assert(a[i] == b.subrange(0, a.len() as int)[i]);
        assert(b[i] == c.subrange(0, b.len() as int)[i]);
    }
    assert(a =~= c.subrange(0, a.len() as int));
}

/// The newest rotation is in the trace.
pub proof fn lemma_last_rot(t: Seq<CoFact>) -> (i: int)
    requires
        last_rot(t) is Some,
    ensures
        0 <= i < t.len(),
        t[i] == CoFact::Rotate(last_rot(t)->Some_0.0, last_rot(t)->Some_0.1),
    decreases t.len(),
{
    match t.last() {
        CoFact::Rotate(_, _) => (t.len() - 1) as int,
        _ => {
            let i = lemma_last_rot(t.drop_last());
            assert(t[i] == t.drop_last()[i]);
            i
        },
    }
}

/// The cut `(g, b)` separates the sent epochs: an epoch is at most `b`
/// exactly when it went to a generation below `g`.
pub open spec fn cut_ok(t: Seq<CoFact>, g: u64, b: u64) -> bool {
    forall|j: int| 0 <= j < t.len() && #[trigger] t[j] is Sent ==> (t[j]->Sent_0 <= b <==> t[j]->Sent_1 < g)
}

/// Each rotation of a committer trace is a correct cut.
pub proof fn lemma_rot_cut(e0: u64, g0: u64, t: Seq<CoFact>, i: int)
    requires
        co_all(e0, g0, t),
        0 <= i < t.len(),
        t[i] is Rotate,
    ensures
        cut_ok(t, t[i]->Rotate_0, t[i]->Rotate_1),
{
    lemma_seals(e0, g0, t);
    let (g, b) = (t[i]->Rotate_0, t[i]->Rotate_1);
    assert forall|j: int| 0 <= j < t.len() && #[trigger] t[j] is Sent implies (t[j]->Sent_0 <= b <==> t[j]->Sent_1
        < g) by {
        assert(j != i);
    }
}

/// The newest rotation of a committer trace is a correct cut.
pub proof fn lemma_cut(e0: u64, g0: u64, t: Seq<CoFact>)
    requires
        co_all(e0, g0, t),
        last_rot(t) is Some,
    ensures
        cut_ok(t, last_rot(t)->Some_0.0, last_rot(t)->Some_0.1),
{
    let i = lemma_last_rot(t);
    lemma_rot_cut(e0, g0, t, i);
}

/// The committer rotated to generation `g` at boundary `b`.
pub open spec fn has_rot(t: Seq<CoFact>, g: u64, b: u64) -> bool {
    exists|i: int| 0 <= i < t.len() && t[i] == CoFact::Rotate(g, b)
}

/// Each checkpoint requested in checkpointer trace `ct` is at a rotation of
/// committer trace `t`: its log generation and epoch are the rotation's
/// generation and boundary.
pub open spec fn reqs_cut(ct: Seq<Fact>, t: Seq<CoFact>) -> bool {
    forall|i: int| 0 <= i < ct.len() && #[trigger] ct[i] is Request ==> has_rot(t, ct[i]->Request_2, ct[i]->Request_1)
}

proof fn lemma_reqs_push(ct: Seq<Fact>, t: Seq<CoFact>, x: CoFact)
    requires
        reqs_cut(ct, t),
    ensures
        reqs_cut(ct, t.push(x)),
{
    assert forall|i: int| 0 <= i < ct.len() && #[trigger] ct[i] is Request implies has_rot(
        t.push(x),
        ct[i]->Request_2,
        ct[i]->Request_1,
    ) by {
        let j = choose|j: int| 0 <= j < t.len() && t[j] == CoFact::Rotate(ct[i]->Request_2, ct[i]->Request_1);
        assert(t.push(x)[j] == t[j]);
    }
}

/// The cut a start superblock `sb0` names is correct for a committer that
/// started at or after it: every sent epoch is past its checkpoint's, in
/// a generation it names.
proof fn lemma_sb0_cut(e0: u64, g0: u64, t: Seq<CoFact>, sb0: Superblock)
    requires
        co_all(e0, g0, t),
        crate::recovery::start_ep(sb0) <= e0,
        sb0.log_gen <= g0,
    ensures
        cut_ok(t, sb0.log_gen, crate::recovery::start_ep(sb0)),
{
    lemma_seals(e0, g0, t);
    assert forall|j: int| 0 <= j < t.len() && #[trigger] t[j] is Sent implies (t[j]->Sent_0
        <= crate::recovery::start_ep(sb0) <==> t[j]->Sent_1 < sb0.log_gen) by {
        lemma_sent_gen(e0, g0, t, j);
    }
}

// ------------------------------------------------------------- machine

impl Engine {
    pub closed spec fn committer(&self) -> Committer {
        self.co
    }

    pub closed spec fn writer(&self) -> LogWriter {
        self.w
    }

    pub closed spec fn checkpointer(&self) -> Checkpointer {
        self.ck
    }

    pub closed spec fn has_failed(&self) -> bool {
        self.failed
    }

    /// The records of the payloads submitted, in epoch order.
    pub closed spec fn recs(&self) -> Seq<RecordV> {
        self.recs@
    }

    /// The disk the log writer's completions leave, from its start disk.
    pub open spec fn wdisk(&self) -> DiskM {
        disk_of(self.writer().d0(), self.writer().trace())
    }

    /// The log lane's outstanding IO command, if any: the one `log_done`
    /// completes.
    pub closed spec fn log_owed(&self) -> Option<IoV> {
        if self.lane is Io && !self.failed {
            self.w.owed()
        } else {
            None
        }
    }

    /// The cut of the checkpoint run in progress, once the log rotated:
    /// generation and boundary.
    pub closed spec fn cut(&self) -> Option<(u64, u64)> {
        match self.kphase {
            KPhase::Cut | KPhase::Build | KPhase::Io => Some((self.cut_gen, self.cut_epoch)),
            _ => None,
        }
    }

    /// The writer has framed exactly the epochs the committer sent, on the
    /// committer's generation; the checkpoint names no newer generation.
    pub open spec fn aligned(&self) -> bool {
        let w = self.writer();
        let co = self.committer();
        let ck = self.checkpointer();
        &&& last_epoch(w.e0(), w.trace()) == co.e0() + nsent(co.trace())
        &&& cur_gen(w.g0(), w.trace()) == co_gen(co.g0(), co.trace())
        &&& cur_sb(ck.sb0(), ck.trace()).log_gen <= cur_gen(w.g0(), w.trace())
    }

    /// Everything but the failure flag.
    closed spec fn frame(&self) -> bool {
        &&& self.co.inv()
        &&& self.w.inv()
        &&& self.ck.inv()
        &&& self.co.e0() == self.w.e0()
        &&& self.co.g0() == self.w.g0()
        &&& frs(self.w.trace()).is_prefix_of(co_frs(self.co.trace()))
        &&& pays_rec(self.co.e0(), subs(self.co.trace()), self.recs@)
        &&& reqs_cut(self.ck.trace(), self.co.trace())
        &&& match self.kphase {
            KPhase::Idle => !self.failed ==> sealed(self.co.trace()) is None,
            KPhase::Sealed => sealed(self.co.trace()) is Some,
            _ => sealed(self.co.trace()) is None && last_rot(self.co.trace()) == Some(
                (self.cut_gen, self.cut_epoch),
            ),
        }
    }

    closed spec fn core(&self) -> bool {
        &&& self.frame()
        &&& self.failed == failed(self.w.trace())
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.core()
        &&& !self.failed ==> self.aligned()
    }

    /// The machines started on one disk with no log generation above the
    /// writer's and no checkpoint above the superblock's: what recovery
    /// leaves, given a listing of the directory (`Recovery::finish`, `new`).
    pub open spec fn fresh_start(&self) -> bool {
        let d0 = self.writer().d0();
        &&& self.checkpointer().d0() == d0
        &&& logs_fresh(d0, self.writer().g0())
        &&& ckpts_fresh(d0, self.checkpointer().sb0().ckpt_id)
    }

    /// `self` is `o` after zero or more steps: the same machines, whose
    /// traces have only grown.
    pub open spec fn extends(self, o: Engine) -> bool {
        &&& self.writer().d0() == o.writer().d0()
        &&& self.writer().g0() == o.writer().g0()
        &&& self.writer().e0() == o.writer().e0()
        &&& self.checkpointer().d0() == o.checkpointer().d0()
        &&& self.checkpointer().sb0() == o.checkpointer().sb0()
        &&& self.committer().e0() == o.committer().e0()
        &&& self.committer().g0() == o.committer().g0()
        &&& o.writer().trace().is_prefix_of(self.writer().trace())
        &&& o.checkpointer().trace().is_prefix_of(self.checkpointer().trace())
        &&& o.committer().trace().is_prefix_of(self.committer().trace())
    }

    proof fn lemma_ext_refl(a: Engine)
        ensures
            a.extends(a),
    {
        lemma_pre_refl(a.w.trace());
        lemma_pre_refl(a.ck.trace());
        lemma_pre_refl(a.co.trace());
    }

    proof fn lemma_ext_trans(a: Engine, b: Engine, c: Engine)
        requires
            b.extends(a),
            c.extends(b),
        ensures
            c.extends(a),
    {
        lemma_pre_trans(a.w.trace(), b.w.trace(), c.w.trace());
        lemma_pre_trans(a.ck.trace(), b.ck.trace(), c.ck.trace());
        lemma_pre_trans(a.co.trace(), b.co.trace(), c.co.trace());
    }

    /// THE ENGINE THEOREM.
    pub proof fn lemma_safe(&self)
        requires
            self.inv(),
        ensures
            every(self.writer().trace(), wq(self.writer().d0(), self.writer().g0(), self.writer().e0())),
            every(self.checkpointer().trace(), cq(self.checkpointer().sb0(), self.checkpointer().d0())),
            co_all(self.committer().e0(), self.committer().g0(), self.committer().trace()),
            co_props(self.committer().e0(), self.committer().g0(), self.committer().trace()),
            self.committer().e0() == self.writer().e0(),
            self.committer().g0() == self.writer().g0(),
            self.has_failed() == failed(self.writer().trace()),
            !self.has_failed() ==> self.aligned(),
            pays_rec(self.writer().e0(), subs(self.committer().trace()), self.recs()),
            ({
                let f = frs(self.writer().trace());
                let ct = self.committer().trace();
                &&& f.is_prefix_of(co_frs(ct))
                &&& f.len() <= subs(ct).len()
                &&& forall|i: int|
                    0 <= i < f.len() ==> #[trigger] f[i].0 == self.writer().e0() + i + 1 && f[i].2 == subs(ct)[i]
            }),
            match self.cut() {
                Some((g, b)) => {
                    &&& last_rot(self.committer().trace()) == Some((g, b))
                    &&& cut_ok(self.committer().trace(), g, b)
                },
                None => true,
            },
    {
        self.w.lemma_safe();
        self.ck.lemma_safe();
        self.co.lemma_safe();
        lemma_co_frs(self.co.e0(), self.co.g0(), self.co.trace());
        let f = frs(self.w.trace());
        let cf = co_frs(self.co.trace());
        assert forall|i: int| 0 <= i < f.len() implies #[trigger] f[i].0 == self.writer().e0() + i + 1 && f[i].2
            == subs(self.co.trace())[i] by {
            assert(f[i] == cf.subrange(0, f.len() as int)[i]);
        }
        if self.cut() is Some {
            lemma_cut(self.co.e0(), self.co.g0(), self.co.trace());
        }
    }

    /// LOG GC THROUGH CHECKPOINT AND RECOVERY. Each checkpoint requested,
    /// and so each superblock written to the manifest, is at a rotation
    /// (`reqs_cut`), so it is a correct cut: its checkpoint id is not 0, so
    /// recovery starts from its epoch (`start_ep`), and the generations it
    /// names hold exactly the sent epochs after it. So is the current
    /// superblock; the start one if the committer started at or after it
    /// (`Recovery::finish`). Recovery from any of them gets each sent epoch
    /// once, from the checkpoint or from a log generation that garbage
    /// collection keeps (`lifted`).
    pub proof fn lemma_gc(&self)
        requires
            self.inv(),
        ensures
            ({
                let ct = self.checkpointer().trace();
                let co = self.committer();
                forall|i: int|
                    0 <= i < ct.len() && #[trigger] ct[i] is Request ==> {
                        &&& ct[i]->Request_0 != 0
                        &&& cut_ok(co.trace(), ct[i]->Request_2, ct[i]->Request_1)
                        &&& co.g0() < ct[i]->Request_2
                        &&& co.e0() <= ct[i]->Request_1 <= co.e0() + subs(co.trace()).len()
                    }
            }),
            ({
                let sb0 = self.checkpointer().sb0();
                let cur = cur_sb(sb0, self.checkpointer().trace());
                let co = self.committer();
                cur != sb0 || (crate::recovery::start_ep(sb0) <= co.e0() && sb0.log_gen <= co.g0())
                    ==> cut_ok(co.trace(), cur.log_gen, crate::recovery::start_ep(cur))
            }),
    {
        let ct = self.ck.trace();
        let t = self.co.trace();
        let (e0, g0) = (self.co.e0(), self.co.g0());
        let (sb0, d0) = (self.ck.sb0(), self.ck.d0());
        self.ck.lemma_safe();
        self.co.lemma_safe();
        assert forall|i: int| 0 <= i < ct.len() && #[trigger] ct[i] is Request implies {
            &&& ct[i]->Request_0 != 0
            &&& cut_ok(t, ct[i]->Request_2, ct[i]->Request_1)
            &&& g0 < ct[i]->Request_2
            &&& e0 <= ct[i]->Request_1 <= e0 + subs(t).len()
        } by {
            lemma_req_id(sb0, d0, ct, i);
            let j = choose|j: int| 0 <= j < t.len() && t[j] == CoFact::Rotate(ct[i]->Request_2, ct[i]->Request_1);
            lemma_rot_cut(e0, g0, t, j);
            lemma_rot_bounds(e0, g0, t, j);
        }
        let cur = cur_sb(sb0, ct);
        if cur != sb0 {
            let i = lemma_cur_req(sb0, d0, ct);
            assert(ct[i]->Request_0 != 0);
        } else if crate::recovery::start_ep(sb0) <= e0 && sb0.log_gen <= g0 {
            lemma_sb0_cut(e0, g0, t, sb0);
        }
    }

    /// THE LIFT. `it` interleaves the writer's completions, perhaps ending
    /// in that of its owed command (result `rw`), with the checkpointer's
    /// (result `rc`): the real disk after `it` simulates each machine's
    /// ghost disk.
    pub proof fn lemma_lift(&self, it: Seq<(bool, Fact)>, rw: ResV, rc: ResV)
        requires
            self.inv(),
            self.fresh_start(),
            side(it, true).is_prefix_of(with_owed(self.writer().trace(), self.writer().owed(), rw)),
            side(it, false).is_prefix_of(
                with_owed(self.checkpointer().trace(), self.checkpointer().owed(), rc),
            ),
        ensures
            lifted(self.writer().d0(), self.checkpointer().sb0(), it),
            every(side(it, true), wq(self.writer().d0(), self.writer().g0(), self.writer().e0())),
            every(side(it, false), cq(self.checkpointer().sb0(), self.checkpointer().d0())),
    {
        let wq0 = wq(self.w.d0(), self.w.g0(), self.w.e0());
        let cq0 = cq(self.ck.sb0(), self.ck.d0());
        if self.w.owed() is Some {
            self.w.lemma_owed(rw);
        } else {
            self.w.lemma_safe();
        }
        if self.ck.owed() is Some {
            self.ck.lemma_owed(rc);
        } else {
            self.ck.lemma_safe();
        }
        lemma_every_prefix(side(it, true), with_owed(self.w.trace(), self.w.owed(), rw), wq0);
        lemma_every_prefix(side(it, false), with_owed(self.ck.trace(), self.ck.owed(), rc), cq0);
        crate::compose::lemma_lift(self.w.d0(), self.w.g0(), self.w.e0(), self.ck.sb0(), it);
    }

    /// THE LOG CRASH THEOREM. In any crash image `c` of the real disk after
    /// `it` (as in `lemma_lift`), each log generation from the writer's
    /// first and the current superblock's up to the current one survives,
    /// and wal's crash model admits it with at least its acknowledged
    /// payloads durable: `recover` returns a prefix of its payloads that
    /// holds them. Each one before the current one has all its payloads
    /// durable.
    pub proof fn lemma_crash(&self, it: Seq<(bool, Fact)>, rw: ResV, rc: ResV, c: DiskM)
        requires
            self.inv(),
            self.fresh_start(),
            side(it, true).is_prefix_of(with_owed(self.writer().trace(), self.writer().owed(), rw)),
            side(it, false).is_prefix_of(
                with_owed(self.checkpointer().trace(), self.checkpointer().owed(), rc),
            ),
            crash_disk(disk_of(self.writer().d0(), crate::compose::real(it)), c),
        ensures
            ({
                let wt = side(it, true);
                let g0 = self.writer().g0();
                let lg = cur_sb(self.checkpointer().sb0(), side(it, false)).log_gen;
                &&& forall|h: u64|
                    g0 <= h && lg <= h && h <= cur_gen(g0, wt) ==> #[trigger] log_survives(
                        c,
                        h,
                        pays(wt, h),
                        marks(wt, h),
                        acked_n(wt, h),
                    )
                &&& forall|h: u64|
                    g0 <= h && lg <= h && h < cur_gen(g0, wt) ==> #[trigger] log_survives(
                        c,
                        h,
                        pays(wt, h),
                        marks(wt, h),
                        pays(wt, h).len(),
                    )
            }),
    {
        let wq0 = wq(self.w.d0(), self.w.g0(), self.w.e0());
        let wt = side(it, true);
        let d0 = self.w.d0();
        self.lemma_lift(it, rw, rc);
        self.w.lemma_safe();
        if self.w.owed() is Some {
            self.w.lemma_owed(rw);
        }
        lemma_every_prefix(wt, with_owed(self.w.trace(), self.w.owed(), rw), wq0);
        lemma_w_crash(d0, self.w.g0(), self.w.e0(), wt);
        let rd = disk_of(d0, crate::compose::real(it));
        let wd = disk_of(d0, wt);
        let lg = cur_sb(self.checkpointer().sb0(), side(it, false)).log_gen;
        let g0 = self.writer().g0();
        assert forall|h: u64| g0 <= h && lg <= h && h <= cur_gen(g0, wt) implies #[trigger] log_survives(
            c,
            h,
            pays(wt, h),
            marks(wt, h),
            acked_n(wt, h),
        ) by {
            let ms = marks(wt, h);
            assert(log_ok(wd, h, pays(wt, h), ms, acked_n(wt, h)));
            assert(sim_file(rd, wd, FileId::Log(h)));
            lemma_log_same(wd, rd, h, pays(wt, h), ms, acked_n(wt, h));
            lemma_log_crash(rd, c, h, pays(wt, h), ms, acked_n(wt, h));
        }
        assert forall|h: u64| g0 <= h && lg <= h && h < cur_gen(g0, wt) implies #[trigger] log_survives(
            c,
            h,
            pays(wt, h),
            marks(wt, h),
            pays(wt, h).len(),
        ) by {
            let p = pays(wt, h);
            let ms = marks(wt, h);
            assert(log_ok(wd, h, p, ms, acked_n(wt, h)));
            assert(log_durable(wd, wt, h));
            lemma_log_acked(wd, h, p, ms, acked_n(wt, h));
            assert(sim_file(rd, wd, FileId::Log(h)));
            lemma_log_same(wd, rd, h, p, ms, p.len());
            lemma_log_crash(rd, c, h, p, ms, p.len());
        }
    }

    /// THE CHECKPOINT CRASH THEOREM. In any crash image `c` of the real
    /// disk after `it` (as in `lemma_lift`), the manifest survives and
    /// names a superblock. Each superblock it names has log generations
    /// from at least the current superblock's, and is the start one, or
    /// that of a checkpoint request; its checkpoint survives as a crash
    /// image of a file that held exactly the start checkpoint or the
    /// request's image, durably (`ckpt_survives`).
    pub proof fn lemma_crash_ck(&self, it: Seq<(bool, Fact)>, rw: ResV, rc: ResV, c: DiskM)
        requires
            self.inv(),
            self.fresh_start(),
            side(it, true).is_prefix_of(with_owed(self.writer().trace(), self.writer().owed(), rw)),
            side(it, false).is_prefix_of(
                with_owed(self.checkpointer().trace(), self.checkpointer().owed(), rc),
            ),
            crash_disk(disk_of(self.writer().d0(), crate::compose::real(it)), c),
        ensures
            ({
                let sb0 = self.checkpointer().sb0();
                let ct = self.checkpointer().trace();
                let img0 = self.checkpointer().d0().files[FileId::Ckpt(sb0.ckpt_id)].durable;
                let lg = cur_sb(sb0, side(it, false)).log_gen;
                let m = c.files[FileId::Manifest].data;
                &&& c.files.contains_key(FileId::Manifest)
                &&& exists|s: Superblock| #[trigger] names_sb(m, s)
                &&& forall|s: Superblock| #[trigger]
                    names_sb(m, s) ==> s.log_gen >= lg && {
                        ||| s == sb0 && ckpt_survives(c, s, img0)
                        ||| exists|i: int| #[trigger] from_req(ct, i, s) && ckpt_survives(c, s, ct[i]->Request_3)
                    }
            }),
    {
        let sb0 = self.ck.sb0();
        let d0 = self.ck.d0();
        let ct = self.ck.trace();
        let st = side(it, false);
        let full = with_owed(ct, self.ck.owed(), rc);
        self.lemma_lift(it, rw, rc);
        self.ck.lemma_safe();
        self.ck.lemma_start();
        if self.ck.owed() is Some {
            self.ck.lemma_owed(rc);
        }
        lemma_every_prefix(st, full, cq(sb0, d0));
        lemma_ck_lift(sb0, d0, st, disk_of(d0, crate::compose::real(it)), c);
        let m = c.files[FileId::Manifest].data;
        let img0 = d0.files[FileId::Ckpt(sb0.ckpt_id)].durable;
        assert forall|s: Superblock| #[trigger] names_sb(m, s) implies s == sb0 && ckpt_survives(c, s, img0)
            || exists|i: int| #[trigger] from_req(ct, i, s) && ckpt_survives(c, s, ct[i]->Request_3) by {
            if !(s == sb0 && ckpt_survives(c, s, img0)) {
                let i = choose|i: int| #[trigger] from_req(st, i, s) && ckpt_survives(c, s, st[i]->Request_3);
                assert(st[i] == full.subrange(0, st.len() as int)[i]);
                if self.ck.owed() is Some && i == ct.len() {
                    assert(full[i] is Done);
                } else {
                    assert(full[i] == ct[i]);
                }
                assert(from_req(ct, i, s));
            }
        }
    }

    /// Start on a fresh writer (nothing done yet) and a checkpointer.
    /// Checkpoint runs start after `ckpt_bytes` of log.
    pub fn new(w: LogWriter, ck: Checkpointer, ckpt_bytes: u64) -> (e: Self)
        requires
            w.inv(),
            w.trace() == Seq::<Fact>::empty(),
            ck.inv(),
            ck.trace() == Seq::<Fact>::empty(),
        ensures
            e.inv(),
            e.writer().d0() == w.d0(),
            e.writer().g0() == w.g0(),
            e.writer().e0() == w.e0(),
            e.checkpointer().d0() == ck.d0(),
            e.checkpointer().sb0() == ck.sb0(),
            e.checkpointer().trace() == ck.trace(),
            e.committer().trace() == Seq::<CoFact>::empty(),
            e.committer().e0() == w.e0(),
            e.committer().g0() == w.g0(),
            w.d0() == ck.d0() && logs_fresh(w.d0(), w.g0()) && ckpts_fresh(w.d0(), ck.sb0().ckpt_id)
                ==> e.fresh_start(),
            e.wdisk() == w.d0(),
    {
        let co = Committer::new(w.epoch(), w.gen());
        let mut e = Engine {
            co,
            w,
            ck,
            lane: Lane::Ready,
            kphase: KPhase::Idle,
            failed: false,
            closed: false,
            want: false,
            runs: 0,
            run_epoch: 0,
            cut_gen: 0,
            cut_epoch: 0,
            log_bytes: 0,
            wbytes: 0,
            ckpt_bytes,
            recs: Ghost(Seq::empty()),
        };
        proof {
            lemma_pre_refl(Seq::<(u64, u64, Seq<u8>)>::empty());
        }
        if !e.aligned_now() {
            e.w.poison();
            e.failed = true;
        }
        e
    }

    fn aligned_now(&self) -> (b: bool)
        requires
            self.frame(),
        ensures
            b == self.aligned(),
    {
        self.w.epoch() == self.co.sent() && self.w.gen() == self.co.gen() && self.ck.cur().log_gen
            <= self.w.gen()
    }

    /// Stop: poison the writer.
    fn stop(&mut self) -> (r: LCmd)
        requires
            old(self).frame(),
        ensures
            final(self).inv(),
            final(self).failed,
            final(self).extends(*old(self)),
            final(self).w.owed() == old(self).w.owed(),
            final(self).ck == old(self).ck,
            final(self).co == old(self).co,
            final(self).kphase == old(self).kphase,
            r == LCmd::Fail(WFail::Protocol),
            final(self).wdisk() == old(self).wdisk(),
    {
        let ghost s0 = *self;
        self.w.poison();
        self.failed = true;
        proof {
            lemma_pre_refl(s0.ck.trace());
            lemma_pre_refl(s0.co.trace());
        }
        LCmd::Fail(WFail::Protocol)
    }

    /// Take the writer's command `c` (just returned by a writer call).
    fn on_w(&mut self, c: WCmd) -> (r: LCmd)
        requires
            old(self).frame(),
            !old(self).failed,
            w_cmd_ok(old(self).w.trace(), c),
            c is Io ==> old(self).w.owed() == Some(c->Io_0@),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            r is Io ==> final(self).w.owed() == Some(r->Io_0@),
            final(self).ck == old(self).ck,
            subs(final(self).co.trace()) == subs(old(self).co.trace()),
            nsent(final(self).co.trace()) == nsent(old(self).co.trace()),
            r is Idle ==> !final(self).failed && final(self).lane is Ready,
            final(self).wdisk() == old(self).wdisk(),
            r is Io ==> final(self).log_owed() == Some(r->Io_0@),
            r matches LCmd::Ack(a) ==> final(self).writer().trace().len() > 0 && final(self).writer().trace().last()
                == Fact::Ack(a),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if self.w.is_failed() {
            self.failed = true;
            return match c {
                WCmd::Fail(f) => LCmd::Fail(f),
                _ => LCmd::Fail(WFail::Protocol),
            };
        }
        if let WCmd::Rotated(g) = c {
            let ghost t = self.co.trace();
            match self.co.rotate(g) {
                None => {
                    return self.stop();
                },
                Some(b) => {
                    proof {
                        lemma_co_push(self.co.g0(), t, CoFact::Rotate(g, b));
                        lemma_pre_push(t, CoFact::Rotate(g, b));
                        lemma_reqs_push(self.ck.trace(), t, CoFact::Rotate(g, b));
                        lemma_pre_refl(s0.w.trace());
                        lemma_pre_refl(s0.ck.trace());
                    }
                    self.kphase = KPhase::Cut;
                    self.cut_gen = g;
                    self.cut_epoch = b;
                    self.log_bytes = 0;
                },
            }
        }
        if !self.aligned_now() {
            let ghost s1 = *self;
            let r = self.stop();
            proof {
                Self::lemma_ext_trans(s0, s1, *self);
            }
            return r;
        }
        match c {
            WCmd::Idle => {
                self.lane = Lane::Ready;
                LCmd::Idle
            },
            WCmd::Io(io) => {
                self.wbytes = match &io {
                    Io::WriteAt(_, _, b) => b.len() as u64,
                    _ => 0,
                };
                self.lane = Lane::Io;
                LCmd::Io(io)
            },
            WCmd::Publish(e) => {
                self.lane = Lane::Step;
                LCmd::Publish(e)
            },
            WCmd::Ack(e) => {
                self.lane = Lane::Ready;
                LCmd::Ack(e)
            },
            WCmd::Rotated(g) => {
                self.lane = Lane::Ready;
                LCmd::Rotated(g, self.cut_epoch)
            },
            WCmd::Fail(_) => {
                let ghost s1 = *self;
                let r = self.stop();
                proof {
                    Self::lemma_ext_trans(s0, s1, *self);
                }
                r
            },
        }
    }

    /// Hand the queued epochs to the writer, flush, and rotate when the
    /// seal allows it.
    fn ready(&mut self) -> (r: LCmd)
        requires
            old(self).inv(),
            !old(self).failed,
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            r is Io ==> final(self).w.owed() == Some(r->Io_0@),
            final(self).ck == old(self).ck,
            final(self).wdisk() == old(self).wdisk(),
            r is Io ==> final(self).log_owed() == Some(r->Io_0@),
            r matches LCmd::Ack(a) ==> final(self).writer().trace().len() > 0 && final(self).writer().trace().last()
                == Fact::Ack(a),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        while self.co.can_send()
            invariant
                self.inv(),
                !self.failed,
                self.extends(*old(self)),
                self.ck == old(self).ck,
                self.wdisk() == old(self).wdisk(),
            decreases subs(self.co.trace()).len() - nsent(self.co.trace()),
        {
            let ghost s1 = *self;
            let ghost t = self.co.trace();
            let (e, p) = match self.co.send() {
                Some(x) => x,
                None => {
                    let r = self.stop();
                    proof {
                        Self::lemma_ext_trans(*old(self), s1, *self);
                    }
                    return r;
                },
            };
            proof {
                let x = CoFact::Sent(e, co_gen(self.co.g0(), t), p@);
                lemma_co_push(self.co.g0(), t, x);
                lemma_pre_push(t, x);
                lemma_reqs_push(self.ck.trace(), t, x);
                s1.w.lemma_safe();
                s1.co.lemma_safe();
                lemma_frs_len(s1.w.d0(), s1.w.g0(), s1.w.e0(), s1.w.trace());
                lemma_co_frs(s1.co.e0(), s1.co.g0(), t);
                assert(co_frs(t).subrange(0, co_frs(t).len() as int) =~= co_frs(t));
                assert(frs(s1.w.trace()) == co_frs(t));
            }
            let c = self.w.commit(e, &p);
            let ghost s2 = *self;
            proof {
                let x3 = (e, co_gen(self.co.g0(), t), p@);
                lemma_pre_push(co_frs(t), x3);
                lemma_pre_refl(co_frs(t).push(x3));
                lemma_pre_refl(s1.ck.trace());
                Self::lemma_ext_trans(*old(self), s1, s2);
            }
            let r = self.on_w(c);
            proof {
                Self::lemma_ext_trans(*old(self), s2, *self);
            }
            if !matches!(r, LCmd::Idle) {
                return r;
            }
        }
        let ghost s3 = *self;
        let c = self.w.flush();
        let ghost s4 = *self;
        proof {
            lemma_pre_refl(s3.ck.trace());
            lemma_pre_refl(s3.co.trace());
            Self::lemma_ext_trans(*old(self), s3, s4);
        }
        let r = self.on_w(c);
        proof {
            Self::lemma_ext_trans(*old(self), s4, *self);
        }
        if !matches!(r, LCmd::Idle) {
            return r;
        }
        if self.co.can_rotate() && self.co.gen() < u64::MAX {
            let ghost s5 = *self;
            let c = self.w.rotate(self.co.gen() + 1);
            let ghost s6 = *self;
            proof {
                lemma_pre_refl(s5.ck.trace());
                lemma_pre_refl(s5.co.trace());
                Self::lemma_ext_trans(*old(self), s5, s6);
            }
            let r = self.on_w(c);
            proof {
                Self::lemma_ext_trans(*old(self), s6, *self);
            }
            return r;
        }
        LCmd::Idle
    }

    /// The log lane's next command. `Idle`: nothing to do until the next
    /// `submit` or checkpoint seal.
    pub fn log_next(&mut self) -> (r: LCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            r is Io ==> final(self).writer().owed() == Some(r->Io_0@),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
            final(self).wdisk() == old(self).wdisk(),
            r is Io ==> final(self).log_owed() == Some(r->Io_0@),
            r matches LCmd::Ack(a) ==> final(self).writer().trace().len() > 0 && final(self).writer().trace().last()
                == Fact::Ack(a),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if self.failed {
            return LCmd::Idle;
        }
        match self.lane {
            Lane::Io => self.stop(),
            Lane::Step => {
                let c = self.w.step();
                let ghost s1 = *self;
                proof {
                    lemma_pre_refl(s0.ck.trace());
                    lemma_pre_refl(s0.co.trace());
                }
                let r = self.on_w(c);
                proof {
                    Self::lemma_ext_trans(s0, s1, *self);
                }
                if matches!(r, LCmd::Idle) {
                    let ghost s2 = *self;
                    let r = self.ready();
                    proof {
                        Self::lemma_ext_trans(s0, s2, *self);
                    }
                    r
                } else {
                    r
                }
            },
            Lane::Ready => self.ready(),
        }
    }

    /// The log lane's IO command completed with `r`.
    pub fn log_done(&mut self, r: Res) -> (c: LCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            c is Io ==> final(self).writer().owed() == Some(c->Io_0@),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
            old(self).log_owed() matches Some(io) ==> final(self).wdisk() == io_effect(
                old(self).wdisk(),
                io,
                if r is Ok {
                    ResV::Ok
                } else {
                    ResV::Err
                },
            ),
            old(self).log_owed() is None ==> final(self).wdisk() == old(self).wdisk(),
            c is Io ==> final(self).log_owed() == Some(c->Io_0@),
            c matches LCmd::Ack(a) ==> final(self).writer().trace().len() > 0 && final(self).writer().trace().last()
                == Fact::Ack(a),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if self.failed {
            return LCmd::Idle;
        }
        if !matches!(self.lane, Lane::Io) {
            return self.stop();
        }
        if matches!(r, Res::Ok) {
            self.log_bytes = if self.log_bytes > u64::MAX - self.wbytes {
                u64::MAX
            } else {
                self.log_bytes + self.wbytes
            };
            if self.log_bytes >= self.ckpt_bytes && matches!(self.kphase, KPhase::Idle) && !self.closed {
                self.want = true;
            }
        }
        self.wbytes = 0;
        let c = self.w.io_done(r);
        let ghost s1 = *self;
        proof {
            lemma_pre_refl(s0.ck.trace());
            lemma_pre_refl(s0.co.trace());
        }
        let x = self.on_w(c);
        proof {
            Self::lemma_ext_trans(s0, s1, *self);
        }
        if matches!(x, LCmd::Idle) {
            let ghost s2 = *self;
            let x = self.ready();
            proof {
                Self::lemma_ext_trans(s0, s2, *self);
            }
            x
        } else {
            x
        }
    }

    /// The commit lane: payload `p`, whose epoch must be the next one
    /// (`submitted() + 1`). False if the engine failed or the epoch is not
    /// the next one (nothing changes).
    pub fn submit(&mut self, p: Payload) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
            ok ==> final(self).committer().trace() == old(self).committer().trace().push(
                CoFact::Submit(p.rec().0, enc_record(p.rec())),
            ),
            ok ==> final(self).recs() == old(self).recs().push(p.rec()),
            !ok ==> final(self).recs() == old(self).recs(),
            final(self).writer() == old(self).writer(),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if self.failed {
            return false;
        }
        let ghost r = p.rec();
        let (e, payload) = p.into_parts();
        let ghost t = self.co.trace();
        let ghost hr = self.recs@;
        let ok = self.co.submit(e, payload);
        if ok {
            self.recs = Ghost(hr.push(r));
        }
        proof {
            let x = CoFact::Submit(e, payload@);
            lemma_co_push(self.co.g0(), t, x);
            lemma_pre_push(t, x);
            lemma_reqs_push(self.ck.trace(), t, x);
            if ok {
                let ps = subs(self.co.trace());
                assert(ps == subs(t).push(payload@));
                assert forall|i: int| 0 <= i < hr.len() + 1 implies {
                    &&& ps[i] == enc_record(#[trigger] hr.push(r)[i])
                    &&& record_encodable(hr.push(r)[i])
                    &&& hr.push(r)[i].0 == self.co.e0() + i + 1
                } by {
                    if i < hr.len() {
                        assert(ps[i] == subs(t)[i]);
                        assert(hr.push(r)[i] == hr[i]);
                    }
                }
            }
        }
        ok
    }

    /// Newest epoch submitted.
    pub fn submitted(&self) -> (e: u64)
        ensures
            self.inv() ==> e == self.committer().e0() + subs(self.committer().trace()).len(),
    {
        self.co.submitted()
    }

    /// The database failed elsewhere: stop.
    pub fn poison(&mut self) -> (c: LCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
            final(self).has_failed(),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if self.failed {
            return LCmd::Idle;
        }
        self.w.poison();
        self.failed = true;
        LCmd::Fail(WFail::Poisoned)
    }

    /// Return the buffer of a completed log write for reuse.
    pub fn recycle(&mut self, v: Vec<u8>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
    {
        self.w.recycle(v);
        proof {
            Self::lemma_ext_refl(*old(self));
        }
    }

    /// Ask for a checkpoint of every submitted epoch. Returns the number
    /// of the run that will serve the request: the run in progress if its
    /// boundary is the newest submitted epoch, else the run started next.
    pub fn request(&mut self) -> (n: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
    {
        proof {
            Self::lemma_ext_refl(*old(self));
        }
        if self.ck_busy() && !self.failed && self.run_epoch == self.co.submitted() {
            return self.runs;
        }
        self.want = true;
        self.runs.saturating_add(1)
    }

    /// Shutting down: start no new checkpoint run.
    pub fn close(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
    {
        self.closed = true;
        proof {
            Self::lemma_ext_refl(*old(self));
        }
    }

    /// The checkpoint lane's next command.
    pub fn ck_next(&mut self) -> (c: KCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
            c is Image ==> final(self).cut() == Some((c->Image_0, c->Image_1)),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        match self.kphase {
            KPhase::Idle => {
                if !self.want || self.closed {
                    return KCmd::Idle;
                }
                self.want = false;
                self.runs = self.runs.saturating_add(1);
                if self.failed {
                    return KCmd::Fail(self.runs, KFail::Stopped);
                }
                let ghost t = self.co.trace();
                match self.co.seal() {
                    Some(b) => {
                        proof {
                            lemma_co_push(self.co.g0(), t, CoFact::Seal(b));
                            lemma_pre_push(t, CoFact::Seal(b));
                            lemma_reqs_push(self.ck.trace(), t, CoFact::Seal(b));
                        }
                        self.kphase = KPhase::Sealed;
                        self.run_epoch = b;
                        KCmd::Sealed(b)
                    },
                    None => KCmd::Fail(self.runs, KFail::Protocol),
                }
            },
            KPhase::Sealed => {
                if self.failed {
                    self.kphase = KPhase::Idle;
                    KCmd::Fail(self.runs, KFail::Stopped)
                } else {
                    KCmd::Idle
                }
            },
            KPhase::Cut => {
                if self.failed {
                    self.kphase = KPhase::Idle;
                    return KCmd::Fail(self.runs, KFail::Stopped);
                }
                self.kphase = KPhase::Build;
                KCmd::Image(self.cut_gen, self.cut_epoch)
            },
            KPhase::Build => KCmd::Idle,
            KPhase::Io => KCmd::Idle,
        }
    }

    /// Take the checkpointer's command `c` (just returned by a
    /// checkpointer call).
    fn on_ck(&mut self, c: CCmd) -> (r: KCmd)
        requires
            old(self).core(),
            old(self).kphase is Build || old(self).kphase is Io,
            !old(self).failed ==> {
                let w = old(self).w;
                let co = old(self).co;
                &&& last_epoch(w.e0(), w.trace()) == co.e0() + nsent(co.trace())
                &&& cur_gen(w.g0(), w.trace()) == co_gen(co.g0(), co.trace())
            },
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).w.owed() == old(self).w.owed(),
            final(self).ck == old(self).ck,
            final(self).co == old(self).co,
            final(self).cut_gen == old(self).cut_gen,
            final(self).cut_epoch == old(self).cut_epoch,
            c is Io ==> r is Io && final(self).kphase is Io,
            r is Io ==> c is Io,
            r is Io ==> r->Io_0@ == c->Io_0@,
    {
        let ghost s0 = *self;
        let r = match c {
            CCmd::Io(io) => {
                self.kphase = KPhase::Io;
                KCmd::Io(io)
            },
            CCmd::Done(sb) => {
                self.kphase = KPhase::Idle;
                KCmd::Done(self.runs, sb)
            },
            CCmd::Fail(CFail::Io) => {
                self.kphase = KPhase::Idle;
                KCmd::Fail(self.runs, KFail::Io)
            },
            _ => {
                self.kphase = KPhase::Idle;
                KCmd::Fail(self.runs, KFail::Protocol)
            },
        };
        if !self.failed && !self.aligned_now() {
            self.w.poison();
            self.failed = true;
        }
        proof {
            lemma_pre_refl(s0.ck.trace());
            lemma_pre_refl(s0.co.trace());
            lemma_pre_refl(s0.w.trace());
        }
        r
    }

    /// The image for the `Image(g, b)` request is built (checkpoint `g`,
    /// epoch `b`).
    pub fn ck_image(&mut self, image: CkptImage) -> (c: KCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            c is Io ==> final(self).checkpointer().owed() == Some(c->Io_0@),
            final(self).writer().owed() == old(self).writer().owed(),
            c is Io ==> {
                &&& final(self).cut() is Some
                &&& last_req(final(self).checkpointer().trace()) == Some(
                    ReqV {
                        id: final(self).cut()->Some_0.0,
                        epoch: final(self).cut()->Some_0.1,
                        log_gen: final(self).cut()->Some_0.0,
                        image: image.bytes(),
                        blocks: image.blocks(),
                    },
                )
            },
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if !matches!(self.kphase, KPhase::Build) {
            return KCmd::Fail(self.runs, KFail::Protocol);
        }
        if self.failed {
            self.kphase = KPhase::Idle;
            return KCmd::Fail(self.runs, KFail::Stopped);
        }
        let c = self.ck.start(self.cut_gen, self.cut_epoch, self.cut_gen, image);
        let ghost s1 = *self;
        proof {
            lemma_pre_refl(s0.w.trace());
            lemma_pre_refl(s0.co.trace());
            let ct0 = s0.ck.trace();
            let ct = self.ck.trace();
            let t = self.co.trace();
            let k = lemma_last_rot(t);
            assert forall|i: int| 0 <= i < ct.len() && #[trigger] ct[i] is Request implies has_rot(
                t,
                ct[i]->Request_2,
                ct[i]->Request_1,
            ) by {
                if i < ct0.len() {
                    assert(ct0[i] == ct.subrange(0, ct0.len() as int)[i]);
                } else {
                    assert(t[k] == CoFact::Rotate(ct[i]->Request_2, ct[i]->Request_1));
                }
            }
        }
        let r = self.on_ck(c);
        proof {
            Self::lemma_ext_trans(s0, s1, *self);
        }
        r
    }

    /// Stream a checkpoint at the sealed cut. Seal hands off to ck_done.
    pub fn ck_stream(&mut self, event: ImageEvent) -> (c: KCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            c is Io ==> final(self).checkpointer().owed() == Some(c->Io_0@),
            final(self).writer().owed() == old(self).writer().owed(),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        let start = matches!(event, ImageEvent::Start);
        if (start && !matches!(self.kphase, KPhase::Build)) || (!start && !matches!(self.kphase, KPhase::Io)) {
            return KCmd::Fail(self.runs, KFail::Protocol);
        }
        if self.failed && start {
            self.kphase = KPhase::Idle;
            return KCmd::Fail(self.runs, KFail::Stopped);
        }
        let c = self.ck.stream(self.cut_gen, self.cut_epoch, self.cut_gen, event);
        let ghost s1 = *self;
        proof {
            lemma_pre_refl(s0.w.trace());
            lemma_pre_refl(s0.co.trace());
            let ct0 = s0.ck.trace();
            let ct = self.ck.trace();
            let t = self.co.trace();
            let k = lemma_last_rot(t);
            assert forall|i: int| 0 <= i < ct.len() && #[trigger] ct[i] is Request implies has_rot(
                t,
                ct[i]->Request_2,
                ct[i]->Request_1,
            ) by {
                if i < ct0.len() {
                    assert(ct0[i] == ct.subrange(0, ct0.len() as int)[i]);
                } else {
                    assert(t[k] == CoFact::Rotate(ct[i]->Request_2, ct[i]->Request_1));
                }
            }
        }
        let r = self.on_ck(c);
        proof {
            Self::lemma_ext_trans(s0, s1, *self);
        }
        r
    }

    /// The image for the `Image` request could not be built: the run ends.
    /// Returns its number.
    pub fn ck_fail(&mut self) -> (n: u64)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
    {
        if matches!(self.kphase, KPhase::Build) {
            self.kphase = KPhase::Idle;
        }
        proof {
            Self::lemma_ext_refl(*old(self));
        }
        self.runs
    }

    /// The checkpoint lane's IO command completed with `r`.
    pub fn ck_done(&mut self, r: Res) -> (c: KCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            c is Io ==> final(self).checkpointer().owed() == Some(c->Io_0@),
            final(self).writer().owed() == old(self).writer().owed(),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if !matches!(self.kphase, KPhase::Io) {
            return KCmd::Fail(self.runs, KFail::Protocol);
        }
        let c = self.ck.io_done(r);
        let ghost s1 = *self;
        proof {
            lemma_pre_refl(s0.w.trace());
            lemma_pre_refl(s0.co.trace());
            let ct0 = s0.ck.trace();
            let ct = self.ck.trace();
            let n = ct0.len() as int;
            self.ck.lemma_safe();
            assert(ct.take(n) =~= ct0);
            lemma_no_req(self.ck.sb0(), self.ck.d0(), ct, n);
            assert forall|i: int| 0 <= i < ct.len() && #[trigger] ct[i] is Request implies has_rot(
                self.co.trace(),
                ct[i]->Request_2,
                ct[i]->Request_1,
            ) by {
                assert(i < n);
                assert(ct0[i] == ct.take(n)[i]);
            }
        }
        let r = self.on_ck(c);
        proof {
            Self::lemma_ext_trans(s0, s1, *self);
        }
        r
    }

    /// A checkpoint run is in progress (sealed, or past the rotation).
    pub closed spec fn busy(&self) -> bool {
        !(self.kphase is Idle)
    }

    /// Bytes written to the log since the last rotation.
    pub closed spec fn bytes(&self) -> u64 {
        self.log_bytes
    }

    /// A checkpoint run is wanted and may start.
    pub closed spec fn wanted(&self) -> bool {
        self.want && self.kphase is Idle && !self.closed
    }

    /// Bytes written to the log since the last rotation.
    pub fn log_bytes(&self) -> (n: u64)
        ensures
            n == self.bytes(),
    {
        self.log_bytes
    }

    pub fn is_failed(&self) -> (b: bool)
        ensures
            b == self.has_failed(),
    {
        self.failed
    }

    /// A checkpoint run is wanted and may start (`ck_next` will start it).
    pub fn ck_wanted(&self) -> (b: bool)
        ensures
            b == self.wanted(),
    {
        self.want && matches!(self.kphase, KPhase::Idle) && !self.closed
    }

    /// A checkpoint run is in progress.
    pub fn ck_busy(&self) -> (b: bool)
        ensures
            b == self.busy(),
    {
        !matches!(self.kphase, KPhase::Idle)
    }

    /// The log lane has nothing left to do (after `log_next` returned
    /// `Idle`): the engine failed, or nothing is queued and no rotation is
    /// pending.
    pub fn log_idle(&self) -> (b: bool)
        requires
            self.inv(),
        ensures
            b ==> self.has_failed() || subs(self.committer().trace()).len() == nsent(
                self.committer().trace(),
            ),
    {
        self.failed || (matches!(self.lane, Lane::Ready) && self.co.queued() == 0 && !matches!(
            self.kphase,
            KPhase::Sealed,
        ))
    }
}

} // verus!
