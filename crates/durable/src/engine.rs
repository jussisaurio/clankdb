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
//! * the checkpoint lane runs `ck_next`/`ck_image`/`ck_done`: a run seals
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
//! checkpointer runs is `(id g, epoch b, log_gen g)` (`ck_image`).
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
// Used only by proofs, which rustc builds erase.
#[allow(unused_imports)]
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
    /// `g` (first), then call `ck_image` (or `ck_fail`).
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

/// The newest rotation of a committer trace is a correct cut.
pub proof fn lemma_cut(e0: u64, g0: u64, t: Seq<CoFact>)
    requires
        co_all(e0, g0, t),
        last_rot(t) is Some,
    ensures
        cut_ok(t, last_rot(t)->Some_0.0, last_rot(t)->Some_0.1),
{
    lemma_seals(e0, g0, t);
    let i = lemma_last_rot(t);
    let (g, b) = last_rot(t)->Some_0;
    assert forall|j: int| 0 <= j < t.len() && #[trigger] t[j] is Sent implies (t[j]->Sent_0 <= b <==> t[j]->Sent_1
        < g) by {
        assert(t[i] is Rotate);
        assert(j != i);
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
        if self.cut() is Some {
            lemma_cut(self.co.e0(), self.co.g0(), self.co.trace());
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

    /// Start on a fresh writer (nothing done yet) and a checkpointer.
    /// Checkpoint runs start after `ckpt_bytes` of log.
    pub fn new(w: LogWriter, ck: Checkpointer, ckpt_bytes: u64) -> (e: Self)
        requires
            w.inv(),
            w.trace() == Seq::<Fact>::empty(),
            ck.inv(),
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
        };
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
            }
            let c = self.w.commit(e, &p);
            let ghost s2 = *self;
            proof {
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

    /// The commit lane: the payload of epoch `e`, which must be the next
    /// one (`submitted() + 1`). False if the engine failed or `e` is not
    /// the next epoch (nothing changes).
    pub fn submit(&mut self, e: u64, payload: Vec<u8>) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).extends(*old(self)),
            final(self).writer().owed() == old(self).writer().owed(),
            final(self).checkpointer().owed() == old(self).checkpointer().owed(),
            ok ==> final(self).committer().trace() == old(self).committer().trace().push(
                CoFact::Submit(e, payload@),
            ),
    {
        let ghost s0 = *self;
        proof {
            Self::lemma_ext_refl(s0);
        }
        if self.failed {
            return false;
        }
        let ghost t = self.co.trace();
        let ok = self.co.submit(e, payload);
        proof {
            lemma_co_push(self.co.g0(), t, CoFact::Submit(e, payload@));
            lemma_pre_push(t, CoFact::Submit(e, payload@));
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

    /// The image for the `Image(g, b)` request is built: `blocks` blocks.
    pub fn ck_image(&mut self, image: Vec<u8>, blocks: u64) -> (c: KCmd)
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
                        image: image@,
                        blocks,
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
        let ghost img = image@;
        let c = self.ck.start(self.cut_gen, self.cut_epoch, self.cut_gen, image, blocks);
        let ghost s1 = *self;
        proof {
            lemma_pre_refl(s0.w.trace());
            lemma_pre_refl(s0.co.trace());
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
