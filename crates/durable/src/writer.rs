//! The log writer: group commit, rotation, publish/ack after durability,
//! fail-stop.
//!
//! Events: `commit` (a committed epoch's payload), `flush` (the queue ran
//! dry), `rotate`, `poison` (the database failed elsewhere), `io_done` (the
//! result of the last IO command) and `next` (a non-IO command was carried
//! out). Each returns the next command. One IO command is outstanding at a
//! time. A batch is one `WriteAt` of every frame since the last batch,
//! then one `Sync`, then `Publish(e)` and `Ack(e)` for the newest epoch `e`.
//! A batch starts early when the buffer reaches `MAX_WRITE` bytes.
//!
//! Rotation to generation `g + 1` (only when nothing is buffered):
//! `Create(log g+1)`, `Sync(log g+1)` (so an earlier file of that name
//! cannot survive a crash), `SyncDir`, then `Rotated(g + 1)`.
//!
//! After the first failed IO, external poison or protocol misuse, the
//! machine only answers `Fail`. It still records the completion of a
//! command issued before the failure, which the driver ran.
use crate::model::*;
use clank_wal::*;
use vstd::prelude::*;

verus! {

broadcast use clank_wal::codec::le::group_le;

/// A batch starts as soon as this many bytes are buffered.
pub const MAX_WRITE: usize = 32 << 20;

/// Block numbers stay below this, so byte offsets fit in `u64`.
pub const MAX_BLOCKS: u64 = 0x0000_1000_0000_0000;

pub enum WFail {
    /// An IO command failed.
    Io,
    /// The writer failed earlier, or was poisoned.
    Poisoned,
    /// An event out of protocol (a driver bug).
    Protocol,
}

pub enum WCmd {
    /// Nothing to do until the next event.
    Idle,
    Io(Io),
    /// Every epoch up to this one is durable: publish its state.
    Publish(u64),
    /// Acknowledge every commit up to this epoch.
    Ack(u64),
    /// The log continues in this generation.
    Rotated(u64),
    Fail(WFail),
}

pub enum WPhase {
    Idle,
    Write,
    Sync,
    Ack,
    RotCreate,
    RotSync,
    RotSyncDir,
}

// ------------------------------------------------------------- trace folds

/// The payloads framed into generation `g` so far.
pub open spec fn pays(t: Seq<Fact>, g: u64) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        let p = pays(t.drop_last(), g);
        match t.last() {
            Fact::Framed(_, g2, _, _, pl) => if g2 == g {
                p.push(pl)
            } else {
                p
            },
            _ => p,
        }
    }
}

/// The marks of the payloads framed into generation `g` so far.
pub open spec fn marks(t: Seq<Fact>, g: u64) -> Seq<u64>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        let m = marks(t.drop_last(), g);
        match t.last() {
            Fact::Framed(_, g2, _, mk, _) => if g2 == g {
                m.push(mk)
            } else {
                m
            },
            _ => m,
        }
    }
}

/// The epoch, generation and payload of each frame, in order.
pub open spec fn frs(t: Seq<Fact>) -> Seq<(u64, u64, Seq<u8>)>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        let s = frs(t.drop_last());
        match t.last() {
            Fact::Framed(e, g, _, _, pl) => s.push((e, g, pl)),
            _ => s,
        }
    }
}

/// The payloads of the frames in `s` that belong to generation `g`.
pub open spec fn gen_pays(s: Seq<(u64, u64, Seq<u8>)>, g: u64) -> Seq<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let p = gen_pays(s.drop_last(), g);
        if s.last().1 == g {
            p.push(s.last().2)
        } else {
            p
        }
    }
}

/// The newest epoch framed (`e0` if none).
pub open spec fn last_epoch(e0: u64, t: Seq<Fact>) -> u64
    decreases t.len(),
{
    if t.len() == 0 {
        e0
    } else {
        match t.last() {
            Fact::Framed(e, _, _, _, _) => e,
            _ => last_epoch(e0, t.drop_last()),
        }
    }
}

/// The generation being written (`g0` until the first rotation).
pub open spec fn cur_gen(g0: u64, t: Seq<Fact>) -> u64
    decreases t.len(),
{
    if t.len() == 0 {
        g0
    } else {
        match t.last() {
            Fact::Rotated(g) => g,
            _ => cur_gen(g0, t.drop_last()),
        }
    }
}

/// Log generation `h` survives a crash with exactly the frames of every
/// payload given for it: the file and its directory entry are durable and
/// the file's durable contents are those frames.
pub open spec fn log_durable(d: DiskM, t: Seq<Fact>, h: u64) -> bool {
    &&& d.files.contains_key(FileId::Log(h))
    &&& d.dnames.contains(FileId::Log(h))
    &&& d.files[FileId::Log(h)].durable == flatten(pl_blocks(h, pays(t, h), marks(t, h)))
}

/// What the writer needs at the start: its first generation exists, is
/// empty (also durably), and its directory entry is durable.
pub open spec fn writer_start(d: DiskM, g: u64) -> bool {
    &&& d.files.contains_key(FileId::Log(g))
    &&& d.dnames.contains(FileId::Log(g))
    &&& d.files[FileId::Log(g)].data == Seq::<u8>::empty()
    &&& d.files[FileId::Log(g)].durable == Seq::<u8>::empty()
    &&& d.files[FileId::Log(g)].pending.len() == 0
}

/// The log writer's IO commands while it writes generation `g`: a write
/// to `g`, a sync of `g` or of the next generation, the creation of the
/// next generation, a directory sync.
pub open spec fn w_io(g: u64, io: IoV) -> bool {
    match io {
        IoV::WriteAt(f, _, _) => f == FileId::Log(g),
        IoV::Sync(f) => f == FileId::Log(g) || (g < u64::MAX && f == FileId::Log((g + 1) as u64)),
        IoV::Create(f) => g < u64::MAX && f == FileId::Log((g + 1) as u64),
        IoV::SyncDir => true,
        _ => false,
    }
}

/// A write to generation `g` on disk `d`, with payloads `p` framed with
/// marks `ms`: it starts at the end of the file's contents, which are the
/// frames of a prefix of `p`, and extends them to exactly the frames of `p`.
pub open spec fn w_write(d: DiskM, g: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, io: IoV) -> bool {
    match io {
        IoV::WriteAt(f, off, b) => {
            &&& f == FileId::Log(g)
            &&& d.files.contains_key(f)
            &&& exists|k: int|
                #![trigger p.take(k)]
                0 <= k <= p.len() && d.files[f].data == flatten(pl_blocks(g, p.take(k), ms)) && off
                    == BLOCK_SIZE * pl_blocks(g, p.take(k), ms).len()
            &&& d.files[f].data + b == flatten(pl_blocks(g, p, ms))
        },
        _ => true,
    }
}

/// THE LOG WRITER'S SAFETY PROPERTIES. Fact `x` may follow trace `t`, for
/// a writer that started on disk `d0` with generation `g0` after epoch `e0`.
///
/// P1 (ack/publish => durable): `Publish(e)`/`Ack(e)` names the newest
///   framed epoch, and every generation from `g0` to the current one is
///   durable with exactly the frames of all its payloads (`log_durable`).
/// P2 (append-only, contiguous): `Framed` numbers blocks contiguously from
///   0 per generation (as `pl_blocks`, i.e. as `frame_record` with
///   consecutive first blocks) and epochs contiguously from `e0 + 1`, and
///   its mark is at most the blocks of the generation that are durable. A
///   `WriteAt` goes only to the current generation, starts at the end of
///   the file's current contents, which is a whole-payload prefix of the
///   framed log, and extends it to exactly the framed log. Only generation
///   `g0` or one created and directory-synced by the writer is written.
///   Only the next generation is created; nothing is removed, read or
///   listed. `Rotated(g)` only when `g` is the next generation, created,
///   directory-synced and durably empty, and the current one is durable
///   with exactly the frames of all its payloads. A completion is of a command of
///   that shape for the current generation (`w_io`).
/// P3 (fail-stop): no IO is issued, nothing framed, published, acked or
///   rotated after a failure (`failed`).
pub open spec fn writer_ok(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact) -> bool {
    let d = disk_of(d0, t);
    let g = cur_gen(g0, t);
    let p = pays(t, g);
    let ms = marks(t, g);
    match x {
        Fact::Issue(io) => !failed(t) && match io {
            IoV::WriteAt(f, _, _) => {
                &&& g0 <= g
                &&& (g != g0 ==> created_synced(t, f))
                &&& w_write(d, g, p, ms, io)
            },
            IoV::Sync(f) => f == FileId::Log(g) || (g < u64::MAX && f == FileId::Log((g + 1) as u64)),
            IoV::Create(f) => g < u64::MAX && f == FileId::Log((g + 1) as u64),
            IoV::SyncDir => true,
            _ => false,
        },
        Fact::Framed(e, g2, b, mk, pl) => {
            &&& !failed(t)
            &&& g2 == g
            &&& b == pl_blocks(g, p, ms).len()
            &&& mk as int * BLOCK_SIZE as int <= d.files[FileId::Log(g)].durable.len()
            &&& pl_blocks(g, p.push(pl), ms.push(mk)).len() <= u64::MAX
            &&& e == last_epoch(e0, t) + 1
        },
        Fact::Publish(e) => {
            &&& !failed(t)
            &&& e == last_epoch(e0, t)
            &&& forall|h: u64| g0 <= h <= g ==> #[trigger] log_durable(d, t, h)
        },
        Fact::Ack(e) => {
            &&& !failed(t)
            &&& e == last_epoch(e0, t)
            &&& forall|h: u64| g0 <= h <= g ==> #[trigger] log_durable(d, t, h)
        },
        Fact::Rotated(g2) => {
            &&& !failed(t)
            &&& g < u64::MAX
            &&& g2 == g + 1
            &&& created_synced(t, FileId::Log(g2))
            &&& log_durable(d, t, g)
            &&& log_durable(d, t, g2)
            &&& d.files[FileId::Log(g2)].data == Seq::<u8>::empty()
            &&& d.files[FileId::Log(g2)].pending.len() == 0
        },
        Fact::Done(io, _) => w_io(g, io) && w_write(d, g, p, ms, io),
        Fact::Poisoned => true,
        Fact::Fail => true,
        _ => false,
    }
}

pub open spec fn wq(d0: DiskM, g0: u64, e0: u64) -> spec_fn(Seq<Fact>, Fact) -> bool {
    |t: Seq<Fact>, x: Fact| writer_ok(d0, g0, e0, t, x)
}

/// The returned command is the newest fact of the trace.
pub open spec fn w_cmd_ok(t: Seq<Fact>, c: WCmd) -> bool {
    match c {
        WCmd::Idle => true,
        WCmd::Io(io) => t.len() > 0 && t.last() == Fact::Issue(io@),
        WCmd::Publish(e) => t.len() > 0 && t.last() == Fact::Publish(e),
        WCmd::Ack(e) => t.len() > 0 && t.last() == Fact::Ack(e),
        WCmd::Rotated(g) => t.len() > 0 && t.last() == Fact::Rotated(g),
        WCmd::Fail(_) => failed(t),
    }
}

proof fn lemma_push(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    ensures
        disk_of(d0, t.push(x)) == (match x {
            Fact::Done(io, r) => io_effect(disk_of(d0, t), io, r),
            _ => disk_of(d0, t),
        }),
        cur_gen(g0, t.push(x)) == (match x {
            Fact::Rotated(g) => g,
            _ => cur_gen(g0, t),
        }),
        last_epoch(e0, t.push(x)) == (match x {
            Fact::Framed(e, _, _, _, _) => e,
            _ => last_epoch(e0, t),
        }),
        forall|h: u64|
            #[trigger] pays(t.push(x), h) == (match x {
                Fact::Framed(_, g2, _, _, pl) => if g2 == h {
                    pays(t, h).push(pl)
                } else {
                    pays(t, h)
                },
                _ => pays(t, h),
            }),
        forall|h: u64|
            #[trigger] marks(t.push(x), h) == (match x {
                Fact::Framed(_, g2, _, mk, _) => if g2 == h {
                    marks(t, h).push(mk)
                } else {
                    marks(t, h)
                },
                _ => marks(t, h),
            }),
        failed(t.push(x)) == (failed(t) || is_failure(x)),
        frs(t.push(x)) == (match x {
            Fact::Framed(e, g, _, _, pl) => frs(t).push((e, g, pl)),
            _ => frs(t),
        }),
{
    assert(t.push(x).drop_last() =~= t);
    lemma_disk_push(d0, t, x);
    lemma_failed_push(t, x);
    assert forall|h: u64|
        #[trigger] pays(t.push(x), h) == (match x {
            Fact::Framed(_, g2, _, _, pl) => if g2 == h {
                pays(t, h).push(pl)
            } else {
                pays(t, h)
            },
            _ => pays(t, h),
        }) by {
        assert(t.push(x).drop_last() =~= t);
    }
    assert forall|h: u64|
        #[trigger] marks(t.push(x), h) == (match x {
            Fact::Framed(_, g2, _, mk, _) => if g2 == h {
                marks(t, h).push(mk)
            } else {
                marks(t, h)
            },
            _ => marks(t, h),
        }) by {
        assert(t.push(x).drop_last() =~= t);
    }
}

/// Each payload has a mark.
pub proof fn lemma_marks_len(t: Seq<Fact>, g: u64)
    ensures
        marks(t, g).len() == pays(t, g).len(),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_marks_len(t.drop_last(), g);
    }
}

/// Each frame's epoch is one past the previous one's, so the newest is
/// `e0` plus the number of frames.
pub proof fn lemma_frs_len(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>)
    requires
        every(t, wq(d0, g0, e0)),
    ensures
        last_epoch(e0, t) == e0 + frs(t).len(),
    decreases t.len(),
{
    if t.len() > 0 {
        let t0 = t.drop_last();
        assert(t0.push(t.last()) =~= t);
        crate::compose::lemma_every_pop(t0, t.last(), wq(d0, g0, e0));
        lemma_frs_len(d0, g0, e0, t0);
        lemma_push(d0, g0, e0, t0, t.last());
    }
}

/// The payloads framed into generation `g` are those of its frames.
pub proof fn lemma_pays_frs(t: Seq<Fact>, g: u64)
    ensures
        pays(t, g) == gen_pays(frs(t), g),
    decreases t.len(),
{
    if t.len() > 0 {
        let t0 = t.drop_last();
        lemma_pays_frs(t0, g);
        match t.last() {
            Fact::Framed(e, g2, _, _, pl) => {
                assert(frs(t).drop_last() =~= frs(t0));
            },
            _ => {},
        }
    }
}

/// The number of frames of `s` in generations below `x`.
pub open spec fn below(s: Seq<(u64, u64, Seq<u8>)>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        below(s.drop_last(), x) + if s.last().1 < x {
            1nat
        } else {
            0nat
        }
    }
}

/// The frames of `s` are in generation order.
pub open spec fn sorted_g(s: Seq<(u64, u64, Seq<u8>)>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> #[trigger] s[a].1 <= #[trigger] s[b].1
}

proof fn lemma_sorted_pop(s: Seq<(u64, u64, Seq<u8>)>)
    requires
        sorted_g(s),
        s.len() > 0,
    ensures
        sorted_g(s.drop_last()),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k].1 <= s.last().1,
{
    let s0 = s.drop_last();
    assert forall|a: int, b: int| 0 <= a <= b < s0.len() implies #[trigger] s0[a].1 <= #[trigger] s0[b].1 by {
        assert(s[a].1 <= s[b].1);
    }
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k].1 <= s.last().1 by {
        assert(s[k].1 <= s[s.len() - 1].1);
    }
}

/// In generation order, the frames below `x` are the first `below(s, x)`.
pub proof fn lemma_below(s: Seq<(u64, u64, Seq<u8>)>, x: int)
    requires
        sorted_g(s),
    ensures
        below(s, x) <= s.len(),
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k].1 < x <==> k < below(s, x)),
    decreases s.len(),
{
    if s.len() > 0 {
        let s0 = s.drop_last();
        let n = s0.len() as int;
        lemma_sorted_pop(s);
        lemma_below(s0, x);
        if s.last().1 < x && n > 0 {
            assert(s0[n - 1].1 <= s.last().1);
            assert(n - 1 < below(s0, x));
        }
        assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k].1 < x <==> k < below(s, x)) by {
            if k < n {
                assert(s[k] == s0[k]);
            }
        }
    }
}

/// `below` of frames in generation order that are below `x` exactly when
/// they are before `b`.
pub proof fn lemma_below_eq(s: Seq<(u64, u64, Seq<u8>)>, x: int, b: int)
    requires
        sorted_g(s),
        b >= 0,
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k].1 < x <==> k < b),
    ensures
        below(s, x) == if b < s.len() {
            b
        } else {
            s.len() as int
        },
{
    lemma_below(s, x);
    let a = below(s, x) as int;
    if a < s.len() {
        assert(s[a].1 < x <==> a < b);
        if b < a {
            assert(s[b].1 < x <==> b < b);
        }
    } else if b < s.len() {
        assert(s[b].1 < x <==> b < b);
    }
}

/// In generation order, the payloads of generation `h` are those of the
/// frames from `below(s, h)` to `below(s, h + 1)`.
pub proof fn lemma_gen_pays(s: Seq<(u64, u64, Seq<u8>)>, h: u64)
    requires
        sorted_g(s),
    ensures
        below(s, h as int) <= below(s, h + 1) <= s.len(),
        gen_pays(s, h).len() == below(s, h + 1) - below(s, h as int),
        forall|i: int|
            0 <= i < gen_pays(s, h).len() ==> #[trigger] gen_pays(s, h)[i] == s[below(s, h as int) + i].2,
    decreases s.len(),
{
    if s.len() > 0 {
        let s0 = s.drop_last();
        let n = s0.len() as int;
        lemma_sorted_pop(s);
        lemma_gen_pays(s0, h);
        lemma_below(s0, h as int);
        lemma_below(s0, h + 1);
        let l = s.last();
        if l.1 <= h && n > 0 {
            assert(s0[n - 1].1 <= l.1);
            assert(n - 1 < below(s0, h + 1));
            if l.1 < h {
                assert(n - 1 < below(s0, h as int));
            }
        }
        assert forall|i: int| 0 <= i < gen_pays(s, h).len() implies #[trigger] gen_pays(s, h)[i] == s[below(
            s,
            h as int,
        ) + i].2 by {
            if i < gen_pays(s0, h).len() {
                assert(s0[below(s0, h as int) + i] == s[below(s, h as int) + i]);
            }
        }
    }
}

/// The number of frames when the newest `Publish` or `Ack` was produced
/// (0 if none).
pub open spec fn nack(t: Seq<Fact>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        match t.last() {
            Fact::Publish(_) => frs(t.drop_last()).len(),
            Fact::Ack(_) => frs(t.drop_last()).len(),
            _ => nack(t.drop_last()),
        }
    }
}

/// `x` publishes or acknowledges no epoch past `e`.
pub open spec fn ack_le(x: Fact, e: int) -> bool {
    match x {
        Fact::Publish(a) => a <= e,
        Fact::Ack(a) => a <= e,
        _ => true,
    }
}

/// A writer trace from generation `g0` after epoch `e0`: the frames are in
/// generation order, from `g0` to the current one; each generation's
/// frames fit wal's block numbers; every epoch published or acknowledged is
/// at most `e0` plus the frames when the newest one was (`nack`), and those
/// of them in the current generation are acknowledged there.
pub open spec fn w_trace(g0: u64, e0: u64, t: Seq<Fact>) -> bool {
    let f = frs(t);
    let g = cur_gen(g0, t);
    &&& g0 <= g
    &&& sorted_g(f)
    &&& forall|k: int| 0 <= k < f.len() ==> g0 <= #[trigger] f[k].1 <= g
    &&& forall|h: u64| #[trigger] pl_blocks(h, pays(t, h), marks(t, h)).len() <= u64::MAX
    &&& nack(t) <= f.len()
    &&& nack(t) <= below(f, g as int) + acked_n(t, g)
    &&& forall|k: int| 0 <= k < t.len() ==> ack_le(#[trigger] t[k], e0 + nack(t))
}

/// Every trace of the writer is a `w_trace`.
pub proof fn lemma_w_trace(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>)
    requires
        every(t, wq(d0, g0, e0)),
    ensures
        w_trace(g0, e0, t),
    decreases t.len(),
{
    if t.len() > 0 {
        let t0 = t.drop_last();
        let x = t.last();
        assert(t0.push(x) =~= t);
        crate::compose::lemma_every_pop(t0, x, wq(d0, g0, e0));
        lemma_w_trace(d0, g0, e0, t0);
        lemma_push(d0, g0, e0, t0, x);
        lemma_acked_push(t0, x);
        lemma_frs_len(d0, g0, e0, t0);
        let f0 = frs(t0);
        let f = frs(t);
        let g = cur_gen(g0, t0);
        lemma_below(f0, g as int);
        lemma_below(f0, g + 1);
        if f0.len() > 0 {
            assert(f0[f0.len() - 1].1 <= g);
        }
        assert forall|k: int| 0 <= k < t.len() implies ack_le(#[trigger] t[k], e0 + nack(t)) by {
            if k < t0.len() {
                assert(t[k] == t0[k]);
                assert(ack_le(t0[k], e0 + nack(t0)));
            }
        }
        match x {
            Fact::Framed(e, g2, b, mk, pl) => {
                assert(f == f0.push((e, g2, pl)));
                assert(f.drop_last() =~= f0);
                assert forall|a: int, c: int| 0 <= a <= c < f.len() implies #[trigger] f[a].1 <= #[trigger] f[c].1 by {
                    if c < f0.len() {
                        assert(f0[a].1 <= f0[c].1);
                    } else if a < f0.len() {
                        assert(g0 <= f0[a].1 <= g);
                    }
                }
                assert forall|k: int| 0 <= k < f.len() implies g0 <= #[trigger] f[k].1 <= cur_gen(g0, t) by {
                    if k < f0.len() {
                        assert(f[k] == f0[k]);
                    }
                }
                assert forall|h: u64| #[trigger] pl_blocks(h, pays(t, h), marks(t, h)).len() <= u64::MAX by {
                    assert(pl_blocks(h, pays(t0, h), marks(t0, h)).len() <= u64::MAX);
                }
                assert(below(f, g as int) == below(f0, g as int));
            },
            Fact::Publish(_) | Fact::Ack(_) => {
                lemma_pays_frs(t0, g);
                lemma_gen_pays(f0, g);
                assert(below(f0, g + 1) == f0.len());
                assert forall|h: u64| #[trigger] pl_blocks(h, pays(t, h), marks(t, h)).len() <= u64::MAX by {
                    assert(pl_blocks(h, pays(t0, h), marks(t0, h)).len() <= u64::MAX);
                }
            },
            Fact::Rotated(g2) => {
                assert(below(f0, g + 1) == f0.len());
                assert forall|h: u64| #[trigger] pl_blocks(h, pays(t, h), marks(t, h)).len() <= u64::MAX by {
                    assert(pl_blocks(h, pays(t0, h), marks(t0, h)).len() <= u64::MAX);
                }
            },
            _ => {
                assert forall|h: u64| #[trigger] pl_blocks(h, pays(t, h), marks(t, h)).len() <= u64::MAX by {
                    assert(pl_blocks(h, pays(t0, h), marks(t0, h)).len() <= u64::MAX);
                }
            },
        }
    }
}

/// The writer leaves each generation below its first alone.
pub proof fn lemma_w_below(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, h: u64)
    requires
        every(t, wq(d0, g0, e0)),
        h < g0,
        d0.files.contains_key(FileId::Log(h)),
        d0.dnames.contains(FileId::Log(h)),
    ensures
        disk_of(d0, t).files.contains_key(FileId::Log(h)),
        disk_of(d0, t).files[FileId::Log(h)] == d0.files[FileId::Log(h)],
        disk_of(d0, t).dnames.contains(FileId::Log(h)),
    decreases t.len(),
{
    if t.len() > 0 {
        let t0 = t.drop_last();
        let x = t.last();
        assert(t0.push(x) =~= t);
        crate::compose::lemma_every_pop(t0, x, wq(d0, g0, e0));
        lemma_w_below(d0, g0, e0, t0, h);
        lemma_w_trace(d0, g0, e0, t0);
        lemma_push(d0, g0, e0, t0, x);
        if let Fact::Done(io, r) = x {
            assert(w_io(cur_gen(g0, t0), io));
            lemma_keep(disk_of(d0, t0), io, r, FileId::Log(h));
        }
    }
}

/// The log writer: group commit, rotation, publish/ack after durability.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct LogWriter {
    gen: u64,
    /// Blocks framed in `gen`.
    next_block: u64,
    /// Blocks written to `gen`.
    flushed: u64,
    /// Newest epoch framed.
    epoch: u64,
    /// Frames not yet written.
    buf: Vec<u8>,
    dirty: bool,
    failed: bool,
    phase: WPhase,
    target: u64,
    trace: Ghost<Seq<Fact>>,
    d0: Ghost<DiskM>,
    g0: Ghost<u64>,
    e0: Ghost<u64>,
    /// The outstanding IO command.
    io: Ghost<IoV>,
    /// Payloads of `gen` written / synced.
    nw: Ghost<nat>,
    ns: Ghost<nat>,
    /// Where the rotation target's creation completed.
    cidx: Ghost<int>,
}

impl LogWriter {
    pub closed spec fn trace(&self) -> Seq<Fact> {
        self.trace@
    }

    pub closed spec fn d0(&self) -> DiskM {
        self.d0@
    }

    pub closed spec fn g0(&self) -> u64 {
        self.g0@
    }

    pub closed spec fn e0(&self) -> u64 {
        self.e0@
    }

    closed spec fn base_inv(&self) -> bool {
        let t = self.trace@;
        &&& every(t, wq(self.d0@, self.g0@, self.e0@))
        &&& self.gen == cur_gen(self.g0@, t)
        &&& self.epoch == last_epoch(self.e0@, t)
        &&& self.failed == failed(t)
        &&& self.g0@ <= self.gen
        &&& forall|h: u64| h > self.gen ==> #[trigger] pays(t, h) == Seq::<Seq<u8>>::empty()
        &&& (self.outstanding() ==> w_io(self.gen, self.io@))
        &&& writer_start(self.d0@, self.g0@)
    }

    /// The outstanding write still fits the disk and the payloads (also
    /// after a failure, until it completes).
    closed spec fn wr_inv(&self) -> bool {
        let t = self.trace@;
        self.outstanding() ==> w_write(
            disk_of(self.d0@, t),
            self.gen,
            pays(t, self.gen),
            marks(t, self.gen),
            self.io@,
        )
    }

    /// An IO command is outstanding.
    closed spec fn outstanding(&self) -> bool {
        !(self.phase is Idle) && !(self.phase is Ack)
    }

    /// The outstanding IO command, if any: issued, its completion not yet
    /// recorded.
    pub closed spec fn owed(&self) -> Option<IoV> {
        if self.outstanding() {
            Some(self.io@)
        } else {
            None
        }
    }

    closed spec fn live_inv(&self) -> bool {
        let t = self.trace@;
        let d = disk_of(self.d0@, t);
        let g = self.gen;
        let p = pays(t, g);
        let ms = marks(t, g);
        let f = FileId::Log(g);
        &&& self.next_block == pl_blocks(g, p, ms).len()
        &&& self.next_block <= MAX_BLOCKS
        &&& self.nw@ <= p.len()
        &&& self.ns@ <= self.nw@
        &&& d.files.contains_key(f)
        &&& d.dnames.contains(f)
        &&& d.files[f].data == flatten(pl_blocks(g, p.take(self.nw@ as int), ms))
        &&& d.files[f].durable == flatten(pl_blocks(g, p.take(self.ns@ as int), ms))
        &&& self.flushed == pl_blocks(g, p.take(self.nw@ as int), ms).len()
        &&& self.dirty == (self.nw@ < p.len())
        &&& forall|h: u64| self.g0@ <= h < g ==> #[trigger] log_durable(d, t, h)
        &&& (g != self.g0@ ==> created_synced(t, f))
        &&& self.phase_inv()
    }

    closed spec fn phase_inv(&self) -> bool {
        let t = self.trace@;
        let d = disk_of(self.d0@, t);
        let g = self.gen;
        let p = pays(t, g);
        let ms = marks(t, g);
        let f = FileId::Log(g);
        let tf = FileId::Log(self.target);
        match self.phase {
            WPhase::Idle => self.ns@ == self.nw@ && d.files[f].data + self.buf@ == flatten(pl_blocks(g, p, ms)),
            WPhase::Write => {
                &&& self.ns@ == self.nw@
                &&& self.nw@ < p.len()
                &&& self.buf@.len() == 0
                &&& t.len() > 0
                &&& t.last() == Fact::Issue(self.io@)
                &&& self.io@ matches IoV::WriteAt(wf, off, b) && wf == f && off == BLOCK_SIZE * self.flushed
                    && d.files[f].data + b == flatten(pl_blocks(g, p, ms))
            },
            WPhase::Sync => {
                &&& self.nw@ == p.len()
                &&& self.buf@.len() == 0
                &&& t.len() > 0
                &&& t.last() == Fact::Issue(self.io@)
                &&& self.io@ == IoV::Sync(f)
            },
            WPhase::Ack => self.ns@ == self.nw@ && self.nw@ == p.len() && self.buf@.len() == 0,
            WPhase::RotCreate => {
                &&& self.ns@ == self.nw@
                &&& self.nw@ == p.len()
                &&& self.buf@.len() == 0
                &&& g < u64::MAX
                &&& self.target == g + 1
                &&& t.len() > 0
                &&& t.last() == Fact::Issue(self.io@)
                &&& self.io@ == IoV::Create(tf)
            },
            WPhase::RotSync => {
                &&& self.ns@ == self.nw@
                &&& self.nw@ == p.len()
                &&& self.buf@.len() == 0
                &&& g < u64::MAX
                &&& self.target == g + 1
                &&& t.len() > 0
                &&& t.last() == Fact::Issue(self.io@)
                &&& self.io@ == IoV::Sync(tf)
                &&& 0 <= self.cidx@ < t.len()
                &&& t[self.cidx@] == Fact::Done(IoV::Create(tf), ResV::Ok)
                &&& d.files.contains_key(tf)
                &&& d.files[tf].data == Seq::<u8>::empty()
            },
            WPhase::RotSyncDir => {
                &&& self.ns@ == self.nw@
                &&& self.nw@ == p.len()
                &&& self.buf@.len() == 0
                &&& g < u64::MAX
                &&& self.target == g + 1
                &&& t.len() > 0
                &&& t.last() == Fact::Issue(self.io@)
                &&& self.io@ == IoV::SyncDir
                &&& 0 <= self.cidx@ < t.len()
                &&& t[self.cidx@] == Fact::Done(IoV::Create(tf), ResV::Ok)
                &&& d.files.contains_key(tf)
                &&& d.files[tf].data == Seq::<u8>::empty()
                &&& d.files[tf].durable == Seq::<u8>::empty()
                &&& d.files[tf].pending.len() == 0
            },
        }
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.base_inv()
        &&& self.wr_inv()
        &&& !self.failed ==> self.live_inv()
    }

    /// The writer's safety properties hold for everything it has done.
    pub proof fn lemma_safe(&self)
        requires
            self.inv(),
        ensures
            every(self.trace(), wq(self.d0(), self.g0(), self.e0())),
            writer_start(self.d0(), self.g0()),
    {
    }

    /// They also hold once the outstanding command completes, with any
    /// result.
    pub proof fn lemma_owed(&self, r: ResV)
        requires
            self.inv(),
            self.owed() is Some,
        ensures
            every(self.trace().push(Fact::Done(self.owed()->Some_0, r)), wq(self.d0(), self.g0(), self.e0())),
    {
        let x = Fact::Done(self.io@, r);
        assert(writer_ok(self.d0@, self.g0@, self.e0@, self.trace@, x));
        lemma_every_push(self.trace@, x, wq(self.d0@, self.g0@, self.e0@));
    }

    /// Start writing generation `gen` (created, empty and directory-synced)
    /// after epoch `epoch`.
    pub fn new(gen: u64, epoch: u64, d0: Ghost<DiskM>) -> (w: Self)
        requires
            writer_start(d0@, gen),
        ensures
            w.inv(),
            w.trace() == Seq::<Fact>::empty(),
            w.d0() == d0@,
            w.g0() == gen,
            w.e0() == epoch,
    {
        let w = LogWriter {
            gen,
            next_block: 0,
            flushed: 0,
            epoch,
            buf: Vec::new(),
            dirty: false,
            failed: false,
            phase: WPhase::Idle,
            target: 0,
            trace: Ghost(Seq::empty()),
            d0,
            g0: Ghost(gen),
            e0: Ghost(epoch),
            io: Ghost(IoV::SyncDir),
            nw: Ghost(0),
            ns: Ghost(0),
            cidx: Ghost(0),
        };
        proof {
            let t = Seq::<Fact>::empty();
            assert(Seq::<Seq<u8>>::empty().take(0) =~= Seq::<Seq<u8>>::empty());
            assert(flatten(Seq::<Seq<u8>>::empty()) + w.buf@ =~= Seq::<u8>::empty());
        }
        w
    }

    /// The generation being written.
    pub fn gen(&self) -> (g: u64)
        ensures
            self.inv() ==> g == cur_gen(self.g0(), self.trace()),
    {
        self.gen
    }

    /// Newest epoch framed.
    pub fn epoch(&self) -> (e: u64)
        ensures
            self.inv() ==> e == last_epoch(self.e0(), self.trace()),
    {
        self.epoch
    }

    /// The writer has stopped (fail-stop).
    pub fn is_failed(&self) -> (b: bool)
        ensures
            self.inv() ==> b == failed(self.trace()),
    {
        self.failed
    }

    /// Return the buffer of a completed write for reuse.
    pub fn recycle(&mut self, v: Vec<u8>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).trace() == old(self).trace(),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            final(self).owed() == old(self).owed(),
    {
        if self.buf.is_empty() {
            let mut v = v;
            v.clear();
            self.buf = v;
            proof {
                if !self.failed {
                    match self.phase {
                        WPhase::Idle => {
                            let t = self.trace@;
                            let d = disk_of(self.d0@, t);
                            assert(d.files[FileId::Log(self.gen)].data + self.buf@ =~= d.files[FileId::Log(
                                self.gen,
                            )].data);
                        },
                        _ => {},
                    }
                }
            }
        }
    }

    proof fn lemma_take_all(p: Seq<Seq<u8>>)
        ensures
            p.take(p.len() as int) == p,
    {
        assert(p.take(p.len() as int) =~= p);
    }

    /// Append `x` to the trace (it must satisfy the safety properties).
    fn push(&mut self, Ghost(x): Ghost<Fact>, fail: bool)
        requires
            old(self).base_inv(),
            writer_ok(old(self).d0@, old(self).g0@, old(self).e0@, old(self).trace@, x),
            !(x is Rotated),
            !(x is Framed),
            fail == is_failure(x),
        ensures
            final(self).trace@ == old(self).trace@.push(x),
            final(self).failed == (old(self).failed || is_failure(x)),
            final(self).gen == old(self).gen,
            final(self).epoch == old(self).epoch,
            final(self).next_block == old(self).next_block,
            final(self).flushed == old(self).flushed,
            final(self).buf == old(self).buf,
            final(self).dirty == old(self).dirty,
            final(self).phase == old(self).phase,
            final(self).target == old(self).target,
            final(self).d0 == old(self).d0,
            final(self).g0 == old(self).g0,
            final(self).e0 == old(self).e0,
            final(self).io == old(self).io,
            final(self).nw == old(self).nw,
            final(self).ns == old(self).ns,
            final(self).cidx == old(self).cidx,
            final(self).base_inv(),
            disk_of(final(self).d0@, final(self).trace@) == (match x {
                Fact::Done(io, r) => io_effect(disk_of(old(self).d0@, old(self).trace@), io, r),
                _ => disk_of(old(self).d0@, old(self).trace@),
            }),
            forall|h: u64| #[trigger] pays(final(self).trace@, h) == pays(old(self).trace@, h),
            forall|h: u64| #[trigger] marks(final(self).trace@, h) == marks(old(self).trace@, h),
            frs(final(self).trace@) == frs(old(self).trace@),
    {
        proof {
            lemma_push(self.d0@, self.g0@, self.e0@, self.trace@, x);
            lemma_every_push(self.trace@, x, wq(self.d0@, self.g0@, self.e0@));
        }
        self.trace = Ghost(self.trace@.push(x));
        if fail {
            self.failed = true;
        }
    }

    /// Fail on a protocol violation.
    fn fail_protocol(&mut self) -> (c: WCmd)
        requires
            old(self).inv(),
            !old(self).failed,
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c == WCmd::Fail(WFail::Protocol),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        self.push(Ghost(Fact::Fail), true);
        proof {
            assert(failed(self.trace@)) by {
                assert(is_failure(self.trace@[self.trace@.len() - 1]));
            }
        }
        WCmd::Fail(WFail::Protocol)
    }

    /// Hand every buffered frame to one write.
    fn start_flush(&mut self) -> (c: WCmd)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).phase is Idle,
            old(self).dirty,
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        let ghost t = self.trace@;
        let ghost d = disk_of(self.d0@, t);
        let ghost g = self.gen;
        let ghost p = pays(t, g);
        let ghost ms = marks(t, g);
        let mut bytes: Vec<u8> = Vec::new();
        core::mem::swap(&mut bytes, &mut self.buf);
        proof {
            lemma_pl_prefix(g, p, ms, self.nw@ as int);
            assert(self.flushed * 4096 <= MAX_BLOCKS * 4096) by (nonlinear_arith)
                requires
                    self.flushed <= MAX_BLOCKS,
            ;
        }
        let off = self.flushed * (BLOCK_SIZE as u64);
        let ghost append = bytes@;
        let io = Io::WriteAt(FileId::Log(self.gen), off, bytes);
        let ghost x = Fact::Issue(io@);
        proof {
            let k = self.nw@ as int;
            assert(0 <= k <= p.len() && d.files[FileId::Log(g)].data == flatten(pl_blocks(g, p.take(k), ms)) && off
                == BLOCK_SIZE * pl_blocks(g, p.take(k), ms).len());
            assert(writer_ok(self.d0@, self.g0@, self.e0@, t, x));
            // Check every prefix of the actual buffer handed to the driver.
            assert forall|v: int| 0 <= v <= append.len() implies
                #[trigger] append_prefix_ok(d, t, g, append, v) by {
                lemma_failed_append_prefix(self.d0@, self.g0@, self.e0@, t, g, off, append, v);
            }
        }
        self.push(Ghost(x), false);
        self.phase = WPhase::Write;
        self.io = Ghost(io@);
        proof {
            let t2 = self.trace@;
            assert(disk_of(self.d0@, t2) == d);
            assert(pays(t2, g) == p);
            assert(marks(t2, g) == ms);
            assert(self.buf@.len() == 0);
            assert(t2.last() == Fact::Issue(self.io@));
            assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d, t2, h) by {
                assert(log_durable(d, t, h));
                assert(pays(t2, h) == pays(t, h));
            }
            if g != self.g0@ {
                lemma_created_synced_push(t, x, FileId::Log(g));
            }
            assert(self.phase_inv());
        }
        WCmd::Io(io)
    }

    /// A committed epoch: frame its payload into the buffer. Starts a batch
    /// when the buffer is full.
    pub fn commit(&mut self, e: u64, payload: &[u8]) -> (c: WCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()) || frs(final(self).trace()) == frs(
                old(self).trace(),
            ).push((e, cur_gen(old(self).g0(), old(self).trace()), payload@)),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        if self.failed {
            return WCmd::Fail(WFail::Poisoned);
        }
        let idle = matches!(self.phase, WPhase::Idle);
        let len = payload.len() as u64;
        if !idle || self.epoch == u64::MAX || e != self.epoch + 1 || len >= MAX_BLOCKS || self.next_block
            >= MAX_BLOCKS - len {
            return self.fail_protocol();
        }
        let ghost t = self.trace@;
        let ghost d = disk_of(self.d0@, t);
        let ghost g = self.gen;
        let ghost p = pays(t, g);
        let ghost ms = marks(t, g);
        // The mark: the blocks written so far, all synced (the phase is Idle).
        let mark = self.flushed;
        let ghost x = Fact::Framed(e, self.gen, self.next_block, mark, payload@);
        let ghost old_buf = self.buf@;
        let ghost ms2 = ms.push(mark);
        proof {
            lemma_marks_len(t, g);
            lemma_pl_len(g, p.take(self.nw@ as int), ms);
            lemma_nblocks_le(payload@.len());
            lemma_pl_mark_push(g, p, ms, mark);
            lemma_pl_push(g, p, ms2, payload@);
            assert(mark_of(ms2, p.len() as int) == mark);
            lemma_frame_blocks(g, pl_blocks(g, p, ms).len(), mark, payload@);
            assert(writer_ok(self.d0@, self.g0@, self.e0@, t, x));
            lemma_push(self.d0@, self.g0@, self.e0@, t, x);
            lemma_every_push(t, x, wq(self.d0@, self.g0@, self.e0@));
        }
        let n = frame_record(self.gen, self.next_block, mark, payload, &mut self.buf);
        self.trace = Ghost(self.trace@.push(x));
        self.next_block += n;
        self.epoch = e;
        self.dirty = true;
        proof {
            let t2 = self.trace@;
            let p2 = pays(t2, g);
            assert(p2 == p.push(payload@));
            assert(marks(t2, g) == ms2);
            assert(disk_of(self.d0@, t2) == d);
            let fr = frame(g, pl_blocks(g, p, ms).len(), mark, payload@);
            lemma_flatten_cat(pl_blocks(g, p, ms), fr);
            assert(p2.take(self.nw@ as int) =~= p.take(self.nw@ as int));
            lemma_pl_mark_push(g, p.take(self.nw@ as int), ms, mark);
            assert(d.files[FileId::Log(g)].data + self.buf@ =~= (d.files[FileId::Log(g)].data + old_buf)
                + flatten(fr));
            assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d, t2, h) by {
                assert(log_durable(d, t, h));
                assert(pays(t2, h) == pays(t, h));
            }
            assert forall|h: u64| h > self.gen implies #[trigger] pays(t2, h) == Seq::<Seq<u8>>::empty() by {
                assert(pays(t, h) == Seq::<Seq<u8>>::empty());
            }
            if g != self.g0@ {
                lemma_created_synced_push(t, x, FileId::Log(g));
            }
            assert(failed(t2) == failed(t));
        }
        if self.buf.len() >= MAX_WRITE {
            return self.start_flush();
        }
        WCmd::Idle
    }

    /// The event queue is empty: write out everything buffered.
    pub fn flush(&mut self) -> (c: WCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        if self.failed {
            return WCmd::Fail(WFail::Poisoned);
        }
        match self.phase {
            WPhase::Idle => {},
            _ => {
                return self.fail_protocol();
            },
        }
        if !self.dirty {
            return WCmd::Idle;
        }
        self.start_flush()
    }

    /// Switch to generation `g` (must be the next one; nothing may be
    /// buffered).
    pub fn rotate(&mut self, g: u64) -> (c: WCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        if self.failed {
            return WCmd::Fail(WFail::Poisoned);
        }
        let idle = matches!(self.phase, WPhase::Idle);
        if !idle || self.dirty || self.gen == u64::MAX || g != self.gen + 1 {
            return self.fail_protocol();
        }
        let io = Io::Create(FileId::Log(g));
        let ghost x = Fact::Issue(io@);
        proof {
            assert(writer_ok(self.d0@, self.g0@, self.e0@, self.trace@, x));
        }
        let ghost t = self.trace@;
        self.push(Ghost(x), false);
        self.target = g;
        self.phase = WPhase::RotCreate;
        self.io = Ghost(io@);
        proof {
            let p = pays(t, self.gen);
            let d = disk_of(self.d0@, t);
            assert(self.buf@ =~= Seq::<u8>::empty()) by {
                Self::lemma_take_all(p);
                assert(d.files[FileId::Log(self.gen)].data + self.buf@ == d.files[FileId::Log(self.gen)].data);
            }
            assert forall|h: u64| self.g0@ <= h < self.gen implies #[trigger] log_durable(d, self.trace@, h) by {
                assert(log_durable(d, t, h));
            }
            if self.gen != self.g0@ {
                lemma_created_synced_push(t, x, FileId::Log(self.gen));
            }
        }
        WCmd::Io(io)
    }

    /// The database failed elsewhere: stop.
    pub fn poison(&mut self) -> (c: WCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            final(self).owed() == old(self).owed(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c == WCmd::Fail(WFail::Poisoned),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        if !self.failed {
            self.push(Ghost(Fact::Poisoned), true);
            proof {
                assert(is_failure(self.trace@[self.trace@.len() - 1]));
            }
        }
        WCmd::Fail(WFail::Poisoned)
    }

    /// A non-IO command (`Publish`) was carried out.
    pub fn step(&mut self) -> (c: WCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            disk_of(final(self).d0(), final(self).trace()) == disk_of(old(self).d0(), old(self).trace()),
    {
        if self.failed {
            return WCmd::Fail(WFail::Poisoned);
        }
        match self.phase {
            WPhase::Idle => WCmd::Idle,
            WPhase::Ack => {
                let ghost t = self.trace@;
                let ghost d = disk_of(self.d0@, t);
                let ghost x = Fact::Ack(self.epoch);
                proof {
                    let p = pays(t, self.gen);
                    Self::lemma_take_all(p);
                    assert forall|h: u64| self.g0@ <= h <= self.gen implies #[trigger] log_durable(d, t, h) by {
                        if h < self.gen {
                            assert(log_durable(d, t, h));
                        }
                    }
                    assert(writer_ok(self.d0@, self.g0@, self.e0@, t, x));
                }
                self.push(Ghost(x), false);
                self.phase = WPhase::Idle;
                proof {
                    let p = pays(t, self.gen);
                    assert(self.buf@ =~= Seq::<u8>::empty());
                    assert(d.files[FileId::Log(self.gen)].data + self.buf@ =~= d.files[FileId::Log(
                        self.gen,
                    )].data);
                    assert forall|h: u64| self.g0@ <= h < self.gen implies #[trigger] log_durable(
                        d,
                        self.trace@,
                        h,
                    ) by {
                        assert(log_durable(d, t, h));
                    }
                    if self.gen != self.g0@ {
                        lemma_created_synced_push(t, x, FileId::Log(self.gen));
                    }
                }
                WCmd::Ack(self.epoch)
            },
            _ => self.fail_protocol(),
        }
    }

    /// The outstanding IO command completed with `r`.
    pub fn io_done(&mut self, r: Res) -> (c: WCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            old(self).owed() matches Some(io) ==> disk_of(final(self).d0(), final(self).trace()) == io_effect(
                disk_of(old(self).d0(), old(self).trace()),
                io,
                if r is Ok {
                    ResV::Ok
                } else {
                    ResV::Err
                },
            ),
            old(self).owed() is None ==> disk_of(final(self).d0(), final(self).trace()) == disk_of(
                old(self).d0(),
                old(self).trace(),
            ),
    {
        let outstanding = !matches!(self.phase, WPhase::Idle | WPhase::Ack);
        let ok = matches!(r, Res::Ok);
        let ghost io = self.io@;
        let ghost x = Fact::Done(io, if ok {
            ResV::Ok
        } else {
            ResV::Err
        });
        if self.failed {
            // The command was issued before the failure and ran: record it.
            if outstanding {
                self.push(Ghost(x), !ok);
                self.phase = WPhase::Idle;
            }
            return WCmd::Fail(WFail::Poisoned);
        }
        if !outstanding {
            return self.fail_protocol();
        }
        if ok && matches!(self.phase, WPhase::Write) {
            return self.write_done();
        }
        let ghost t0 = self.trace@;
        let ghost d0 = disk_of(self.d0@, t0);
        self.push(Ghost(x), !ok);
        if !ok {
            self.phase = WPhase::Idle;
            return WCmd::Fail(WFail::Io);
        }
        let ghost t1 = self.trace@;
        let ghost d1 = disk_of(self.d0@, t1);
        let ghost g = self.gen;
        let ghost p = pays(t1, g);
        let ghost ms = marks(t1, g);
        let ghost f = FileId::Log(g);
        proof {
            assert(p == pays(t0, g));
            assert(ms == marks(t0, g));
            assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d0, t1, h) by {
                assert(log_durable(d0, t0, h));
            }
            if g != self.g0@ {
                lemma_created_synced_push(t0, x, f);
            }
        }
        match self.phase {
            WPhase::Sync => {
                self.ns = Ghost(self.nw@);
                self.phase = WPhase::Ack;
                let ghost x2 = Fact::Publish(self.epoch);
                proof {
                    Self::lemma_take_all(p);
                    assert forall|h: u64| self.g0@ <= h <= g implies #[trigger] log_durable(d1, t1, h) by {
                        if h < g {
                            assert(log_durable(d0, t1, h));
                        }
                    }
                    assert(writer_ok(self.d0@, self.g0@, self.e0@, t1, x2));
                }
                self.push(Ghost(x2), false);
                proof {
                    let t2 = self.trace@;
                    assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t2, h) by {
                        assert(log_durable(d1, t1, h));
                    }
                    if g != self.g0@ {
                        lemma_created_synced_push(t1, x2, f);
                    }
                }
                WCmd::Publish(self.epoch)
            },
            WPhase::RotCreate => {
                let tf = FileId::Log(self.target);
                self.cidx = Ghost((t1.len() - 1) as int);
                let io2 = Io::Sync(tf);
                let ghost x2 = Fact::Issue(io2@);
                proof {
                    assert(writer_ok(self.d0@, self.g0@, self.e0@, t1, x2));
                    assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t1, h) by {
                        assert(log_durable(d0, t1, h));
                    }
                }
                self.push(Ghost(x2), false);
                self.phase = WPhase::RotSync;
                self.io = Ghost(io2@);
                proof {
                    let t2 = self.trace@;
                    assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t2, h) by {
                        assert(log_durable(d1, t1, h));
                    }
                    if g != self.g0@ {
                        lemma_created_synced_push(t1, x2, f);
                    }
                }
                WCmd::Io(io2)
            },
            WPhase::RotSync => {
                let io2 = Io::SyncDir;
                let ghost x2 = Fact::Issue(io2@);
                proof {
                    assert(writer_ok(self.d0@, self.g0@, self.e0@, t1, x2));
                    assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t1, h) by {
                        assert(log_durable(d0, t1, h));
                    }
                }
                self.push(Ghost(x2), false);
                self.phase = WPhase::RotSyncDir;
                self.io = Ghost(io2@);
                proof {
                    let t2 = self.trace@;
                    assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t2, h) by {
                        assert(log_durable(d1, t1, h));
                    }
                    if g != self.g0@ {
                        lemma_created_synced_push(t1, x2, f);
                    }
                }
                WCmd::Io(io2)
            },
            WPhase::RotSyncDir => {
                let tg = self.target;
                let ghost tf = FileId::Log(tg);
                let ghost x2 = Fact::Rotated(tg);
                proof {
                    Self::lemma_take_all(p);
                    assert(created_synced(t1, tf)) by {
                        assert(t1[self.cidx@] == Fact::Done(IoV::Create(tf), ResV::Ok));
                        assert(t1[t1.len() - 1] == Fact::Done(IoV::SyncDir, ResV::Ok));
                    }
                    assert(pays(t1, tg) == Seq::<Seq<u8>>::empty());
                    assert(pl_blocks(tg, Seq::<Seq<u8>>::empty(), marks(t1, tg)) == Seq::<Seq<u8>>::empty());
                    assert(log_durable(d1, t1, g));
                    assert(writer_ok(self.d0@, self.g0@, self.e0@, t1, x2));
                    lemma_push(self.d0@, self.g0@, self.e0@, t1, x2);
                    lemma_every_push(t1, x2, wq(self.d0@, self.g0@, self.e0@));
                }
                self.trace = Ghost(self.trace@.push(x2));
                self.gen = tg;
                self.next_block = 0;
                self.flushed = 0;
                self.nw = Ghost(0);
                self.ns = Ghost(0);
                self.dirty = false;
                self.phase = WPhase::Idle;
                proof {
                    let t2 = self.trace@;
                    assert(disk_of(self.d0@, t2) == d1);
                    assert(pays(t2, tg) == Seq::<Seq<u8>>::empty());
                    assert(Seq::<Seq<u8>>::empty().take(0) =~= Seq::<Seq<u8>>::empty());
                    assert(d1.files[tf].data + self.buf@ =~= Seq::<u8>::empty());
                    assert forall|h: u64| self.g0@ <= h < tg implies #[trigger] log_durable(d1, t2, h) by {
                        assert(pays(t2, h) == pays(t1, h));
                        if h < g {
                            assert(log_durable(d0, t0, h));
                        } else {
                            assert(h == g);
                            assert(pays(t1, g) == pays(t0, g));
                        }
                    }
                    assert forall|h: u64| h > tg implies #[trigger] pays(t2, h) == Seq::<Seq<u8>>::empty() by {
                        assert(pays(t1, h) == pays(t0, h));
                    }
                    lemma_created_synced_push(t1, x2, tf);
                    assert(failed(t2) == failed(t1));
                }
                WCmd::Rotated(tg)
            },
            _ => {
                proof {
                    assert(false);
                }
                WCmd::Idle
            },
        }
    }

    /// `io_done` of a write that succeeded: sync it.
    fn write_done(&mut self) -> (c: WCmd)
        requires
            old(self).inv(),
            !old(self).failed,
            old(self).phase is Write,
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).g0() == old(self).g0(),
            final(self).e0() == old(self).e0(),
            w_cmd_ok(final(self).trace(), c),
            frs(final(self).trace()) == frs(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            old(self).owed() matches Some(io) ==> disk_of(final(self).d0(), final(self).trace()) == io_effect(
                disk_of(old(self).d0(), old(self).trace()),
                io,
                ResV::Ok,
            ),
    {
        let ghost io = self.io@;
        let ghost x = Fact::Done(io, ResV::Ok);
        let ghost t0 = self.trace@;
        let ghost d0 = disk_of(self.d0@, t0);
        self.push(Ghost(x), false);
        let ghost t1 = self.trace@;
        let ghost d1 = disk_of(self.d0@, t1);
        let ghost g = self.gen;
        let ghost p = pays(t1, g);
        let ghost ms = marks(t1, g);
        let ghost f = FileId::Log(g);
        proof {
            assert(p == pays(t0, g));
            assert(ms == marks(t0, g));
            assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d0, t1, h) by {
                assert(log_durable(d0, t0, h));
            }
            if g != self.g0@ {
                lemma_created_synced_push(t0, x, f);
            }
        }
        proof {
            lemma_pl_len(g, p.take(self.nw@ as int), ms);
            lemma_write_append(
                d0.files[f].data,
                match io {
                    IoV::WriteAt(_, _, b) => b,
                    _ => Seq::empty(),
                },
            );
            Self::lemma_take_all(p);
            assert(d1.files[f].data == flatten(pl_blocks(g, p, ms)));
            assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t1, h) by {
                assert(log_durable(d0, t1, h));
            }
        }
        self.flushed = self.next_block;
        self.nw = Ghost(p.len());
        self.dirty = false;
        let io2 = Io::Sync(FileId::Log(self.gen));
        let ghost x2 = Fact::Issue(io2@);
        proof {
            assert(writer_ok(self.d0@, self.g0@, self.e0@, t1, x2));
        }
        self.push(Ghost(x2), false);
        self.phase = WPhase::Sync;
        self.io = Ghost(io2@);
        proof {
            let t2 = self.trace@;
            assert forall|h: u64| self.g0@ <= h < g implies #[trigger] log_durable(d1, t2, h) by {
                assert(log_durable(d1, t1, h));
            }
            if g != self.g0@ {
                lemma_created_synced_push(t1, x2, f);
            }
        }
        WCmd::Io(io2)
    }

}

// ------------------------------------------------------------- crashes

/// The payloads of generation `h` that the newest `Publish` or `Ack`
/// covers (0 if none).
pub open spec fn acked_n(t: Seq<Fact>, h: u64) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        match t.last() {
            Fact::Publish(_) => pays(t.drop_last(), h).len(),
            Fact::Ack(_) => pays(t.drop_last(), h).len(),
            _ => acked_n(t.drop_last(), h),
        }
    }
}

/// Log file `h` on `d` holds durably the frames of the first `s` payloads
/// of `p` with marks `ms` (at least the `n` acknowledged ones) and holds
/// the frames of the first `k`; no mark is past the durable blocks; each
/// pending write puts whole blocks of the frames of `p` past the durable
/// ones.
pub open spec fn log_at(d: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat, s: int, k: int) -> bool {
    let m = d.files[FileId::Log(h)];
    &&& n <= s <= k <= p.len()
    &&& m.durable == flatten(pl_blocks(h, p.take(s), ms))
    &&& m.data == flatten(pl_blocks(h, p.take(k), ms))
    &&& forall|j: int| 0 <= j < p.len() ==> #[trigger] mark_of(ms, j) <= pl_blocks(h, p.take(s), ms).len()
    &&& forall|j: int|
        0 <= j < m.pending.len() ==> placed(
            flatten(pl_blocks(h, p, ms)),
            m.durable.len() as int,
            #[trigger] m.pending[j],
        )
}

pub open spec fn log_ok(d: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat) -> bool {
    &&& d.files.contains_key(FileId::Log(h))
    &&& d.dnames.contains(FileId::Log(h))
    &&& exists|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k)
}

/// THE WRITER'S CRASH INVARIANT, for trace `t` from disk `d0` and
/// generation `g0`: each generation written is a log file with a durable
/// name, whose durable frames hold every acknowledged payload and whose
/// unsynced writes are whole frames of later payloads; each before the
/// current one holds durably the frames of all its payloads.
pub open spec fn w_crash_inv(d0: DiskM, g0: u64, t: Seq<Fact>) -> bool {
    let g = cur_gen(g0, t);
    &&& g0 <= g
    &&& forall|h: u64| h > g ==> #[trigger] pays(t, h) == Seq::<Seq<u8>>::empty() && acked_n(t, h) == 0
    &&& forall|h: u64| g0 <= h <= g ==> #[trigger] log_ok(disk_of(d0, t), h, pays(t, h), marks(t, h), acked_n(t, h))
    &&& forall|h: u64| g0 <= h < g ==> #[trigger] log_durable(disk_of(d0, t), t, h)
}

pub proof fn lemma_log_same(d: DiskM, d2: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat)
    requires
        log_ok(d, h, p, ms, n),
        d2.files.contains_key(FileId::Log(h)),
        d2.files[FileId::Log(h)] == d.files[FileId::Log(h)],
        d2.dnames.contains(FileId::Log(h)),
    ensures
        log_ok(d2, h, p, ms, n),
{
    let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
    assert(log_at(d2, h, p, ms, n, s, k));
}

/// A log whose durable frames are those of all its payloads has them all
/// acknowledged.
pub proof fn lemma_log_acked(d: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat)
    requires
        log_ok(d, h, p, ms, n),
        d.files[FileId::Log(h)].durable == flatten(pl_blocks(h, p, ms)),
    ensures
        log_ok(d, h, p, ms, p.len()),
{
    let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
    if s < p.len() {
        lemma_pl_mono(h, p, ms, s);
        lemma_pl_blocks(h, p.take(s), ms);
        lemma_pl_blocks(h, p, ms);
    }
    assert(log_at(d, h, p, ms, p.len(), s, k));
}

proof fn lemma_acked_push(t: Seq<Fact>, x: Fact)
    ensures
        forall|h: u64|
            #[trigger] acked_n(t.push(x), h) == (match x {
                Fact::Publish(_) => pays(t, h).len(),
                Fact::Ack(_) => pays(t, h).len(),
                _ => acked_n(t, h),
            }),
{
    assert(t.push(x).drop_last() =~= t);
}

/// The crash invariant below the current generation, after `x`: only the
/// current generation and the next are written or framed.
proof fn lemma_crash_below(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
    ensures
        forall|h: u64|
            g0 <= h < cur_gen(g0, t.push(x)) ==> #[trigger] log_durable(disk_of(d0, t.push(x)), t.push(x), h),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    let g = cur_gen(g0, t);
    lemma_push(d0, g0, e0, t, x);
    assert forall|h: u64| g0 <= h < cur_gen(g0, t2) implies #[trigger] log_durable(disk_of(d0, t2), t2, h) by {
        if h < g {
            assert(log_durable(d, t, h));
        }
        assert(log_durable(d, t, h));
        assert(pays(t2, h) == pays(t, h));
        if let Fact::Done(io, r) = x {
            lemma_keep(d, io, r, FileId::Log(h));
        }
    }
}

/// The crash invariant above the current generation, after `x`.
proof fn lemma_crash_above(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
    ensures
        g0 <= cur_gen(g0, t.push(x)),
        forall|h: u64|
            h > cur_gen(g0, t.push(x)) ==> #[trigger] pays(t.push(x), h) == Seq::<Seq<u8>>::empty() && acked_n(
                t.push(x),
                h,
            ) == 0,
{
    lemma_push(d0, g0, e0, t, x);
    lemma_acked_push(t, x);
    assert forall|h: u64| h > cur_gen(g0, t.push(x)) implies #[trigger] pays(t.push(x), h)
        == Seq::<Seq<u8>>::empty() && acked_n(t.push(x), h) == 0 by {
        assert(pays(t, h) == Seq::<Seq<u8>>::empty() && acked_n(t, h) == 0);
    }
}

proof fn lemma_crash_framed(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
        x is Framed,
    ensures
        w_crash_inv(d0, g0, t.push(x)),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    let mk = x->Framed_3;
    let pl = x->Framed_4;
    let g = cur_gen(g0, t);
    lemma_push(d0, g0, e0, t, x);
    lemma_acked_push(t, x);
    lemma_crash_above(d0, g0, e0, t, x);
    lemma_crash_below(d0, g0, e0, t, x);
    assert forall|h: u64| g0 <= h <= cur_gen(g0, t2) implies #[trigger] log_ok(
        disk_of(d0, t2),
        h,
        pays(t2, h),
        marks(t2, h),
        acked_n(t2, h),
    ) by {
        assert(log_ok(d, h, pays(t, h), marks(t, h), acked_n(t, h)));
        if h == g {
            lemma_marks_len(t, h);
            lemma_crash_framed_cur(d, h, pays(t, h), marks(t, h), acked_n(t, h), mk, pl);
        }
    }
}

/// A frame appended to the current generation keeps it a log file.
proof fn lemma_crash_framed_cur(d: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat, mk: u64, pl: Seq<u8>)
    requires
        log_ok(d, h, p, ms, n),
        ms.len() == p.len(),
        mk as int * BLOCK_SIZE as int <= d.files[FileId::Log(h)].durable.len(),
    ensures
        log_ok(d, h, p.push(pl), ms.push(mk), n),
{
    let p2 = p.push(pl);
    let ms2 = ms.push(mk);
    let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
    assert(p2.take(s) =~= p.take(s));
    assert(p2.take(k) =~= p.take(k));
    lemma_pl_mark_push(h, p.take(s), ms, mk);
    lemma_pl_mark_push(h, p.take(k), ms, mk);
    lemma_pl_mark_push(h, p, ms, mk);
    lemma_pl_blocks(h, p.take(s), ms);
    let sb = pl_blocks(h, p.take(s), ms).len();
    assert forall|j: int| 0 <= j < p2.len() implies #[trigger] mark_of(ms2, j) <= sb by {
        if j < p.len() {
            assert(mark_of(ms, j) <= sb);
            assert(ms2[j] == ms[j]);
        }
    }
    let fr = frame(h, pl_blocks(h, p, ms).len(), mk, pl);
    lemma_pl_push(h, p, ms2, pl);
    lemma_flatten_cat(pl_blocks(h, p, ms), fr);
    let m = d.files[FileId::Log(h)];
    assert forall|j: int| 0 <= j < m.pending.len() implies placed(
        flatten(pl_blocks(h, p2, ms2)),
        m.durable.len() as int,
        #[trigger] m.pending[j],
    ) by {
        lemma_placed_ext(flatten(pl_blocks(h, p, ms)), flatten(fr), m.durable.len() as int, m.pending[j]);
    }
    assert(log_at(d, h, p2, ms2, n, s, k));
}

proof fn lemma_crash_acked(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
        x is Publish || x is Ack,
    ensures
        w_crash_inv(d0, g0, t.push(x)),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    lemma_push(d0, g0, e0, t, x);
    lemma_acked_push(t, x);
    lemma_crash_above(d0, g0, e0, t, x);
    lemma_crash_below(d0, g0, e0, t, x);
    assert forall|h: u64| g0 <= h <= cur_gen(g0, t2) implies #[trigger] log_ok(
        disk_of(d0, t2),
        h,
        pays(t2, h),
        marks(t2, h),
        acked_n(t2, h),
    ) by {
        assert(log_ok(d, h, pays(t, h), marks(t, h), acked_n(t, h)));
        assert(log_durable(d, t, h));
        lemma_log_acked(d, h, pays(t, h), marks(t, h), acked_n(t, h));
    }
}

proof fn lemma_crash_rotated(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
        x is Rotated,
    ensures
        w_crash_inv(d0, g0, t.push(x)),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    let gn = x->Rotated_0;
    lemma_push(d0, g0, e0, t, x);
    lemma_acked_push(t, x);
    lemma_crash_above(d0, g0, e0, t, x);
    lemma_crash_below(d0, g0, e0, t, x);
    assert forall|h: u64| g0 <= h <= cur_gen(g0, t2) implies #[trigger] log_ok(
        disk_of(d0, t2),
        h,
        pays(t2, h),
        marks(t2, h),
        acked_n(t2, h),
    ) by {
        if h == gn {
            assert(pays(t, h) == Seq::<Seq<u8>>::empty() && acked_n(t, h) == 0);
            let e = Seq::<Seq<u8>>::empty();
            assert(e.take(0) =~= e);
            assert(log_at(d, h, e, marks(t2, h), 0, 0, 0));
        } else {
            assert(log_ok(d, h, pays(t, h), marks(t, h), acked_n(t, h)));
        }
    }
}

/// A write of `b` at the end of file `m`'s data that extends it to `full`,
/// where every pending write of `m` is placed: the file after it holds
/// `full`, and every pending write, the new one too, is placed in it.
proof fn lemma_write_end(m: FileM, off: int, b: Seq<u8>, full: Seq<u8>)
    requires
        off == m.data.len(),
        m.durable.len() <= off,
        off % (BLOCK_SIZE as int) == 0,
        b.len() % (BLOCK_SIZE as nat) == 0,
        m.data + b == full,
        forall|j: int| 0 <= j < m.pending.len() ==> placed(full, m.durable.len() as int, #[trigger] m.pending[j]),
    ensures
        write_into(m.data, off, b) == full,
        forall|j: int|
            0 <= j < m.pending.push((off, b)).len() ==> placed(
                full,
                m.durable.len() as int,
                #[trigger] m.pending.push((off, b))[j],
            ),
{
    lemma_write_append(m.data, b);
    assert(full.subrange(off, off + b.len()) =~= b);
    let pd = m.pending.push((off, b));
    assert forall|j: int| 0 <= j < pd.len() implies placed(full, m.durable.len() as int, #[trigger] pd[j]) by {
        if j < m.pending.len() {
            assert(pd[j] == m.pending[j]);
        }
    }
}

/// A prefix of a prefix.
proof fn lemma_take_take(p: Seq<Seq<u8>>, k: int, s: int)
    requires
        0 <= s <= k <= p.len(),
    ensures
        p.take(k).take(s) == p.take(s),
{
    assert(p.take(k).take(s) =~= p.take(s));
}

/// The flattened blocks of payloads `ps` are whole blocks.
proof fn lemma_pl_len(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>)
    ensures
        flatten(pl_blocks(gen, ps, ms)).len() == BLOCK_SIZE * pl_blocks(gen, ps, ms).len(),
{
    lemma_pl_blocks(gen, ps, ms);
}

/// A completed write to the current generation keeps it a log file.
proof fn lemma_crash_write(d: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat, io: IoV)
    requires
        log_ok(d, h, p, ms, n),
        io is WriteAt,
        w_write(d, h, p, ms, io),
    ensures
        log_ok(io_effect(d, io, ResV::Ok), h, p, ms, n),
{
    let f = FileId::Log(h);
    let d2 = io_effect(d, io, ResV::Ok);
    let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
    let m = d.files[f];
    let off = io->WriteAt_1;
    let b = io->WriteAt_2;
    let kw = choose|kw: int|
        #![trigger p.take(kw)]
        0 <= kw <= p.len() && m.data == flatten(pl_blocks(h, p.take(kw), ms)) && off == BLOCK_SIZE * pl_blocks(
            h,
            p.take(kw),
            ms,
        ).len();
    let full = flatten(pl_blocks(h, p, ms));
    lemma_pl_len(h, p.take(kw), ms);
    lemma_pl_len(h, p.take(k), ms);
    lemma_pl_len(h, p.take(s), ms);
    lemma_pl_len(h, p, ms);
    lemma_pl_prefix(h, p.take(k), ms, s);
    lemma_take_take(p, k, s);
    lemma_write_end(m, off as int, b, full);
    LogWriter::lemma_take_all(p);
    assert(log_at(d2, h, p, ms, n, s, p.len() as int));
}

proof fn lemma_crash_done(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
        x is Done,
    ensures
        w_crash_inv(d0, g0, t.push(x)),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    let d2 = disk_of(d0, t2);
    let io = x->Done_0;
    let r = x->Done_1;
    lemma_push(d0, g0, e0, t, x);
    lemma_acked_push(t, x);
    lemma_crash_above(d0, g0, e0, t, x);
    lemma_crash_below(d0, g0, e0, t, x);
    assert forall|h: u64| g0 <= h <= cur_gen(g0, t2) implies #[trigger] log_ok(
        d2,
        h,
        pays(t2, h),
        marks(t2, h),
        acked_n(t2, h),
    ) by {
        let p = pays(t, h);
        let ms = marks(t, h);
        let n = acked_n(t, h);
        let f = FileId::Log(h);
        assert(log_ok(d, h, p, ms, n));
        if r is Err {
        } else if io_file(io) != Some(f) {
            lemma_keep(d, io, r, f);
            lemma_log_same(d, d2, h, p, ms, n);
        } else if io is WriteAt {
            lemma_crash_write(d, h, p, ms, n, io);
        } else if io is Sync {
            let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
            lemma_pl_prefix(h, p.take(k), ms, s);
            assert(p.take(k).take(s) =~= p.take(s));
            assert(log_at(d2, h, p, ms, n, k, k));
        }
    }
}

proof fn lemma_w_crash_step(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, x: Fact)
    requires
        w_crash_inv(d0, g0, t),
        writer_ok(d0, g0, e0, t, x),
    ensures
        w_crash_inv(d0, g0, t.push(x)),
{
    match x {
        Fact::Framed(..) => lemma_crash_framed(d0, g0, e0, t, x),
        Fact::Publish(_) => lemma_crash_acked(d0, g0, e0, t, x),
        Fact::Ack(_) => lemma_crash_acked(d0, g0, e0, t, x),
        Fact::Rotated(_) => lemma_crash_rotated(d0, g0, e0, t, x),
        Fact::Done(..) => lemma_crash_done(d0, g0, e0, t, x),
        _ => {
            lemma_push(d0, g0, e0, t, x);
            lemma_acked_push(t, x);
            lemma_crash_above(d0, g0, e0, t, x);
            lemma_crash_below(d0, g0, e0, t, x);
            assert forall|h: u64| g0 <= h <= cur_gen(g0, t.push(x)) implies #[trigger] log_ok(
                disk_of(d0, t.push(x)),
                h,
                pays(t.push(x), h),
                marks(t.push(x), h),
                acked_n(t.push(x), h),
            ) by {
                assert(log_ok(disk_of(d0, t), h, pays(t, h), marks(t, h), acked_n(t, h)));
            }
        },
    }
}

/// The crash invariant holds for every trace the log writer's safety
/// properties allow, from its start disk.
pub proof fn lemma_w_crash(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>)
    requires
        writer_start(d0, g0),
        every(t, wq(d0, g0, e0)),
    ensures
        w_crash_inv(d0, g0, t),
    decreases t.len(),
{
    if t.len() == 0 {
        let e = Seq::<Seq<u8>>::empty();
        assert(e.take(0) =~= e);
        assert(log_at(d0, g0, e, Seq::<u64>::empty(), 0, 0, 0));
    } else {
        let t0 = t.drop_last();
        assert(t0.push(t.last()) =~= t);
        crate::compose::lemma_every_pop(t0, t.last(), wq(d0, g0, e0));
        lemma_w_crash(d0, g0, e0, t0);
        lemma_w_crash_step(d0, g0, e0, t0, t.last());
    }
}

/// Log generation `h` is a file of crash image `c`, and wal's crash model
/// admits it with marks `ms` and at least the first `n` payloads of `p`
/// durable.
pub open spec fn log_survives(c: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat) -> bool {
    &&& c.files.contains_key(FileId::Log(h))
    &&& exists|s: nat| n <= s && #[trigger] pl_crash_ok(h, p, ms, s, disk_blocks(c.files[FileId::Log(h)].data))
}

/// THE WRITER'S CRASH LEMMA. In a crash image `c` of a disk on which log
/// generation `h` is as the crash invariant says, the file survives, and
/// wal's crash model admits it with at least the `n` acknowledged payloads
/// durable: `recover` returns a prefix of the payloads that holds them.
pub proof fn lemma_log_crash(d: DiskM, c: DiskM, h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, n: nat)
    requires
        log_ok(d, h, p, ms, n),
        crash_disk(d, c),
    ensures
        log_survives(c, h, p, ms, n),
{
    let f = FileId::Log(h);
    let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
    assert(c.files.contains_key(f));
    let m = d.files[f];
    lemma_crash_log(h, p, ms, s as nat, m, c.files[f].data);
    assert(pl_crash_ok(h, p, ms, s as nat, disk_blocks(c.files[f].data)));
}

pub open spec fn append_prefix_ok(d: DiskM, t: Seq<Fact>, h: u64, b: Seq<u8>, visible: int) -> bool {
    exists|s: nat| acked_n(t, h) <= s && #[trigger] pl_crash_ok(
        h, pays(t, h), marks(t, h), s,
        disk_blocks(d.files[FileId::Log(h)].data + b.take(visible)),
    )
}

/// A failed append can leave any byte prefix visible to a same-boot
/// reopen. Without another write or a power cut, this generation still
/// meets the WAL recovery precondition for every acknowledged payload.
/// This does not assume the failed append was atomic.
pub proof fn lemma_failed_append_prefix(
    d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, h: u64,
    off: u64, b: Seq<u8>, visible: int,
)
    requires
        writer_start(d0, g0),
        every(t, wq(d0, g0, e0)),
        h == cur_gen(g0, t),
        writer_ok(d0, g0, e0, t, Fact::Issue(IoV::WriteAt(FileId::Log(h), off, b))),
        0 <= visible <= b.len(),
    ensures
        append_prefix_ok(disk_of(d0, t), t, h, b, visible),
{
    lemma_w_crash(d0, g0, e0, t);
    let d = disk_of(d0, t);
    let p = pays(t, h);
    let ms = marks(t, h);
    let n = acked_n(t, h);
    assert(log_ok(d, h, p, ms, n));
    let (s, k) = choose|s: int, k: int| #[trigger] log_at(d, h, p, ms, n, s, k);
    let data = d.files[FileId::Log(h)].data;
    let bytes = data + b.take(visible);
    let disk = disk_blocks(bytes);
    let intended = pl_blocks(h, p, ms);
    let synced = pl_blocks(h, p.take(s), ms);
    lemma_pl_prefix(h, p.take(k), ms, s);
    lemma_take_take(p, k, s);
    lemma_pl_blocks(h, p.take(k), ms);
    lemma_pl_blocks(h, p, ms);
    assert(data + b == flatten(intended));
    assert(bytes =~= flatten(intended).take(bytes.len() as int));
    assert(synced.len() * BLOCK_SIZE <= bytes.len());
    assert(synced.len() <= disk.len() <= intended.len());
    assert forall|i: int| 0 <= i < disk.len() implies #[trigger] disk[i] == intended[i] by {
        lemma_flatten_page(intended, i);
        assert(disk[i] =~= pg(flatten(intended), i));
    }
    assert(pl_crash_ok(h, p, ms, s as nat, disk));
}

} // verus!
