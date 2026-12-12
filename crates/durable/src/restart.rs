//! Restart: recovery on a disk a crash left.
//!
//! `plan_ok(c, sb, T)` describes a disk recovery must restart from: every
//! file clean, the manifest naming `sb`, its checkpoint agreeing with `sb`,
//! log generations `sb.log_gen .. T` present and no later one, their
//! epochs contiguous from the checkpoint's, and each cut where its records
//! stop (`log_tail_ok`: no valid block after that claims more synced blocks).
//!
//! THE RESTART THEOREM (`theorem_restart`): on such a disk, given truthful
//! results, recovery fails only for a reason the disk does not cause (`Io`,
//! `CkptMissing`, `Overflow`, `Protocol`), and when it recovers, it does so
//! to `sb` and generation `T`, having handed out for replay exactly the
//! checkpoint's records and then those of each generation in order
//! (`got`, `ck_recs`, `cat`).
use vstd::prelude::*;
// Used only by proofs, which rustc builds erase: import them only when
// Verus keeps the ghost code.
#[cfg(verus_keep_ghost)]
use {
    crate::ckpt::*, crate::committer::*, crate::compose::*, crate::engine::*, crate::model::*, crate::recovery::*,
    crate::writer::*, clank_wal::*,
};

verus! {

/// The records recovery handed out for replay in trace `t`, in order.
pub open spec fn got(t: Seq<Fact>) -> Seq<RecordV>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        match t.last() {
            Fact::Replay(_, recs) => got(t.drop_last()) + recs,
            _ => got(t.drop_last()),
        }
    }
}

/// The records of log generations `lo .. hi` of `d`, in order.
pub open spec fn cat(d: DiskM, lo: u64, hi: int) -> Seq<RecordV>
    decreases hi - lo,
{
    if hi <= lo {
        Seq::empty()
    } else {
        cat(d, lo, hi - 1) + log_recs(d, (hi - 1) as u64)
    }
}

/// The records of the checkpoint `sb` names on `d` (none without one).
pub open spec fn ck_recs(d: DiskM, sb: Superblock) -> Seq<RecordV> {
    if sb.ckpt_id == 0 {
        Seq::empty()
    } else {
        scan(sb.ckpt_id, disk_blocks(d.files[FileId::Ckpt(sb.ckpt_id)].data), 0, Seq::empty()).0
    }
}

/// Recovery restarts from disk `c` to superblock `sb` and the log
/// generations `sb.log_gen .. t_gen` (`t_gen` past `u64::MAX` when every
/// generation from `log_gen` on is present).
pub open spec fn plan_ok(c: DiskM, sb: Superblock, t_gen: int) -> bool {
    let mf = FileId::Manifest;
    let ck = FileId::Ckpt(sb.ckpt_id);
    &&& forall|f: FileId| #[trigger]
        c.files.contains_key(f) ==> c.files[f].durable == c.files[f].data && c.files[f].pending.len() == 0
    &&& c.files.contains_key(mf)
    &&& names_sb(c.files[mf].data, sb)
    &&& (sb.ckpt_id != 0 ==> c.files.contains_key(ck) && ck_ok(sb, c.files[ck].data))
    &&& sb.log_gen <= t_gen
    &&& forall|h: u64| h >= sb.log_gen ==> (#[trigger] c.files.contains_key(FileId::Log(h)) <==> h < t_gen)
    &&& forall|h: u64, j: int|
        sb.log_gen <= h < t_gen && 0 <= j < log_recs(c, h).len() ==> (#[trigger] log_recs(c, h)[j]).0
            == start_ep(sb) + cat(c, sb.log_gen, h as int).len() + 1 + j
    &&& forall|h: u64| sb.log_gen <= h < t_gen ==> #[trigger] log_tail_ok(c, h)
}

/// The failures a restart may report: none that the disk causes.
pub open spec fn env_fail(why: RFail) -> bool {
    why is Io || why is CkptMissing || why is Overflow || why is Protocol
}

/// File `f` of `d` is that of `c`.
pub open spec fn untouched(c: DiskM, d: DiskM, f: FileId) -> bool {
    d.files.contains_key(f) && d.files[f] == c.files[f]
}

/// What a recovery trace `t` from plan disk `c` (superblock `sb`) keeps:
/// the listing is of `c`; before the pick every file, and after it every
/// file `sb` names other than the manifest, is untouched (recovery writes
/// the other manifest slot before it removes a file); the pick is `sb`;
/// what was handed out is the checkpoint's records and the generations
/// from `log_gen` to `next`.
pub open spec fn rinv(c: DiskM, sb: Superblock, t: Seq<Fact>) -> bool {
    let d = disk_of(c, t);
    let s = rs(t);
    let lo = sb.log_gen;
    &&& (s.dsync ==> s.listed is Some)
    &&& (s.picked is Some ==> s.listed is Some)
    &&& (s.listed is Some ==> forall|f: FileId|
        #![trigger listed(s, f)]
        #![trigger c.files.contains_key(f)]
        listed(s, f) <==> c.files.contains_key(f))
    &&& forall|f: FileId| #[trigger]
        c.files.contains_key(f) && (s.picked is None || (f != FileId::Manifest && named(sb, f))) ==> untouched(
            c,
            d,
            f,
        )
    &&& (s.picked is Some ==> s.picked == Some(sb))
    &&& (s.picked is None ==> !s.ckpt && got(t) == Seq::<RecordV>::empty())
    &&& (s.picked is Some ==> {
        &&& lo <= s.next
        &&& (s.ckpt ==> sb.ckpt_id != 0)
        &&& (!s.ckpt && sb.ckpt_id != 0 ==> s.next == lo)
        &&& (forall|h: u64| lo <= h < s.next ==> #[trigger] c.files.contains_key(FileId::Log(h)))
        &&& got(t) == (if s.ckpt {
            ck_recs(c, sb)
        } else {
            Seq::empty()
        }) + cat(c, lo, s.next as int)
        &&& s.ep == start_ep(sb) + cat(c, lo, s.next as int).len()
    })
}

/// A manifest image names one superblock.
pub proof fn lemma_names_sb_unique(m: Seq<u8>, a: Superblock, b: Superblock)
    requires
        names_sb(m, a),
        names_sb(m, b),
    ensures
        a == b,
{
    if a.seq % 2 == b.seq % 2 {
        lemma_sb_inj(a, b);
    } else {
        assert(slot_sb(m, 1 - (a.seq % 2) as int, b));
        assert(slot_sb(m, 1 - (b.seq % 2) as int, a));
    }
}

/// A command completed on plan disk `c` keeps file `f` untouched, unless
/// it removes `f`.
proof fn lemma_untouched_done(c: DiskM, d: DiskM, io: IoV, r: ResV, f: FileId)
    requires
        untouched(c, d, f),
        c.files[f].durable == c.files[f].data,
        c.files[f].pending.len() == 0,
        truthful(d, Fact::Done(io, r)),
        io != IoV::Remove(f),
        r is Err || io != IoV::Create(f),
        r is Err || !(io matches IoV::WriteAt(g, _, _) && g == f),
    ensures
        untouched(c, io_effect(d, io, r), f),
{
    let m = c.files[f];
    if !(r is Err) && io_file(io) == Some(f) {
        match io {
            IoV::Read(_) => if let ResV::Data(b) = r {
                assert(FileM { data: b, ..m } == m);
            },
            IoV::Sync(_) => {
                assert(m.pending =~= Seq::<(int, Seq<u8>)>::empty());
                assert(FileM { durable: m.data, pending: Seq::empty(), ..m } == m);
            },
            _ => {},
        }
    } else if !(r is Err) {
        lemma_keep(d, io, r, f);
    }
}

/// The invariant of a recovery trace from plan disk `c`.
proof fn lemma_rinv(c: DiskM, sb: Superblock, t_gen: int, t: Seq<Fact>)
    requires
        every(t, rq(c)),
        every(t, tq(c)),
        plan_ok(c, sb, t_gen),
    ensures
        rinv(c, sb, t),
    decreases t.len(),
{
    let lo = sb.log_gen;
    if t.len() == 0 {
        assert(disk_of(c, t) == c);
        return;
    }
    let t1 = t.drop_last();
    let x = t.last();
    assert(t1.push(x) =~= t);
    lemma_every_pop(t1, x, rq(c));
    lemma_every_pop(t1, x, tq(c));
    lemma_rinv(c, sb, t_gen, t1);
    let d1 = disk_of(c, t1);
    let s1 = rs(t1);
    let d = disk_of(c, t);
    let s = rs(t);
    assert(s == rs_step(s1, x));
    match x {
        Fact::Done(io, r) => lemma_rinv_done(c, sb, t_gen, t1, io, r),
        Fact::Picked(p) => {
            let mf = FileId::Manifest;
            assert(d == d1);
            assert(got(t) == got(t1));
            assert(untouched(c, d1, mf));
            lemma_names_sb_unique(c.files[mf].data, p, sb);
            assert(cat(c, lo, lo as int) == Seq::<RecordV>::empty());
            assert(got(t) =~= Seq::<RecordV>::empty() + cat(c, lo, lo as int));
        },
        Fact::Replay(f, recs) => lemma_rinv_replay(c, sb, t_gen, t1, f, recs),
        _ => {
            assert(d == d1);
            assert(got(t) == got(t1));
        },
    }
}

/// `lemma_rinv` for a completed command.
proof fn lemma_rinv_done(c: DiskM, sb: Superblock, t_gen: int, t1: Seq<Fact>, io: IoV, r: ResV)
    requires
        every(t1, rq(c)),
        rec_ok(c, t1, Fact::Done(io, r)),
        truthful(disk_of(c, t1), Fact::Done(io, r)),
        plan_ok(c, sb, t_gen),
        rinv(c, sb, t1),
    ensures
        rinv(c, sb, t1.push(Fact::Done(io, r))),
{
    let mf = FileId::Manifest;
    let x = Fact::Done(io, r);
    let t = t1.push(x);
    assert(t.drop_last() =~= t1);
    let d1 = disk_of(c, t1);
    let s1 = rs(t1);
    let d = disk_of(c, t);
    let s = rs(t);
    assert(s == rs_step(s1, x));
    assert(d == io_effect(d1, io, r));
    assert(got(t) == got(t1));
    let t2 = t1.drop_last();
    assert(t2.push(Fact::Issue(io)) =~= t1);
    lemma_every_pop(t2, Fact::Issue(io), rq(c));
    assert(rec_ok(c, t2, Fact::Issue(io)));
    assert(disk_of(c, t2) == d1);
    assert(rs(t2) == s1);
    if io is List && r is Names {
        assert(t2.len() == 0);
        assert(d1 == c);
        assert(truthful(d1, x));
        assert(s1.picked is None);
        assert(got(t1) == got(t2));
    }
    assert forall|f: FileId| #[trigger]
        c.files.contains_key(f) && (s.picked is None || (f != mf && named(sb, f))) implies untouched(c, d, f) by {
        assert(untouched(c, d1, f));
        if !(r is Err) {
            if io == IoV::Create(f) {
                assert(s1.listed is Some);
                assert(listed(s1, f));
                if f == mf {
                    assert(names_sb(d1.files[mf].data, sb));
                }
            }
            if let IoV::WriteAt(g, _, _) = io {
                if g == f {
                    assert(d1.files[mf].data.len() >= 2 * SB_SLOT);
                }
            }
        }
        if io == IoV::Remove(f) && !(r is Err) {
            assert(named(s1.picked->Some_0, f));
        }
        lemma_untouched_done(c, d1, io, r, f);
    }
}

/// `lemma_rinv` for a replayed file.
proof fn lemma_rinv_replay(c: DiskM, sb: Superblock, t_gen: int, t1: Seq<Fact>, f: FileId, recs: Seq<RecordV>)
    requires
        rec_ok(c, t1, Fact::Replay(f, recs)),
        plan_ok(c, sb, t_gen),
        rinv(c, sb, t1),
    ensures
        rinv(c, sb, t1.push(Fact::Replay(f, recs))),
{
    let lo = sb.log_gen;
    let x = Fact::Replay(f, recs);
    let t = t1.push(x);
    assert(t.drop_last() =~= t1);
    let d1 = disk_of(c, t1);
    let s1 = rs(t1);
    let d = disk_of(c, t);
    let s = rs(t);
    assert(s == rs_step(s1, x));
    assert(d == d1);
    assert(got(t) == got(t1) + recs);
    match f {
        FileId::Ckpt(i) => {
            let ck = FileId::Ckpt(i);
            assert(untouched(c, d1, ck));
            assert(recs == ck_recs(c, sb));
            assert(cat(c, lo, lo as int) == Seq::<RecordV>::empty());
            assert(got(t) =~= ck_recs(c, sb) + cat(c, lo, s.next as int));
        },
        FileId::Log(g) => {
            let lg = FileId::Log(g);
            assert(listed(s1, lg));
            assert(c.files.contains_key(lg));
            assert(untouched(c, d1, lg));
            let n = choose|n: u64| #[trigger] recovered_from(g, d1.files[lg].durable, recs, n);
            assert(recs == log_recs(c, g));
            assert(cat(c, lo, g + 1) == cat(c, lo, g as int) + log_recs(c, g));
            let pre = if s1.ckpt {
                ck_recs(c, sb)
            } else {
                Seq::empty()
            };
            assert(got(t) =~= pre + cat(c, lo, s.next as int));
            if recs.len() > 0 {
                assert(recs[recs.len() - 1].0 == s1.ep + 1 + (recs.len() - 1));
            }
        },
        FileId::Manifest | FileId::Pages => {},
    }
}

/// THE RESTART THEOREM. Recovery run on plan disk `c` with truthful
/// results fails only with `env_fail`, and recovers, if it does, to `sb`,
/// generation `t_gen` and the epoch of the last record replayed, having
/// handed out the checkpoint's records and then each generation's.
pub proof fn theorem_restart(c: DiskM, sb: Superblock, t_gen: int, t: Seq<Fact>)
    requires
        every(t, rq(c)),
        every(t, tq(c)),
        plan_ok(c, sb, t_gen),
    ensures
        forall|why: RFail| #[trigger] why_ok(c, t, why) ==> env_fail(why),
        t.len() > 0 ==> (t.last() matches Fact::Recovered(p, g, e) ==> {
            &&& p == sb
            &&& g == t_gen
            &&& e == start_ep(sb) + cat(c, sb.log_gen, t_gen).len()
            &&& got(t) == ck_recs(c, sb) + cat(c, sb.log_gen, t_gen)
        }),
{
    let mf = FileId::Manifest;
    let lo = sb.log_gen;
    lemma_rinv(c, sb, t_gen, t);
    let d = disk_of(c, t);
    let s = rs(t);
    assert forall|why: RFail| #[trigger] why_ok(c, t, why) implies env_fail(why) by {
        match why {
            RFail::NoSuperblock => {
                assert(listed(s, mf));
                assert(untouched(c, d, mf));
                assert(names_sb(d.files[mf].data, sb));
            },
            RFail::CkptBlocks(_, _) => {
                assert(untouched(c, d, FileId::Ckpt(sb.ckpt_id)));
            },
            RFail::CkptEpoch => {
                assert(untouched(c, d, FileId::Ckpt(sb.ckpt_id)));
            },
            RFail::EpochGap(_, _) => {
                let lg = FileId::Log(s.next);
                assert(c.files.contains_key(lg));
                assert(untouched(c, d, lg));
                assert(log_recs(d, s.next) == log_recs(c, s.next));
                let j = choose|j: int|
                    0 <= j < log_recs(d, s.next).len() && (#[trigger] log_recs(d, s.next)[j]).0 != s.ep + 1 + j;
                assert(log_recs(c, s.next)[j].0 == start_ep(sb) + cat(c, lo, s.next as int).len() + 1 + j);
            },
            RFail::LogCut(..) => {
                let lg = FileId::Log(s.next);
                assert(c.files.contains_key(lg));
                assert(untouched(c, d, lg));
                assert(log_tail_ok(c, s.next));
            },
            RFail::StrayLog(h) => {
                assert(!c.files.contains_key(FileId::Log(s.next)));
                assert(c.files.contains_key(FileId::Log(h)));
            },
            _ => {},
        }
    }
    if t.len() > 0 {
        if let Fact::Recovered(p, g, e) = t.last() {
            let t1 = t.drop_last();
            assert(t1.push(t.last()) =~= t);
            lemma_every_pop(t1, t.last(), rq(c));
            lemma_every_pop(t1, t.last(), tq(c));
            lemma_rinv(c, sb, t_gen, t1);
            let s1 = rs(t1);
            assert(s == s1);
            assert(got(t) == got(t1));
            if s1.next > t_gen {
                assert(c.files.contains_key(FileId::Log(t_gen as u64)));
            }
            if s1.next < t_gen {
                assert(c.files.contains_key(FileId::Log(s1.next)));
                assert(listed(s1, FileId::Log(s1.next)));
            }
            if sb.ckpt_id == 0 {
                assert(!s1.ckpt);
                assert(ck_recs(c, sb) == Seq::<RecordV>::empty());
            }
        }
    }
}

// ------------------------------------------------------------- the engine's logs

/// The frames of a prefix are a prefix of the frames.
proof fn lemma_frs_prefix(s: Seq<Fact>, t: Seq<Fact>)
    requires
        s.is_prefix_of(t),
    ensures
        frs(s).is_prefix_of(frs(t)),
    decreases t.len(),
{
    if s.len() == t.len() {
        assert(s =~= t);
        lemma_pre_refl(frs(t));
    } else {
        let t1 = t.drop_last();
        assert(s =~= t1.subrange(0, s.len() as int));
        lemma_frs_prefix(s, t1);
        if let Fact::Framed(e, g, _, _, pl) = t.last() {
            lemma_pre_push(frs(t1), (e, g, pl));
            lemma_pre_trans(frs(s), frs(t1), frs(t));
        }
    }
}

/// An owed completion frames nothing.
proof fn lemma_frs_owed(t: Seq<Fact>, o: Option<IoV>, r: ResV)
    ensures
        frs(with_owed(t, o, r)) == frs(t),
{
    if let Some(io) = o {
        assert(t.push(Fact::Done(io, r)).drop_last() =~= t);
    }
}

/// Under the cut `(g, b)`, an epoch sent is at most `b` exactly when it
/// went to a generation below `g`.
proof fn lemma_fr_cut(t: Seq<CoFact>, g: u64, b: u64)
    requires
        cut_ok(t, g, b),
    ensures
        forall|k: int| 0 <= k < co_frs(t).len() ==> ((#[trigger] co_frs(t)[k]).0 <= b <==> co_frs(t)[k].1 < g),
    decreases t.len(),
{
    if t.len() > 0 {
        let t1 = t.drop_last();
        let n = t.len() - 1;
        assert forall|j: int| 0 <= j < t1.len() && #[trigger] t1[j] is Sent implies (t1[j]->Sent_0 <= b
            <==> t1[j]->Sent_1 < g) by {
            assert(t[j] == t1[j]);
        }
        lemma_fr_cut(t1, g, b);
        if t[n] is Sent {
            assert(t[n]->Sent_0 <= b <==> t[n]->Sent_1 < g);
        }
        assert forall|k: int| 0 <= k < co_frs(t).len() implies ((#[trigger] co_frs(t)[k]).0 <= b
            <==> co_frs(t)[k].1 < g) by {
            if k < co_frs(t1).len() {
                assert(co_frs(t)[k] == co_frs(t1)[k]);
            }
        }
    }
}

/// `below` grows with the bound.
proof fn lemma_below_mono(s: Seq<(u64, u64, Seq<u8>)>, x: int, y: int)
    requires
        x <= y,
    ensures
        below(s, x) <= below(s, y),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_below_mono(s.drop_last(), x, y);
    }
}

/// The records of generations `a .. c` are those of `a .. b`, then
/// `b .. c`.
proof fn lemma_cat_split(d: DiskM, a: u64, b: u64, c: int)
    requires
        a <= b <= c,
    ensures
        cat(d, a, c) == cat(d, a, b as int) + cat(d, b, c),
    decreases c - b,
{
    if c == b {
        assert(cat(d, a, b as int) + cat(d, b, c) =~= cat(d, a, b as int));
    } else {
        lemma_cat_split(d, a, b, c - 1);
        assert(cat(d, a, b as int) + cat(d, b, c) =~= cat(d, a, b as int) + cat(d, b, c - 1) + log_recs(
            d,
            (c - 1) as u64,
        ));
    }
}

/// Disks with the same records in generations `lo .. hi` have the same
/// `cat` there.
proof fn lemma_cat_eq(d1: DiskM, d2: DiskM, lo: u64, hi: int)
    requires
        hi <= u64::MAX + 1,
        forall|h: u64| lo <= h < hi ==> #[trigger] log_recs(d1, h) == log_recs(d2, h),
    ensures
        cat(d1, lo, hi) == cat(d2, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_cat_eq(d1, d2, lo, hi - 1);
        assert(log_recs(d1, (hi - 1) as u64) == log_recs(d2, (hi - 1) as u64));
    }
}

/// If the records of generations `lo .. h + 1` are `hr` from `b` on, those
/// of generation `h` are `hr` from `b` plus those before it.
proof fn lemma_cat_hr(d: DiskM, lo: u64, h: u64, hr: Seq<RecordV>, b: int)
    requires
        lo <= h,
        0 <= b,
        b + cat(d, lo, h + 1).len() <= hr.len(),
        cat(d, lo, h + 1) == hr.subrange(b, b + cat(d, lo, h + 1).len()),
    ensures
        forall|j: int|
            0 <= j < log_recs(d, h).len() ==> #[trigger] log_recs(d, h)[j] == hr[b + cat(d, lo, h as int).len()
                + j],
{
    let c0 = cat(d, lo, h as int);
    assert(cat(d, lo, h + 1) == c0 + log_recs(d, h));
    assert forall|j: int| 0 <= j < log_recs(d, h).len() implies #[trigger] log_recs(d, h)[j] == hr[b + c0.len()
        + j] by {
        assert(cat(d, lo, h + 1)[c0.len() + j] == log_recs(d, h)[j]);
    }
}

/// A log generation that survived with the payloads of records `w` and
/// marks `ms`, of which at least `n` durably, holds a prefix of `w` with at
/// least `n`.
proof fn lemma_gen_recs(c: DiskM, h: u64, w: Seq<RecordV>, ms: Seq<u64>, n: nat) -> (m: int)
    requires
        log_survives(c, h, enc_records(w), ms, n),
        forall|i: int| 0 <= i < w.len() ==> record_encodable(#[trigger] w[i]),
        pl_blocks(h, enc_records(w), ms).len() <= u64::MAX,
    ensures
        n <= m <= w.len(),
        log_recs(c, h) == w.take(m),
{
    let d = disk_blocks(c.files[FileId::Log(h)].data);
    let s = choose|s: nat| n <= s && #[trigger] pl_crash_ok(h, enc_records(w), ms, s, d);
    lemma_log_blocks_pl(h, w, ms);
    lemma_pl_crash_ok(h, w, ms, s, d);
    lemma_scan_crash(h, w, ms, s, d);
    let m = choose|m: int|
        #![trigger w.take(m)]
        s <= m <= w.len() && scan(h, d, 0, Seq::empty()) == (w.take(m), log_blocks(h, w.take(m), ms).len() as int);
    m
}

/// A log generation that survived with the payloads of records `w` and
/// marks `ms` is cut where its records stop.
proof fn lemma_gen_tail(c: DiskM, h: u64, w: Seq<RecordV>, ms: Seq<u64>, n: nat)
    requires
        log_survives(c, h, enc_records(w), ms, n),
        forall|i: int| 0 <= i < w.len() ==> record_encodable(#[trigger] w[i]),
        pl_blocks(h, enc_records(w), ms).len() <= u64::MAX,
    ensures
        log_tail_ok(c, h),
{
    let d = disk_blocks(c.files[FileId::Log(h)].data);
    let s = choose|s: nat| n <= s && #[trigger] pl_crash_ok(h, enc_records(w), ms, s, d);
    lemma_log_blocks_pl(h, w, ms);
    lemma_pl_crash_ok(h, w, ms, s, d);
    lemma_tail_crash(h, w, ms, s, d);
    reveal(blocks_tail_ok);
}

/// The writer's payloads of generation `g` encode the records of its
/// frames: `hr` from `below(f, g)` to `below(f, g + 1)`.
proof fn lemma_pays_w(t: Seq<Fact>, hr: Seq<RecordV>, g: u64)
    requires
        sorted_g(frs(t)),
        frs(t).len() <= hr.len(),
        forall|k: int| 0 <= k < frs(t).len() ==> (#[trigger] frs(t)[k]).2 == enc_record(hr[k]),
    ensures
        below(frs(t), g as int) <= below(frs(t), g + 1) <= frs(t).len(),
        pays(t, g) == enc_records(hr.subrange(below(frs(t), g as int) as int, below(frs(t), g + 1) as int)),
{
    let f = frs(t);
    lemma_pays_frs(t, g);
    lemma_gen_pays(f, g);
    let w = hr.subrange(below(f, g as int) as int, below(f, g + 1) as int);
    assert forall|i: int| 0 <= i < w.len() implies #[trigger] enc_records(w)[i] == pays(t, g)[i] by {
        assert(f[below(f, g as int) + i].2 == enc_record(hr[below(f, g as int) + i]));
    }
    assert(enc_records(w) =~= pays(t, g));
}

/// The records of generations `lo .. h` of crash image `c` are `hr` from
/// the frames below `lo` to those below `h`, while every generation from
/// `lo` before `h` survived with all its payloads durable.
proof fn lemma_logs_run(c: DiskM, g0: u64, e0: u64, wt: Seq<Fact>, hr: Seq<RecordV>, lo: u64, h: int)
    requires
        w_trace(g0, e0, wt),
        lo <= h <= cur_gen(g0, wt),
        frs(wt).len() <= hr.len(),
        forall|k: int| 0 <= k < frs(wt).len() ==> (#[trigger] frs(wt)[k]).2 == enc_record(hr[k]),
        forall|i: int| 0 <= i < hr.len() ==> record_encodable(#[trigger] hr[i]),
        forall|g: u64|
            lo <= g < cur_gen(g0, wt) ==> #[trigger] log_survives(c, g, pays(wt, g), marks(wt, g), pays(wt, g).len()),
    ensures
        below(frs(wt), lo as int) <= below(frs(wt), h) <= frs(wt).len(),
        cat(c, lo, h) == hr.subrange(below(frs(wt), lo as int) as int, below(frs(wt), h) as int),
    decreases h - lo,
{
    let f = frs(wt);
    lemma_below(f, h);
    lemma_below_mono(f, lo as int, h);
    if h > lo {
        let g = (h - 1) as u64;
        lemma_logs_run(c, g0, e0, wt, hr, lo, h - 1);
        lemma_pays_w(wt, hr, g);
        let w = hr.subrange(below(f, g as int) as int, below(f, g + 1) as int);
        assert forall|i: int| 0 <= i < w.len() implies record_encodable(#[trigger] w[i]) by {
            assert(w[i] == hr[below(f, g as int) + i]);
        }
        assert(pl_blocks(g, pays(wt, g), marks(wt, g)).len() <= u64::MAX);
        assert(log_survives(c, g, pays(wt, g), marks(wt, g), pays(wt, g).len()));
        let m = lemma_gen_recs(c, g, w, marks(wt, g), w.len());
        assert(w.take(m) =~= w);
        assert(cat(c, lo, h) == cat(c, lo, h - 1) + log_recs(c, g));
        assert(cat(c, lo, h) =~= hr.subrange(below(f, lo as int) as int, below(f, h) as int));
    } else {
        assert(cat(c, lo, h) =~= hr.subrange(below(f, lo as int) as int, below(f, h) as int));
    }
}

/// `lemma_logs` when `lo` is past the writer's current generation: the
/// generations from `lo` on hold no record.
proof fn lemma_logs_past(c: DiskM, d0: DiskM, g0: u64, e0: u64, wt: Seq<Fact>, hr: Seq<RecordV>, lo: u64) -> (t_gen: int)
    requires
        every(wt, wq(d0, g0, e0)),
        g0 <= lo,
        cur_gen(g0, wt) < lo,
        frs(wt).len() <= hr.len(),
        forall|g: u64| g >= lo && g > cur_gen(g0, wt) + 1 ==> !#[trigger] c.files.contains_key(FileId::Log(g)),
        cur_gen(g0, wt) < u64::MAX && cur_gen(g0, wt) + 1 >= lo && c.files.contains_key(
            FileId::Log((cur_gen(g0, wt) + 1) as u64),
        ) ==> log_recs(c, (cur_gen(g0, wt) + 1) as u64) == Seq::<RecordV>::empty(),
    ensures
        lo <= t_gen <= u64::MAX + 1,
        forall|g: u64| g >= lo ==> (#[trigger] c.files.contains_key(FileId::Log(g)) <==> g < t_gen),
        forall|h: int|
            lo <= h <= t_gen ==> below(frs(wt), lo as int) + (#[trigger] cat(c, lo, h)).len() <= frs(wt).len()
                && cat(c, lo, h) == hr.subrange(
                below(frs(wt), lo as int) as int,
                (below(frs(wt), lo as int) + cat(c, lo, h).len()) as int,
            ),
        nack(wt) <= below(frs(wt), lo as int) + cat(c, lo, t_gen).len(),
{
    let f = frs(wt);
    let cur = cur_gen(g0, wt);
    let b = below(f, lo as int);
    lemma_w_trace(d0, g0, e0, wt);
    lemma_below_eq(f, cur + 1, f.len() as int);
    assert forall|k: int| 0 <= k < f.len() implies (#[trigger] f[k].1 < lo <==> k < f.len()) by {}
    lemma_below_eq(f, lo as int, f.len() as int);
    let t_gen = if lo == cur + 1 && c.files.contains_key(FileId::Log(lo)) {
        lo + 1
    } else {
        lo as int
    };
    assert(cat(c, lo, lo as int) =~= Seq::<RecordV>::empty());
    if t_gen == lo + 1 {
        assert(cat(c, lo, lo + 1) == cat(c, lo, lo as int) + log_recs(c, lo));
        assert(cat(c, lo, lo + 1) =~= Seq::<RecordV>::empty());
    }
    assert forall|h: int| lo <= h <= t_gen implies b + (#[trigger] cat(c, lo, h)).len() <= f.len() && cat(
        c,
        lo,
        h,
    ) == hr.subrange(b as int, (b + cat(c, lo, h).len()) as int) by {
        assert(hr.subrange(b as int, b as int) =~= Seq::<RecordV>::empty());
    }
    t_gen
}

/// THE LOGS AFTER A CRASH. For a writer trace `wt` (from `g0` after
/// `e0`) whose frames encode records `hr`, and a crash image `c` in which
/// each generation from `lo` to the current one survived (with all its
/// payloads durable but in the current one, which has its acknowledged
/// ones), and none after it but perhaps an empty next one: the
/// generations from `lo` on are those before `t_gen`, and they hold the
/// records `hr` from the first frame of generation `lo` on, at least
/// through every epoch published or acknowledged.
proof fn lemma_logs(c: DiskM, d0: DiskM, g0: u64, e0: u64, wt: Seq<Fact>, hr: Seq<RecordV>, lo: u64) -> (t_gen: int)
    requires
        every(wt, wq(d0, g0, e0)),
        g0 <= lo,
        frs(wt).len() <= hr.len(),
        forall|k: int| 0 <= k < frs(wt).len() ==> (#[trigger] frs(wt)[k]).2 == enc_record(hr[k]),
        forall|i: int| 0 <= i < hr.len() ==> record_encodable(#[trigger] hr[i]),
        forall|g: u64|
            lo <= g <= cur_gen(g0, wt) ==> #[trigger] log_survives(c, g, pays(wt, g), marks(wt, g), acked_n(wt, g)),
        forall|g: u64|
            lo <= g < cur_gen(g0, wt) ==> #[trigger] log_survives(c, g, pays(wt, g), marks(wt, g), pays(wt, g).len()),
        forall|g: u64| g >= lo && g > cur_gen(g0, wt) + 1 ==> !#[trigger] c.files.contains_key(FileId::Log(g)),
        cur_gen(g0, wt) < u64::MAX && cur_gen(g0, wt) + 1 >= lo && c.files.contains_key(
            FileId::Log((cur_gen(g0, wt) + 1) as u64),
        ) ==> log_recs(c, (cur_gen(g0, wt) + 1) as u64) == Seq::<RecordV>::empty(),
    ensures
        lo <= t_gen <= u64::MAX + 1,
        forall|g: u64| g >= lo ==> (#[trigger] c.files.contains_key(FileId::Log(g)) <==> g < t_gen),
        forall|h: int|
            lo <= h <= t_gen ==> below(frs(wt), lo as int) + (#[trigger] cat(c, lo, h)).len() <= frs(wt).len()
                && cat(c, lo, h) == hr.subrange(
                below(frs(wt), lo as int) as int,
                (below(frs(wt), lo as int) + cat(c, lo, h).len()) as int,
            ),
        nack(wt) <= below(frs(wt), lo as int) + cat(c, lo, t_gen).len(),
{
    if lo <= cur_gen(g0, wt) {
        lemma_logs_cur(c, d0, g0, e0, wt, hr, lo)
    } else {
        lemma_logs_past(c, d0, g0, e0, wt, hr, lo)
    }
}

/// A run of `s` followed by a prefix of the next run is a longer run.
proof fn lemma_sub_take(s: Seq<RecordV>, a: int, b: int, e: int, m: int)
    requires
        0 <= a <= b <= e <= s.len(),
        0 <= m <= e - b,
    ensures
        s.subrange(a, b) + s.subrange(b, e).take(m) == s.subrange(a, b + m),
{
    assert(s.subrange(a, b) + s.subrange(b, e).take(m) =~= s.subrange(a, b + m));
}

/// Appending nothing changes nothing.
proof fn lemma_add_none(s: Seq<RecordV>)
    ensures
        s + Seq::<RecordV>::empty() == s,
{
    assert(s + Seq::<RecordV>::empty() =~= s);
}

/// `lemma_logs` when generation `lo` is at most the writer's current one.
proof fn lemma_logs_cur(c: DiskM, d0: DiskM, g0: u64, e0: u64, wt: Seq<Fact>, hr: Seq<RecordV>, lo: u64) -> (t_gen: int)
    requires
        lo <= cur_gen(g0, wt),
        every(wt, wq(d0, g0, e0)),
        g0 <= lo,
        frs(wt).len() <= hr.len(),
        forall|k: int| 0 <= k < frs(wt).len() ==> (#[trigger] frs(wt)[k]).2 == enc_record(hr[k]),
        forall|i: int| 0 <= i < hr.len() ==> record_encodable(#[trigger] hr[i]),
        forall|g: u64|
            lo <= g <= cur_gen(g0, wt) ==> #[trigger] log_survives(c, g, pays(wt, g), marks(wt, g), acked_n(wt, g)),
        forall|g: u64|
            lo <= g < cur_gen(g0, wt) ==> #[trigger] log_survives(c, g, pays(wt, g), marks(wt, g), pays(wt, g).len()),
        forall|g: u64| g >= lo && g > cur_gen(g0, wt) + 1 ==> !#[trigger] c.files.contains_key(FileId::Log(g)),
        cur_gen(g0, wt) < u64::MAX && cur_gen(g0, wt) + 1 >= lo && c.files.contains_key(
            FileId::Log((cur_gen(g0, wt) + 1) as u64),
        ) ==> log_recs(c, (cur_gen(g0, wt) + 1) as u64) == Seq::<RecordV>::empty(),
    ensures
        lo <= t_gen <= u64::MAX + 1,
        forall|g: u64| g >= lo ==> (#[trigger] c.files.contains_key(FileId::Log(g)) <==> g < t_gen),
        forall|h: int|
            lo <= h <= t_gen ==> below(frs(wt), lo as int) + (#[trigger] cat(c, lo, h)).len() <= frs(wt).len()
                && cat(c, lo, h) == hr.subrange(
                below(frs(wt), lo as int) as int,
                (below(frs(wt), lo as int) + cat(c, lo, h).len()) as int,
            ),
        nack(wt) <= below(frs(wt), lo as int) + cat(c, lo, t_gen).len(),
{
    let f = frs(wt);
    let cur = cur_gen(g0, wt);
    let b = below(f, lo as int);
    lemma_w_trace(d0, g0, e0, wt);
    lemma_below_eq(f, cur + 1, f.len() as int);
    lemma_logs_run(c, g0, e0, wt, hr, lo, cur as int);
    lemma_pays_w(wt, hr, cur);
    let w = hr.subrange(below(f, cur as int) as int, below(f, cur + 1) as int);
    assert forall|i: int| 0 <= i < w.len() implies record_encodable(#[trigger] w[i]) by {
        assert(w[i] == hr[below(f, cur as int) + i]);
    }
    assert(pl_blocks(cur, pays(wt, cur), marks(wt, cur)).len() <= u64::MAX);
    assert(log_survives(c, cur, pays(wt, cur), marks(wt, cur), acked_n(wt, cur)));
    let m = lemma_gen_recs(c, cur, w, marks(wt, cur), acked_n(wt, cur));
    let n1 = below(f, cur as int) + m;
    assert(cat(c, lo, cur + 1) == cat(c, lo, cur as int) + log_recs(c, cur));
    lemma_sub_take(hr, b as int, below(f, cur as int) as int, below(f, cur + 1) as int, m);
    let t_gen = if cur < u64::MAX && c.files.contains_key(FileId::Log((cur + 1) as u64)) {
        cur + 2
    } else {
        cur + 1
    };
    if t_gen == cur + 2 {
        assert(cat(c, lo, cur + 2) == cat(c, lo, cur + 1) + log_recs(c, (cur + 1) as u64));
        lemma_add_none(cat(c, lo, cur + 1));
    }
    assert forall|g: u64| g >= lo implies (#[trigger] c.files.contains_key(FileId::Log(g)) <==> g < t_gen) by {
        if g <= cur {
            assert(log_survives(c, g, pays(wt, g), marks(wt, g), acked_n(wt, g)));
        }
    }
    assert forall|h: int| lo <= h <= t_gen implies b + (#[trigger] cat(c, lo, h)).len() <= f.len() && cat(
        c,
        lo,
        h,
    ) == hr.subrange(b as int, (b + cat(c, lo, h).len()) as int) by {
        if h <= cur {
            lemma_logs_run(c, g0, e0, wt, hr, lo, h);
        }
    }
    t_gen
}

/// Above the writer's current generation `cur`, a crash image of the real
/// disk holds no log generation from `lo` on (`lo` at least the current
/// superblock's), but perhaps `cur + 1`, empty.
proof fn lemma_above(d0: DiskM, g0: u64, e0: u64, sb0: Superblock, it: Seq<(bool, Fact)>, c: DiskM, lo: u64)
    requires
        every(side(it, true), wq(d0, g0, e0)),
        every(side(it, false), cq(sb0, d0)),
        logs_fresh(d0, g0),
        ckpts_fresh(d0, sb0.ckpt_id),
        forall|h: u64| h >= sb0.log_gen ==> !#[trigger] d0.grave.contains_key(FileId::Log(h)),
        crash_disk(disk_of(d0, crate::compose::real(it)), c),
        lo >= cur_sb(sb0, side(it, false)).log_gen,
    ensures
        forall|g: u64|
            g >= lo && g > cur_gen(g0, side(it, true)) + 1 ==> !#[trigger] c.files.contains_key(FileId::Log(g)),
        cur_gen(g0, side(it, true)) < u64::MAX && cur_gen(g0, side(it, true)) + 1 >= lo && c.files.contains_key(
            FileId::Log((cur_gen(g0, side(it, true)) + 1) as u64),
        ) ==> log_recs(c, (cur_gen(g0, side(it, true)) + 1) as u64) == Seq::<RecordV>::empty(),
        cur_gen(g0, side(it, true)) < u64::MAX && cur_gen(g0, side(it, true)) + 1 >= lo && c.files.contains_key(
            FileId::Log((cur_gen(g0, side(it, true)) + 1) as u64),
        ) ==> log_tail_ok(c, (cur_gen(g0, side(it, true)) + 1) as u64),
{
    let wt = side(it, true);
    let rd = disk_of(d0, crate::compose::real(it));
    let wd = disk_of(d0, wt);
    let cur = cur_gen(g0, wt);
    crate::compose::lemma_lift(d0, g0, e0, sb0, it);
    lemma_no_grave(d0, g0, e0, sb0, it);
    lemma_w_fresh(d0, g0, e0, wt);
    assert forall|g: u64| g >= lo && g > cur + 1 implies !#[trigger] c.files.contains_key(FileId::Log(g)) by {
        assert(unborn(wd, FileId::Log(g)));
        assert(sim_file(rd, wd, FileId::Log(g)));
        assert(!rd.grave.contains_key(FileId::Log(g)));
    }
    if cur < u64::MAX && cur + 1 >= lo && c.files.contains_key(FileId::Log((cur + 1) as u64)) {
        let f = FileId::Log((cur + 1) as u64);
        assert(sim_file(rd, wd, f));
        assert(!rd.grave.contains_key(f));
        assert(rd.files.contains_key(f));
        lemma_crash_clean(f, rd.files[f], c.files[f].data);
        let bl = disk_blocks(c.files[f].data);
        assert(bl.len() == 0);
        assert forall|j: int| !#[trigger] grp((cur + 1) as u64, bl, 0, j) by {}
        assert(scan((cur + 1) as u64, bl, 0, Seq::empty()).1 == 0);
        reveal(blocks_tail_ok);
    }
}

/// Each log generation of crash image `c` from `lo` before `t_gen` is cut
/// where its records stop: those through the writer's current generation
/// survived as wal's crash model allows, and the one after it is empty.
proof fn lemma_logs_tail(c: DiskM, d0: DiskM, g0: u64, e0: u64, wt: Seq<Fact>, hr: Seq<RecordV>, lo: u64, t_gen: int)
    requires
        every(wt, wq(d0, g0, e0)),
        frs(wt).len() <= hr.len(),
        forall|k: int| 0 <= k < frs(wt).len() ==> (#[trigger] frs(wt)[k]).2 == enc_record(hr[k]),
        forall|i: int| 0 <= i < hr.len() ==> record_encodable(#[trigger] hr[i]),
        forall|g: u64|
            lo <= g <= cur_gen(g0, wt) ==> #[trigger] log_survives(c, g, pays(wt, g), marks(wt, g), acked_n(wt, g)),
        forall|g: u64| g >= lo ==> (#[trigger] c.files.contains_key(FileId::Log(g)) <==> g < t_gen),
        forall|g: u64| g >= lo && g > cur_gen(g0, wt) + 1 ==> !#[trigger] c.files.contains_key(FileId::Log(g)),
        cur_gen(g0, wt) < u64::MAX && cur_gen(g0, wt) + 1 >= lo && c.files.contains_key(
            FileId::Log((cur_gen(g0, wt) + 1) as u64),
        ) ==> log_tail_ok(c, (cur_gen(g0, wt) + 1) as u64),
    ensures
        forall|h: u64| lo <= h < t_gen ==> #[trigger] log_tail_ok(c, h),
{
    let f = frs(wt);
    let cur = cur_gen(g0, wt);
    lemma_w_trace(d0, g0, e0, wt);
    assert forall|h: u64| lo <= h < t_gen implies #[trigger] log_tail_ok(c, h) by {
        assert(c.files.contains_key(FileId::Log(h)));
        if h <= cur {
            lemma_pays_w(wt, hr, h);
            let w = hr.subrange(below(f, h as int) as int, below(f, h + 1) as int);
            assert forall|i: int| 0 <= i < w.len() implies record_encodable(#[trigger] w[i]) by {
                assert(w[i] == hr[below(f, h as int) + i]);
            }
            assert(pl_blocks(h, pays(wt, h), marks(wt, h)).len() <= u64::MAX);
            assert(log_survives(c, h, pays(wt, h), marks(wt, h), acked_n(wt, h)));
            lemma_gen_tail(c, h, w, marks(wt, h), acked_n(wt, h));
        }
    }
}

// ------------------------------------------------------------- one recovery

/// File `f` of `d` is present and durable, with no write pending.
pub open spec fn settled(d: DiskM, f: FileId) -> bool {
    &&& d.files.contains_key(f)
    &&& d.files[f].durable == d.files[f].data
    &&& d.files[f].pending.len() == 0
}

/// What a recovery trace `t` from any disk `a` keeps: the listing names
/// every file of `a`; the checkpoint and each log generation replayed stay
/// as they were read, settled; what was handed out is their records, with
/// epochs contiguous from the checkpoint's.
pub open spec fn tinv(a: DiskM, t: Seq<Fact>) -> bool {
    let d = disk_of(a, t);
    let s = rs(t);
    let sb = s.picked->Some_0;
    let lo = sb.log_gen;
    let ck = FileId::Ckpt(sb.ckpt_id);
    &&& (s.listed is Some ==> forall|f: FileId| #[trigger]
        a.files.contains_key(f) ==> s.listed->Some_0.contains(f))
    &&& (s.picked is Some ==> s.listed is Some)
    &&& (s.picked is None ==> !s.ckpt && got(t) == Seq::<RecordV>::empty())
    &&& (s.picked is Some ==> {
        &&& lo <= s.next
        &&& (s.ckpt ==> sb.ckpt_id != 0 && settled(d, ck) && ck_ok(sb, d.files[ck].data))
        &&& (!s.ckpt && sb.ckpt_id != 0 ==> s.next == lo)
        &&& (forall|h: u64| lo <= h < s.next ==> #[trigger] settled(d, FileId::Log(h)))
        &&& (forall|h: u64| lo <= h < s.next ==> #[trigger] log_tail_ok(d, h))
        &&& (forall|h: u64, j: int|
            lo <= h < s.next && 0 <= j < log_recs(d, h).len() ==> (#[trigger] log_recs(d, h)[j]).0 == start_ep(sb)
                + cat(d, lo, h as int).len() + 1 + j)
        &&& got(t) == (if s.ckpt {
            ck_recs(d, sb)
        } else {
            Seq::empty()
        }) + cat(d, lo, s.next as int)
        &&& s.ep == start_ep(sb) + cat(d, lo, s.next as int).len()
    })
}

/// The invariant of a recovery trace from any disk.
proof fn lemma_tinv(a: DiskM, t: Seq<Fact>)
    requires
        every(t, rq(a)),
        every(t, tq(a)),
    ensures
        tinv(a, t),
    decreases t.len(),
{
    if t.len() == 0 {
        return;
    }
    let t1 = t.drop_last();
    let x = t.last();
    assert(t1.push(x) =~= t);
    lemma_every_pop(t1, x, rq(a));
    lemma_every_pop(t1, x, tq(a));
    lemma_tinv(a, t1);
    match x {
        Fact::Done(io, r) => lemma_tinv_done(a, t1, io, r),
        Fact::Replay(f, recs) => lemma_tinv_replay(a, t1, f, recs),
        _ => lemma_tinv_other(a, t1, x),
    }
}

/// `tinv` across a completion: a file recovery read stays as it was.
proof fn lemma_tinv_done(a: DiskM, t1: Seq<Fact>, io: IoV, r: ResV)
    requires
        every(t1, rq(a)),
        rec_ok(a, t1, Fact::Done(io, r)),
        truthful(disk_of(a, t1), Fact::Done(io, r)),
        tinv(a, t1),
    ensures
        tinv(a, t1.push(Fact::Done(io, r))),
{
    let x = Fact::Done(io, r);
    let t = t1.push(x);
    assert(t.drop_last() =~= t1);
    let d1 = disk_of(a, t1);
    let s1 = rs(t1);
    let d = disk_of(a, t);
    let s = rs(t);
    let sb = s.picked->Some_0;
    let lo = sb.log_gen;
    let ck = FileId::Ckpt(sb.ckpt_id);
    assert(s == rs_step(s1, x));
    assert(d == io_effect(d1, io, r));
    assert(got(t) == got(t1));
    let t2 = t1.drop_last();
    assert(t2.push(Fact::Issue(io)) =~= t1);
    lemma_every_pop(t2, Fact::Issue(io), rq(a));
    assert(rec_ok(a, t2, Fact::Issue(io)));
    assert(disk_of(a, t2) == d1);
    assert(rs(t2) == s1);
    if io is List && r is Names {
        assert(t2.len() == 0);
        assert(d1 == a);
    }
    if s.picked is Some {
        assert(s1.picked == s.picked);
        assert forall|f: FileId|
            #[trigger] settled(d1, f) && (f == ck && s.ckpt || (f matches FileId::Log(h) && lo <= h < s.next)) implies untouched(
            d1,
            d,
            f,
        ) by {
            assert(named(sb, f));
            lemma_untouched_done(d1, d1, io, r, f);
        }
        assert forall|h: u64| lo <= h < s.next implies #[trigger] log_recs(d, h) == log_recs(d1, h) by {
            assert(settled(d1, FileId::Log(h)));
            assert(untouched(d1, d, FileId::Log(h)));
        }
        lemma_cat_eq(d, d1, lo, s.next as int);
        if s.ckpt {
            assert(untouched(d1, d, ck));
        }
        assert forall|h: u64| lo <= h < s.next implies #[trigger] settled(d, FileId::Log(h)) by {
            assert(settled(d1, FileId::Log(h)));
            assert(untouched(d1, d, FileId::Log(h)));
        }
        assert forall|h: u64| lo <= h < s.next implies #[trigger] log_tail_ok(d, h) by {
            assert(settled(d1, FileId::Log(h)));
            assert(untouched(d1, d, FileId::Log(h)));
            assert(log_tail_ok(d1, h));
        }
        assert forall|h: u64, j: int|
            lo <= h < s.next && 0 <= j < log_recs(d, h).len() implies (#[trigger] log_recs(d, h)[j]).0 == start_ep(sb)
            + cat(d, lo, h as int).len() + 1 + j by {
            lemma_cat_eq(d, d1, lo, h as int);
            assert(log_recs(d1, h)[j].0 == start_ep(sb) + cat(d1, lo, h as int).len() + 1 + j);
        }
    }
}

/// `tinv` across a replay: what recovery hands out is the file's records.
proof fn lemma_tinv_replay(a: DiskM, t1: Seq<Fact>, f: FileId, recs: Seq<RecordV>)
    requires
        rec_ok(a, t1, Fact::Replay(f, recs)),
        tinv(a, t1),
    ensures
        tinv(a, t1.push(Fact::Replay(f, recs))),
{
    if let FileId::Log(g) = f {
        lemma_tinv_log(a, t1, g, recs);
        return;
    }
    let x = Fact::Replay(f, recs);
    let t = t1.push(x);
    assert(t.drop_last() =~= t1);
    let d = disk_of(a, t);
    let s = rs(t);
    let sb = s.picked->Some_0;
    let lo = sb.log_gen;
    assert(s == rs_step(rs(t1), x));
    assert(d == disk_of(a, t1));
    assert(got(t) == got(t1) + recs);
    if f is Ckpt {
        assert(recs == ck_recs(d, sb));
        assert(cat(d, lo, lo as int) == Seq::<RecordV>::empty());
        assert(got(t) =~= ck_recs(d, sb) + cat(d, lo, s.next as int));
    }
}

/// `tinv` across the replay of log generation `g`.
proof fn lemma_tinv_log(a: DiskM, t1: Seq<Fact>, g: u64, recs: Seq<RecordV>)
    requires
        rec_ok(a, t1, Fact::Replay(FileId::Log(g), recs)),
        tinv(a, t1),
    ensures
        tinv(a, t1.push(Fact::Replay(FileId::Log(g), recs))),
{
    let lg = FileId::Log(g);
    let x = Fact::Replay(lg, recs);
    let t = t1.push(x);
    assert(t.drop_last() =~= t1);
    let d1 = disk_of(a, t1);
    let s1 = rs(t1);
    let d = disk_of(a, t);
    let s = rs(t);
    let sb = s.picked->Some_0;
    let lo = sb.log_gen;
    assert(s == rs_step(s1, x));
    assert(d == d1);
    assert(got(t) == got(t1) + recs);
    let n = choose|n: u64| #[trigger] recovered_from(g, d1.files[lg].durable, recs, n);
    assert(recs == log_recs(d, g));
    assert(cat(d, lo, g + 1) == cat(d, lo, g as int) + log_recs(d, g));
    let pre = if s1.ckpt {
        ck_recs(d, sb)
    } else {
        Seq::empty()
    };
    assert(got(t) =~= pre + cat(d, lo, s.next as int));
    if recs.len() > 0 {
        assert(recs[recs.len() - 1].0 == s1.ep + 1 + (recs.len() - 1));
    }
    assert(log_tail_ok(d1, g));
    assert forall|h: u64| lo <= h < s.next implies #[trigger] log_tail_ok(d, h) by {
        if h < g {
            assert(log_tail_ok(d1, h));
        }
    }
}

/// `tinv` across any other step: the disk and the records handed out stay.
proof fn lemma_tinv_other(a: DiskM, t1: Seq<Fact>, x: Fact)
    requires
        !(x is Done),
        !(x is Replay),
        rec_ok(a, t1, x),
        tinv(a, t1),
    ensures
        tinv(a, t1.push(x)),
{
    let t = t1.push(x);
    assert(t.drop_last() =~= t1);
    let d = disk_of(a, t);
    let s = rs(t);
    let lo = s.picked->Some_0.log_gen;
    assert(s == rs_step(rs(t1), x));
    assert(d == disk_of(a, t1));
    assert(got(t) == got(t1));
    if x is Picked {
        assert(cat(d, lo, lo as int) == Seq::<RecordV>::empty());
        assert(got(t) =~= Seq::<RecordV>::empty() + cat(d, lo, lo as int));
    }
}

// ------------------------------------------------------------- durability

/// A crash run: recovery `t1` from disk `a` recovered to the start of
/// engine `en`; `en` ran, the payloads it was submitted encoding records
/// `hr`, each checkpoint it requested with an image that agrees with the
/// request (`imgs_ok`); `it` interleaves its machines' completions, as in
/// `Engine::lemma_lift`; `c` is a crash image of the real disk after `it`.
pub open spec fn crash_run(
    a: DiskM,
    t1: Seq<Fact>,
    en: Engine,
    hr: Seq<RecordV>,
    it: Seq<(bool, Fact)>,
    rw: ResV,
    rc: ResV,
    c: DiskM,
) -> bool {
    let w = en.writer();
    let ck = en.checkpointer();
    let d0 = disk_of(a, t1);
    &&& every(t1, rq(a))
    &&& every(t1, tq(a))
    &&& t1.len() > 0
    &&& t1.last() == Fact::Recovered(ck.sb0(), w.g0(), w.e0())
    &&& w.d0() == d0
    &&& ck.d0() == d0
    &&& en.inv()
    &&& pays_rec(w.e0(), subs(en.committer().trace()), hr)
    &&& imgs_ok(ck.trace())
    &&& side(it, true).is_prefix_of(with_owed(w.trace(), w.owed(), rw))
    &&& side(it, false).is_prefix_of(with_owed(ck.trace(), ck.owed(), rc))
    &&& crash_disk(disk_of(d0, crate::compose::real(it)), c)
}

/// What a crash run starts from: the first recovery's state, a fresh
/// start for the engine, the machines' traces, and the writer's frames
/// carrying `hr` in epoch order.
proof fn lemma_setup(
    a: DiskM,
    t1: Seq<Fact>,
    en: Engine,
    hr: Seq<RecordV>,
    it: Seq<(bool, Fact)>,
    rw: ResV,
    rc: ResV,
    c: DiskM,
)
    requires
        crash_run(a, t1, en, hr, it, rw, rc, c),
    ensures
        ({
            let w = en.writer();
            let sb0 = en.checkpointer().sb0();
            let d0 = disk_of(a, t1);
            let s = rs(t1);
            let f = frs(side(it, true));
            &&& tinv(a, t1)
            &&& s.picked == Some(sb0)
            &&& s.next == w.g0()
            &&& s.ep == w.e0()
            &&& (sb0.ckpt_id != 0 ==> s.ckpt)
            &&& d0.dnames == d0.files.dom()
            &&& d0.grave == Map::<FileId, Seq<u8>>::empty()
            &&& en.fresh_start()
            &&& every(side(it, true), wq(d0, w.g0(), w.e0()))
            &&& every(side(it, false), cq(sb0, d0))
            &&& lifted(d0, sb0, it)
            &&& en.committer().e0() == w.e0()
            &&& en.committer().g0() == w.g0()
            &&& hr.len() == subs(en.committer().trace()).len()
            &&& f.len() <= hr.len()
            &&& f.is_prefix_of(co_frs(en.committer().trace()))
            &&& forall|k: int| 0 <= k < f.len() ==> (#[trigger] f[k]).2 == enc_record(hr[k]) && f[k].0 == w.e0() + k + 1
            &&& forall|i: int| 0 <= i < hr.len() ==> record_encodable(#[trigger] hr[i]) && hr[i].0 == w.e0() + i + 1
        }),
{
    let w = en.writer();
    let ck = en.checkpointer();
    let co = en.committer();
    let d0 = disk_of(a, t1);
    let t0 = t1.drop_last();
    let x = t1.last();
    assert(t0.push(x) =~= t1);
    lemma_every_pop(t0, x, rq(a));
    lemma_tinv(a, t1);
    assert(rs(t1) == rs_step(rs(t0), x));
    assert(disk_of(a, t1) == disk_of(a, t0));
    assert(rec_ok(a, t0, x));
    lemma_clean_fresh(a, d0, rs(t1), ck.sb0(), w.g0());
    en.lemma_safe();
    en.lemma_lift(it, rw, rc);
    let wt = side(it, true);
    let f = frs(wt);
    let wf = frs(w.trace());
    lemma_frs_prefix(wt, with_owed(w.trace(), w.owed(), rw));
    lemma_frs_owed(w.trace(), w.owed(), rw);
    lemma_pre_trans(f, wf, co_frs(co.trace()));
    assert forall|k: int| 0 <= k < f.len() implies (#[trigger] f[k]).2 == enc_record(hr[k]) && f[k].0 == w.e0() + k
        + 1 by {
        assert(f[k] == wf.subrange(0, f.len() as int)[k]);
        assert(f.len() <= wf.len());
        assert(wf.len() <= subs(co.trace()).len());
        assert(wf[k].0 == w.e0() + k + 1);
        assert(wf[k].2 == subs(co.trace())[k]);
        assert(subs(co.trace())[k] == enc_record(hr[k]));
    }
}

/// The log generations from `lo` below the writer's first, which the
/// first recovery replayed, survive a crash as they were.
proof fn lemma_first_logs(d0: DiskM, g0: u64, e0: u64, sb0: Superblock, it: Seq<(bool, Fact)>, c: DiskM, lo: u64)
    requires
        every(side(it, true), wq(d0, g0, e0)),
        lifted(d0, sb0, it),
        forall|h: u64| lo <= h < g0 ==> #[trigger] settled(d0, FileId::Log(h)),
        d0.dnames == d0.files.dom(),
        crash_disk(disk_of(d0, crate::compose::real(it)), c),
        lo >= cur_sb(sb0, side(it, false)).log_gen,
    ensures
        forall|h: u64| lo <= h < g0 ==> #[trigger] c.files.contains_key(FileId::Log(h)),
        forall|h: u64| lo <= h < g0 ==> #[trigger] log_recs(c, h) == log_recs(d0, h),
        forall|h: u64| lo <= h < g0 ==> #[trigger] log_tail_ok(c, h) == log_tail_ok(d0, h),
{
    let rd = disk_of(d0, crate::compose::real(it));
    let wd = disk_of(d0, side(it, true));
    assert forall|h: u64| lo <= h < g0 implies #[trigger] c.files.contains_key(FileId::Log(h)) && log_recs(c, h)
        == log_recs(d0, h) && log_tail_ok(c, h) == log_tail_ok(d0, h) by {
        let lf = FileId::Log(h);
        assert(settled(d0, lf));
        assert(d0.files.dom().contains(lf));
        lemma_w_below(d0, g0, e0, side(it, true), h);
        assert(sim_file(rd, wd, lf));
        assert(c.files.contains_key(lf));
        lemma_crash_clean(lf, rd.files[lf], c.files[lf].data);
        assert(disk_blocks(c.files[lf].data) == disk_blocks(d0.files[lf].data));
        assert(log_recs(c, h) == log_recs(d0, h));
    }
    assert forall|h: u64| lo <= h < g0 implies #[trigger] log_recs(c, h) == log_recs(d0, h) by {
        assert(c.files.contains_key(FileId::Log(h)));
    }
    assert forall|h: u64| lo <= h < g0 implies #[trigger] log_tail_ok(c, h) == log_tail_ok(d0, h) by {
        assert(c.files.contains_key(FileId::Log(h)));
    }
}

/// The epochs of the plan disk of `lemma_plan_a`: those of the logs below
/// `g0` as the first recovery read them, then those of `hr` after `e0`.
proof fn lemma_epochs_a(c: DiskM, d0: DiskM, sb0: Superblock, g0: u64, e0: u64, hr: Seq<RecordV>, t_gen: int)
    requires
        sb0.log_gen <= g0 <= t_gen <= u64::MAX + 1,
        forall|h: u64| sb0.log_gen <= h < g0 ==> #[trigger] log_recs(c, h) == log_recs(d0, h),
        forall|h: u64, j: int|
            sb0.log_gen <= h < g0 && 0 <= j < log_recs(d0, h).len() ==> (#[trigger] log_recs(d0, h)[j]).0
                == start_ep(sb0) + cat(d0, sb0.log_gen, h as int).len() + 1 + j,
        e0 == start_ep(sb0) + cat(d0, sb0.log_gen, g0 as int).len(),
        forall|h: int|
            g0 <= h <= t_gen ==> (#[trigger] cat(c, g0, h)).len() <= hr.len() && cat(c, g0, h) == hr.subrange(
                0,
                cat(c, g0, h).len() as int,
            ),
        forall|i: int| 0 <= i < hr.len() ==> (#[trigger] hr[i]).0 == e0 + i + 1,
    ensures
        forall|h: u64, j: int|
            sb0.log_gen <= h < t_gen && 0 <= j < log_recs(c, h).len() ==> (#[trigger] log_recs(c, h)[j]).0
                == start_ep(sb0) + cat(c, sb0.log_gen, h as int).len() + 1 + j,
{
    let lo = sb0.log_gen;
    lemma_cat_eq(c, d0, lo, g0 as int);
    assert forall|h: u64, j: int|
        lo <= h < t_gen && 0 <= j < log_recs(c, h).len() implies (#[trigger] log_recs(c, h)[j]).0 == start_ep(sb0)
        + cat(c, lo, h as int).len() + 1 + j by {
        if h < g0 {
            assert(log_recs(c, h) == log_recs(d0, h));
            lemma_cat_eq(c, d0, lo, h as int);
        } else {
            lemma_cat_split(c, lo, g0, h as int);
            assert(cat(c, g0, h + 1) == hr.subrange(0, cat(c, g0, h + 1).len() as int));
            lemma_cat_hr(c, g0, h, hr, 0);
            assert(log_recs(c, h)[j] == hr[cat(c, g0, h as int).len() + j]);
        }
    }
}

/// THE CRASH PLAN, START SUPERBLOCK. If the manifest of the crash image
/// still names the start superblock, whose checkpoint survived, recovery
/// restarts from a plan disk (`plan_ok`) that holds what the first
/// recovery handed out, then `hr` from the start through every epoch
/// published or acknowledged.
proof fn lemma_plan_a(
    a: DiskM,
    t1: Seq<Fact>,
    en: Engine,
    hr: Seq<RecordV>,
    it: Seq<(bool, Fact)>,
    rw: ResV,
    rc: ResV,
    c: DiskM,
) -> (t_gen: int)
    requires
        crash_run(a, t1, en, hr, it, rw, rc, c),
        c.files.contains_key(FileId::Manifest),
        names_sb(c.files[FileId::Manifest].data, en.checkpointer().sb0()),
        ckpt_survives(
            c,
            en.checkpointer().sb0(),
            disk_of(a, t1).files[FileId::Ckpt(en.checkpointer().sb0().ckpt_id)].durable,
        ),
        en.checkpointer().sb0().log_gen >= cur_sb(en.checkpointer().sb0(), side(it, false)).log_gen,
    ensures
        ({
            let sb0 = en.checkpointer().sb0();
            let e0 = en.writer().e0();
            let e = start_ep(sb0) + cat(c, sb0.log_gen, t_gen).len();
            &&& plan_ok(c, sb0, t_gen)
            &&& e0 <= e <= e0 + hr.len()
            &&& ck_recs(c, sb0) + cat(c, sb0.log_gen, t_gen) == got(t1) + hr.take(e - e0)
            &&& nack(side(it, true)) <= e - e0
        }),
{
    // Nothing here looks inside a block; unfolding block_valid in the scans
    // of the checkpoint and the logs cost two thirds of this proof.
    hide(clank_wal::block_valid);
    let w = en.writer();
    let ck = en.checkpointer();
    let d0 = disk_of(a, t1);
    let g0 = w.g0();
    let e0 = w.e0();
    let sb0 = ck.sb0();
    let lo = sb0.log_gen;
    let s = rs(t1);
    let wt = side(it, true);
    let f = frs(wt);
    let ckf = FileId::Ckpt(sb0.ckpt_id);
    lemma_setup(a, t1, en, hr, it, rw, rc, c);
    en.lemma_crash(it, rw, rc, c);
    lemma_above(d0, g0, e0, sb0, it, c, g0);
    lemma_w_trace(d0, g0, e0, wt);
    let t_gen = lemma_logs(c, d0, g0, e0, wt, hr, g0);
    assert forall|k: int| 0 <= k < f.len() implies (#[trigger] f[k].1 < g0 <==> k < 0) by {}
    lemma_below_eq(f, g0 as int, 0);
    assert(below(f, g0 as int) == 0);
    lemma_first_logs(d0, g0, e0, sb0, it, c, lo);
    lemma_cat_eq(c, d0, lo, g0 as int);
    // The cuts.
    lemma_logs_tail(c, d0, g0, e0, wt, hr, g0, t_gen);
    assert forall|h: u64| lo <= h < t_gen implies #[trigger] log_tail_ok(c, h) by {
        if h < g0 {
            assert(log_tail_ok(d0, h));
        }
    }
    // The checkpoint.
    if sb0.ckpt_id != 0 {
        assert(settled(d0, ckf));
        lemma_crash_clean(ckf, FileM { data: d0.files[ckf].data, durable: d0.files[ckf].data, pending: Seq::empty() }, c.files[ckf].data);
        assert(ck_recs(c, sb0) == ck_recs(d0, sb0));
    }
    let n = cat(c, g0, t_gen).len();
    lemma_cat_split(c, lo, g0, t_gen);
    assert(cat(c, g0, t_gen) == hr.subrange(0, n as int));
    assert forall|h: u64| h >= lo implies (#[trigger] c.files.contains_key(FileId::Log(h)) <==> h < t_gen) by {}
    assert forall|h: int| g0 <= h <= t_gen implies (#[trigger] cat(c, g0, h)).len() <= hr.len() && cat(c, g0, h)
        == hr.subrange(0, cat(c, g0, h).len() as int) by {
        assert(below(f, g0 as int) + cat(c, g0, h).len() <= f.len());
    }
    lemma_epochs_a(c, d0, sb0, g0, e0, hr, t_gen);
    let pre = if sb0.ckpt_id != 0 {
        ck_recs(d0, sb0)
    } else {
        Seq::empty()
    };
    assert(got(t1) == pre + cat(d0, lo, g0 as int));
    assert(ck_recs(c, sb0) == pre);
    assert(ck_recs(c, sb0) + cat(c, lo, t_gen) =~= got(t1) + hr.take(n as int));
    t_gen
}

/// THE CRASH PLAN, CHECKPOINT REQUEST. If the manifest of the crash image
/// names the superblock `s` of checkpoint request `i`, whose checkpoint
/// survived, recovery restarts from a plan disk (`plan_ok`) that holds the
/// request's image, then `hr` from its epoch through every epoch published
/// or acknowledged.
proof fn lemma_plan_b(
    a: DiskM,
    t1: Seq<Fact>,
    en: Engine,
    hr: Seq<RecordV>,
    it: Seq<(bool, Fact)>,
    rw: ResV,
    rc: ResV,
    c: DiskM,
    s: Superblock,
    i: int,
) -> (t_gen: int)
    requires
        crash_run(a, t1, en, hr, it, rw, rc, c),
        c.files.contains_key(FileId::Manifest),
        names_sb(c.files[FileId::Manifest].data, s),
        from_req(en.checkpointer().trace(), i, s),
        ckpt_survives(c, s, en.checkpointer().trace()[i]->Request_3),
        s.log_gen >= cur_sb(en.checkpointer().sb0(), side(it, false)).log_gen,
    ensures
        ({
            let e0 = en.writer().e0();
            let b = s.ckpt_epoch;
            let e = start_ep(s) + cat(c, s.log_gen, t_gen).len();
            &&& plan_ok(c, s, t_gen)
            &&& e0 <= b <= e <= e0 + hr.len()
            &&& ck_recs(c, s) + cat(c, s.log_gen, t_gen) == scan(
                s.ckpt_id,
                disk_blocks(en.checkpointer().trace()[i]->Request_3),
                0,
                Seq::empty(),
            ).0 + hr.subrange(b - e0, e - e0)
            &&& nack(side(it, true)) <= e - e0
        }),
{
    let w = en.writer();
    let ck = en.checkpointer();
    let co = en.committer();
    let ct = ck.trace();
    let d0 = disk_of(a, t1);
    let g0 = w.g0();
    let e0 = w.e0();
    let sb0 = ck.sb0();
    let lo = s.log_gen;
    let b = s.ckpt_epoch;
    let wt = side(it, true);
    let f = frs(wt);
    let ckf = FileId::Ckpt(s.ckpt_id);
    let img = ct[i]->Request_3;
    lemma_setup(a, t1, en, hr, it, rw, rc, c);
    en.lemma_crash(it, rw, rc, c);
    en.lemma_gc();
    assert(ct[i] is Request);
    assert(s.ckpt_id != 0 && g0 < lo && e0 <= b <= e0 + hr.len());
    assert(cut_ok(co.trace(), lo, b));
    lemma_above(d0, g0, e0, sb0, it, c, lo);
    lemma_w_trace(d0, g0, e0, wt);
    let t_gen = lemma_logs(c, d0, g0, e0, wt, hr, lo);
    lemma_logs_tail(c, d0, g0, e0, wt, hr, lo, t_gen);
    lemma_fr_cut(co.trace(), lo, b);
    assert forall|k: int| 0 <= k < f.len() implies (#[trigger] f[k].1 < lo <==> k < b - e0) by {
        assert(f[k] == co_frs(co.trace()).subrange(0, f.len() as int)[k]);
    }
    lemma_below_eq(f, lo as int, b - e0);
    let bb = below(f, lo as int);
    assert(bb <= b - e0);
    // The checkpoint.
    assert(img_ok(s.ckpt_id, b, s.ckpt_blocks, img));
    lemma_crash_clean(ckf, FileM { data: img, durable: img, pending: Seq::empty() }, c.files[ckf].data);
    assert(ck_recs(c, s) == scan(s.ckpt_id, disk_blocks(img), 0, Seq::empty()).0);
    assert forall|h: u64, j: int|
        lo <= h < t_gen && 0 <= j < log_recs(c, h).len() implies (#[trigger] log_recs(c, h)[j]).0 == start_ep(s)
        + cat(c, lo, h as int).len() + 1 + j by {
        assert(cat(c, lo, h + 1) == cat(c, lo, h as int) + log_recs(c, h));
        assert(bb + cat(c, lo, h + 1).len() <= f.len());
        lemma_cat_hr(c, lo, h, hr, bb as int);
        assert(log_recs(c, h)[j] == hr[bb + cat(c, lo, h as int).len() + j]);
    }
    let n = cat(c, lo, t_gen).len();
    if n > 0 {
        assert(bb == b - e0);
    } else {
        assert(cat(c, lo, t_gen) =~= hr.subrange(b - e0, b - e0));
    }
    t_gen
}

/// THE DURABILITY THEOREM (Theorem 1, to the records replayed). Recovery
/// `t1` from any disk `a` recovered to the start of engine `en`; `en` ran,
/// the payloads it was submitted carrying records `hr` (`Engine::recs`,
/// `Payload`) and each checkpoint it requested carrying an image that
/// agrees with the request (`CkptImage`); the power failed after the
/// completions `it` (as in `Engine::lemma_lift`), leaving crash image `c`
/// (`crash_disk`); recovery `t2` runs on `c` with truthful results. Then
/// `t2` fails only for a reason the disk does not cause (`env_fail`), and
/// if it recovers, to epoch `e`, every epoch `en` published or
/// acknowledged is at most `e`, and `t2` handed out for replay what `t1`
/// did, then `hr` through `e`; or the image of a checkpoint `en`
/// requested, then `hr` from its epoch through `e`.
pub proof fn theorem_durable(
    a: DiskM,
    t1: Seq<Fact>,
    en: Engine,
    it: Seq<(bool, Fact)>,
    rw: ResV,
    rc: ResV,
    c: DiskM,
    t2: Seq<Fact>,
)
    requires
        every(t1, rq(a)),
        every(t1, tq(a)),
        t1.len() > 0,
        t1.last() == Fact::Recovered(en.checkpointer().sb0(), en.writer().g0(), en.writer().e0()),
        en.writer().d0() == disk_of(a, t1),
        en.checkpointer().d0() == disk_of(a, t1),
        en.inv(),
        side(it, true).is_prefix_of(with_owed(en.writer().trace(), en.writer().owed(), rw)),
        side(it, false).is_prefix_of(with_owed(en.checkpointer().trace(), en.checkpointer().owed(), rc)),
        crash_disk(disk_of(disk_of(a, t1), crate::compose::real(it)), c),
        every(t2, rq(c)),
        every(t2, tq(c)),
    ensures
        forall|why: RFail| #[trigger] why_ok(c, t2, why) ==> env_fail(why),
        t2.len() > 0 ==> (t2.last() matches Fact::Recovered(p, _, e) ==> {
            let e0 = en.writer().e0();
            let ct = en.checkpointer().trace();
            let hr = en.recs();
            &&& e0 <= e <= e0 + hr.len()
            &&& forall|k: int| 0 <= k < side(it, true).len() ==> ack_le(#[trigger] side(it, true)[k], e as int)
            &&& {
                ||| p == en.checkpointer().sb0() && got(t2) == got(t1) + hr.take(e - e0)
                ||| exists|i: int|
                    #[trigger] from_req(ct, i, p) && e0 <= p.ckpt_epoch <= e && got(t2) == scan(
                        p.ckpt_id,
                        disk_blocks(ct[i]->Request_3),
                        0,
                        Seq::empty(),
                    ).0 + hr.subrange(p.ckpt_epoch - e0, e - e0)
            }
        }),
{
    let w = en.writer();
    let ck = en.checkpointer();
    let d0 = disk_of(a, t1);
    let sb0 = ck.sb0();
    let e0 = w.e0();
    let ct = ck.trace();
    let wt = side(it, true);
    let mf = FileId::Manifest;
    let hr = en.recs();
    en.lemma_safe();
    lemma_imgs_ok(sb0, d0, ct);
    assert(crash_run(a, t1, en, hr, it, rw, rc, c));
    lemma_setup(a, t1, en, hr, it, rw, rc, c);
    en.lemma_crash_ck(it, rw, rc, c);
    lemma_w_trace(d0, w.g0(), e0, wt);
    let m = c.files[mf].data;
    let s = choose|s: Superblock| #[trigger] names_sb(m, s);
    let img0 = d0.files[FileId::Ckpt(sb0.ckpt_id)].durable;
    if s == sb0 && ckpt_survives(c, s, img0) {
        let t_gen = lemma_plan_a(a, t1, en, hr, it, rw, rc, c);
        theorem_restart(c, s, t_gen, t2);
        if t2.len() > 0 {
            if let Fact::Recovered(p, g, e) = t2.last() {
                assert forall|k: int| 0 <= k < wt.len() implies ack_le(#[trigger] wt[k], e as int) by {
                    assert(ack_le(wt[k], e0 + nack(wt)));
                }
            }
        }
    } else {
        let i = choose|i: int| #[trigger] from_req(ct, i, s) && ckpt_survives(c, s, ct[i]->Request_3);
        let t_gen = lemma_plan_b(a, t1, en, hr, it, rw, rc, c, s, i);
        theorem_restart(c, s, t_gen, t2);
        if t2.len() > 0 {
            if let Fact::Recovered(p, g, e) = t2.last() {
                assert(from_req(ct, i, p));
                assert forall|k: int| 0 <= k < wt.len() implies ack_le(#[trigger] wt[k], e as int) by {
                    assert(ack_le(wt[k], e0 + nack(wt)));
                }
            }
        }
    }
}

} // verus!
