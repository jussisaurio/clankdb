//! The log writer and the checkpointer on one disk.
//!
//! Each machine is proven against its own ghost disk (`disk_of` of its
//! trace from its start disk). On the real disk both act. This module
//! proves that their IO commands touch disjoint files, so each keeps the
//! other's start condition and the files the other depends on:
//!
//! * the checkpointer never touches a log generation its current
//!   superblock names (`lemma_ckpt_io`), so it keeps `writer_start` and
//!   `log_durable` for each of them (`lemma_ckpt_keeps_writer`); the
//!   engine keeps the writer's generation among them (`Engine::aligned`);
//! * the log writer touches only log generations (`lemma_writer_io`), so
//!   it keeps `ckpt_start`, `mf_names` and `ckpt_ready`
//!   (`lemma_writer_keeps_ckpt`).
//!
//! And it gives the simulation step for lifting a machine's ghost disk to
//! the real one (`sim_file`): another machine's command on another file
//! keeps the relation (`lemma_sim_other`), and the machine's own command,
//! applied to both, keeps it unless it (re)makes a file whose durable
//! name differs between them and that is not fresh (`lemma_sim_own`).
//!
//! THE LIFT (`lemma_lift`): over a history that interleaves the two
//! machines' facts (`side`, `real`), by induction, the real disk simulates
//! the writer's ghost disk on every log generation the checkpoint names
//! and the checkpointer's on the manifest and every checkpoint (`lifted`).
//! A machine only (re)makes a file that is fresh on its ghost disk
//! (`lemma_w_fresh`, `lemma_c_fresh`), given a start disk with no newer
//! log generation or checkpoint (`logs_fresh`, `ckpts_fresh`).
use vstd::prelude::*;
// Used only by proofs, which rustc builds erase: import them only when
// Verus keeps the ghost code.
#[cfg(verus_keep_ghost)]
use {crate::ckpt::*, crate::model::*, crate::writer::*, clank_wal::*};

verus! {

/// File `f` of disk `b` is that of disk `a`: present on both or neither,
/// the same contents, and a durable name stays durable.
pub open spec fn same_file(a: DiskM, b: DiskM, f: FileId) -> bool {
    &&& b.files.contains_key(f) == a.files.contains_key(f)
    &&& a.files.contains_key(f) ==> b.files[f] == a.files[f]
    &&& a.files.contains_key(f) && a.dnames.contains(f) ==> b.dnames.contains(f)
}

/// The checkpointer's IO never touches a log generation that its current
/// superblock names.
pub proof fn lemma_ckpt_io(sb0: Superblock, d0: DiskM, t: Seq<Fact>, io: IoV, h: u64)
    requires
        ckpt_ok(sb0, d0, t, Fact::Issue(io)),
        h >= cur_sb(sb0, t).log_gen,
    ensures
        io_file(io) != Some(FileId::Log(h)),
{
}

/// The log writer's IO touches only log generations.
pub proof fn lemma_writer_io(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>, io: IoV, f: FileId)
    requires
        writer_ok(d0, g0, e0, t, Fact::Issue(io)),
        !(f is Log),
    ensures
        io_file(io) != Some(f),
{
}

/// THE COMPOSITION THEOREM, checkpointer side: an IO command the
/// checkpointer may issue (with trace `t`) keeps, on any disk `d`, every
/// log generation `h` that its current superblock names, and with it the
/// writer's start condition and the durability of the writer's frames.
pub proof fn lemma_ckpt_keeps_writer(
    sb0: Superblock,
    d0: DiskM,
    t: Seq<Fact>,
    io: IoV,
    r: ResV,
    d: DiskM,
    h: u64,
    wt: Seq<Fact>,
)
    requires
        ckpt_ok(sb0, d0, t, Fact::Issue(io)),
        h >= cur_sb(sb0, t).log_gen,
    ensures
        same_file(d, io_effect(d, io, r), FileId::Log(h)),
        writer_start(d, h) ==> writer_start(io_effect(d, io, r), h),
        log_durable(d, wt, h) ==> log_durable(io_effect(d, io, r), wt, h),
{
    lemma_ckpt_io(sb0, d0, t, io, h);
    lemma_keep(d, io, r, FileId::Log(h));
}

/// THE COMPOSITION THEOREM, writer side: an IO command the log writer may
/// issue (with trace `t`) keeps, on any disk `d`, the manifest and every
/// checkpoint file, and with them the checkpointer's start condition for
/// any superblock `s`, a durable manifest naming `s`, and a durable
/// checkpoint for any request `q`.
pub proof fn lemma_writer_keeps_ckpt(
    d0: DiskM,
    g0: u64,
    e0: u64,
    t: Seq<Fact>,
    io: IoV,
    r: ResV,
    d: DiskM,
    s: Superblock,
    q: ReqV,
    i: u64,
)
    requires
        writer_ok(d0, g0, e0, t, Fact::Issue(io)),
    ensures
        same_file(d, io_effect(d, io, r), FileId::Manifest),
        same_file(d, io_effect(d, io, r), FileId::Ckpt(i)),
        ckpt_start(d, s) ==> ckpt_start(io_effect(d, io, r), s),
        mf_names(d, s) ==> mf_names(io_effect(d, io, r), s),
        ckpt_ready(d, q) ==> ckpt_ready(io_effect(d, io, r), q),
{
    lemma_writer_io(d0, g0, e0, t, io, FileId::Manifest);
    lemma_writer_io(d0, g0, e0, t, io, FileId::Ckpt(i));
    lemma_writer_io(d0, g0, e0, t, io, FileId::Ckpt(q.id));
    lemma_keep(d, io, r, FileId::Manifest);
    lemma_keep(d, io, r, FileId::Ckpt(i));
    lemma_keep(d, io, r, FileId::Ckpt(q.id));
}

// ------------------------------------------------------------- simulation

/// The real disk `rd` simulates a machine's ghost disk `gd` on file `f`: the same
/// entry (or none on both), and durably named on `rd` whenever it is on
/// `gd`.
pub open spec fn sim_file(rd: DiskM, gd: DiskM, f: FileId) -> bool {
    &&& rd.files.contains_key(f) == gd.files.contains_key(f)
    &&& gd.files.contains_key(f) ==> rd.files[f] == gd.files[f]
    &&& gd.files.contains_key(f) && gd.dnames.contains(f) ==> rd.dnames.contains(f)
}

/// Another machine's command on another file keeps the simulation.
pub proof fn lemma_sim_other(rd: DiskM, gd: DiskM, io: IoV, r: ResV, f: FileId)
    requires
        sim_file(rd, gd, f),
        io_file(io) != Some(f),
    ensures
        sim_file(io_effect(rd, io, r), gd, f),
{
    lemma_keep(rd, io, r, f);
}

/// Command `io` (re)makes file `f` from its directory entry: it creates
/// `f`, or opens or reads `f` while `f` is absent.
pub open spec fn adds(d: DiskM, io: IoV, f: FileId) -> bool {
    ||| io == IoV::Create(f)
    ||| !d.files.contains_key(f) && (io == IoV::Open(f) || io == IoV::Read(f))
}

/// (Re)making `f` on `d` gives the same file whatever `f`'s durable name:
/// `f` is unborn, or present and durably empty.
pub open spec fn fresh_for(d: DiskM, f: FileId) -> bool {
    ||| unborn(d, f)
    ||| d.files.contains_key(f) && d.files[f].durable.len() == 0
}

/// The machine's own command, applied to both disks, keeps the simulation,
/// unless it (re)makes `f` while `f`'s durable name differs between them
/// and `f` is not fresh.
pub proof fn lemma_sim_own(rd: DiskM, gd: DiskM, io: IoV, r: ResV, f: FileId)
    requires
        sim_file(rd, gd, f),
        adds(gd, io, f) ==> rd.dnames.contains(f) == gd.dnames.contains(f) || fresh_for(gd, f),
    ensures
        sim_file(io_effect(rd, io, r), io_effect(gd, io, r), f),
{
    let rd2 = io_effect(rd, io, r);
    let gd2 = io_effect(gd, io, r);
    if r is Err {
        assert(sim_file(rd2, gd2, f));
    } else if io_file(io) != Some(f) {
        lemma_keep(rd, io, r, f);
        lemma_keep(gd, io, r, f);
        if !(io is SyncDir) {
            assert(gd2.dnames == gd.dnames);
        }
        assert(sim_file(rd2, gd2, f));
    } else {
        match io {
            IoV::Open(_) => {
                assert(sim_file(rd2, gd2, f));
            },
            IoV::Read(_) => {
                assert(sim_file(rd2, gd2, f));
            },
            IoV::Create(_) => {
                if gd.files.contains_key(f) {
                    assert(rd.files[f] == gd.files[f]);
                }
                assert(rd2.files[f].durable == gd2.files[f].durable);
                assert(sim_file(rd2, gd2, f));
            },
            IoV::WriteAt(_, _, _) => {
                assert(sim_file(rd2, gd2, f));
            },
            IoV::Sync(_) => {
                assert(sim_file(rd2, gd2, f));
            },
            IoV::Remove(_) => {
                assert(!rd2.files.contains_key(f));
                assert(!gd2.files.contains_key(f));
                assert(sim_file(rd2, gd2, f));
            },
            _ => {},
        }
    }
}

// ------------------------------------------------------------- freshness

/// `every` of a longer trace holds for the shorter one and its next fact.
pub proof fn lemma_every_pop(t: Seq<Fact>, x: Fact, q: spec_fn(Seq<Fact>, Fact) -> bool)
    requires
        every(t.push(x), q),
    ensures
        every(t, q),
        q(t, x),
{
    let t2 = t.push(x);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] q(t.take(i), t[i]) by {
        assert(t2.take(i) =~= t.take(i));
        assert(q(t2.take(i), t2[i]));
    }
    assert(t2.take(t.len() as int) =~= t);
    assert(q(t2.take(t.len() as int), t2[t.len() as int]));
}

/// What the log writer may still create while it writes generation `g`:
/// no generation above the next was made, and the next is unborn or
/// present and empty, also durably, with no write pending.
pub open spec fn w_fresh(d: DiskM, g: u64) -> bool {
    &&& forall|h: u64| h > g + 1 ==> #[trigger] unborn(d, FileId::Log(h))
    &&& g < u64::MAX ==> {
        let f = FileId::Log((g + 1) as u64);
        ||| unborn(d, f)
        ||| d.files.contains_key(f) && d.files[f].data.len() == 0 && d.files[f].durable.len() == 0
            && d.files[f].pending.len() == 0
    }
}

/// The writer keeps `w_fresh` on its ghost disk.
pub proof fn lemma_w_fresh(d0: DiskM, g0: u64, e0: u64, t: Seq<Fact>)
    requires
        every(t, wq(d0, g0, e0)),
        logs_fresh(d0, g0),
    ensures
        w_fresh(disk_of(d0, t), cur_gen(g0, t)),
    decreases t.len(),
{
    if t.len() > 0 {
        let t1 = t.drop_last();
        let x = t.last();
        assert(t1.push(x) =~= t);
        lemma_every_pop(t1, x, wq(d0, g0, e0));
        lemma_w_fresh(d0, g0, e0, t1);
        let d1 = disk_of(d0, t1);
        let g = cur_gen(g0, t1);
        match x {
            Fact::Done(io, r) => {
                let d = io_effect(d1, io, r);
                assert forall|h: u64| h > g + 1 implies #[trigger] unborn(d, FileId::Log(h)) by {
                    assert(unborn(d1, FileId::Log(h)));
                    lemma_unborn_keep(d1, io, r, FileId::Log(h));
                }
                if g < u64::MAX {
                    let f = FileId::Log((g + 1) as u64);
                    if io_file(io) != Some(f) {
                        lemma_keep(d1, io, r, f);
                    }
                }
            },
            Fact::Rotated(g2) => {
                assert forall|h: u64| h > g2 + 1 implies #[trigger] unborn(d1, FileId::Log(h)) by {
                    assert(h > g + 1);
                }
                if g2 < u64::MAX {
                    assert(unborn(d1, FileId::Log((g2 + 1) as u64)));
                }
            },
            _ => {},
        }
    }
}

/// The checkpointer's command `io`, issued while `m` is the newest id and
/// `cur` the current superblock, on disk `d`: no open or read; a creation
/// only of checkpoint `m`, while unborn; never on a log generation `cur`
/// names.
pub open spec fn c_issue(d: DiskM, m: u64, cur: Superblock, io: IoV) -> bool {
    &&& !(io is Open) && !(io is Read)
    &&& io is Create ==> io->Create_0 == FileId::Ckpt(m) && unborn(d, FileId::Ckpt(m))
    &&& match io_file(io) {
        Some(FileId::Log(h)) => h < cur.log_gen,
        _ => true,
    }
}

/// What the checkpointer may still create: no checkpoint above the newest
/// id was made; the newest request is that id, for log generations from
/// at least the current superblock's; immediately after a reservation or
/// an upfront request its file is unborn; and right after an issue, the issued command is `c_issue`.
pub open spec fn ck_fresh(sb0: Superblock, d0: DiskM, t: Seq<Fact>) -> bool {
    let d = disk_of(d0, t);
    let m = max_id(sb0, t);
    let cur = cur_sb(sb0, t);
    &&& ckpts_fresh(d, m)
    &&& last_req(t) is Some ==> last_req(t)->Some_0.id == m && last_req(t)->Some_0.log_gen >= cur.log_gen
    &&& t.len() > 0 && (t.last() is BeginImage ||
        (t.last() is Request && max_id(sb0, t.drop_last()) < m)) ==> unborn(d, FileId::Ckpt(m))
    &&& t.len() > 0 && t.last() is Issue ==> c_issue(d, m, cur, t.last()->Issue_0)
}

/// The checkpointer keeps `ck_fresh` on its ghost disk.
pub proof fn lemma_c_fresh(sb0: Superblock, d0: DiskM, t: Seq<Fact>)
    requires
        every(t, cq(sb0, d0)),
        ckpts_fresh(d0, sb0.ckpt_id),
    ensures
        ck_fresh(sb0, d0, t),
    decreases t.len(),
{
    if t.len() > 0 {
        let t1 = t.drop_last();
        let x = t.last();
        assert(t1.push(x) =~= t);
        lemma_every_pop(t1, x, cq(sb0, d0));
        lemma_c_fresh(sb0, d0, t1);
        let d1 = disk_of(d0, t1);
        let m = max_id(sb0, t1);
        match x {
            Fact::Issue(io) => {
                if io is Create {
                    assert(unborn(d1, FileId::Ckpt(m)));
                }
                assert(c_issue(d1, m, cur_sb(sb0, t1), io));
            },
            Fact::BeginImage(id) | Fact::Request(id, _, _, _, _) => {
                assert forall|j: u64| j > id implies #[trigger] unborn(d1, FileId::Ckpt(j)) by {
                    assert(j > m);
                }
                if id > m { assert(unborn(d1, FileId::Ckpt(id))); }
                assert(ck_fresh(sb0, d0, t));
            },
            Fact::Done(io, r) => {
                let d = io_effect(d1, io, r);
                assert(c_issue(d1, m, cur_sb(sb0, t1), io));
                assert forall|j: u64| j > m implies #[trigger] unborn(d, FileId::Ckpt(j)) by {
                    assert(unborn(d1, FileId::Ckpt(j)));
                    lemma_unborn_keep(d1, io, r, FileId::Ckpt(j));
                }
            },
            _ => {},
        }
    }
}

// ------------------------------------------------------------- the lift

/// The facts of lane `b` in the interleaved history `it` (`true`: the log
/// writer, `false`: the checkpointer).
pub open spec fn side(it: Seq<(bool, Fact)>, b: bool) -> Seq<Fact>
    decreases it.len(),
{
    if it.len() == 0 {
        Seq::empty()
    } else {
        let s = side(it.drop_last(), b);
        if it.last().0 == b {
            s.push(it.last().1)
        } else {
            s
        }
    }
}

/// The facts of both lanes, in the order of the history.
pub open spec fn real(it: Seq<(bool, Fact)>) -> Seq<Fact>
    decreases it.len(),
{
    if it.len() == 0 {
        Seq::empty()
    } else {
        real(it.drop_last()).push(it.last().1)
    }
}

/// THE LIFT. The real disk (the effect of both lanes' completions, in
/// history order, from `d0`) simulates the log writer's ghost disk on
/// every log generation the checkpointer's current superblock names, and
/// the checkpointer's ghost disk on the manifest and every checkpoint.
pub open spec fn lifted(d0: DiskM, sb0: Superblock, it: Seq<(bool, Fact)>) -> bool {
    let rd = disk_of(d0, real(it));
    let wd = disk_of(d0, side(it, true));
    let ct = side(it, false);
    let cd = disk_of(d0, ct);
    &&& forall|h: u64| h >= cur_sb(sb0, ct).log_gen ==> #[trigger] sim_file(rd, wd, FileId::Log(h))
    &&& sim_file(rd, cd, FileId::Manifest)
    &&& forall|i: u64| #[trigger] sim_file(rd, cd, FileId::Ckpt(i))
}

/// THE LIFT THEOREM: by induction over the interleaved history, for a
/// writer (from `d0`, generation `g0`, epoch `e0`) and a checkpointer
/// (from `d0`, superblock `sb0`) that each keep their safety predicate,
/// started on a disk with no log generation above `g0` and no checkpoint
/// above `sb0`'s.
pub proof fn lemma_lift(d0: DiskM, g0: u64, e0: u64, sb0: Superblock, it: Seq<(bool, Fact)>)
    requires
        every(side(it, true), wq(d0, g0, e0)),
        every(side(it, false), cq(sb0, d0)),
        logs_fresh(d0, g0),
        ckpts_fresh(d0, sb0.ckpt_id),
    ensures
        lifted(d0, sb0, it),
    decreases it.len(),
{
    if it.len() > 0 {
        let it1 = it.drop_last();
        let (b, x) = it.last();
        let wt1 = side(it1, true);
        let ct1 = side(it1, false);
        if b {
            lemma_every_pop(wt1, x, wq(d0, g0, e0));
        } else {
            lemma_every_pop(ct1, x, cq(sb0, d0));
        }
        lemma_lift(d0, g0, e0, sb0, it1);
        lemma_disk_push(d0, real(it1), x);
        let rd1 = disk_of(d0, real(it1));
        let wd1 = disk_of(d0, wt1);
        let cd1 = disk_of(d0, ct1);
        let lg = cur_sb(sb0, ct1).log_gen;
        if b {
            lemma_disk_push(d0, wt1, x);
            if let Fact::Done(io, r) = x {
                let g = cur_gen(g0, wt1);
                lemma_w_fresh(d0, g0, e0, wt1);
                assert(w_io(g, io));
                let rd = io_effect(rd1, io, r);
                let wd = io_effect(wd1, io, r);
                assert forall|h: u64| h >= lg implies #[trigger] sim_file(rd, wd, FileId::Log(h)) by {
                    assert(sim_file(rd1, wd1, FileId::Log(h)));
                    lemma_sim_own(rd1, wd1, io, r, FileId::Log(h));
                }
                lemma_sim_other(rd1, cd1, io, r, FileId::Manifest);
                assert forall|i: u64| #[trigger] sim_file(rd, cd1, FileId::Ckpt(i)) by {
                    assert(sim_file(rd1, cd1, FileId::Ckpt(i)));
                    lemma_sim_other(rd1, cd1, io, r, FileId::Ckpt(i));
                }
            }
        } else {
            lemma_disk_push(d0, ct1, x);
            lemma_c_fresh(sb0, d0, ct1);
            let m = max_id(sb0, ct1);
            let ct = ct1.push(x);
            assert(ct.drop_last() =~= ct1);
            match x {
                Fact::Done(io, r) => {
                    assert(c_issue(cd1, m, cur_sb(sb0, ct1), io));
                    let rd = io_effect(rd1, io, r);
                    let cd = io_effect(cd1, io, r);
                    assert forall|h: u64| h >= lg implies #[trigger] sim_file(rd, wd1, FileId::Log(h)) by {
                        assert(sim_file(rd1, wd1, FileId::Log(h)));
                        lemma_sim_other(rd1, wd1, io, r, FileId::Log(h));
                    }
                    lemma_sim_own(rd1, cd1, io, r, FileId::Manifest);
                    assert forall|i: u64| #[trigger] sim_file(rd, cd, FileId::Ckpt(i)) by {
                        assert(sim_file(rd1, cd1, FileId::Ckpt(i)));
                        lemma_sim_own(rd1, cd1, io, r, FileId::Ckpt(i));
                    }
                },
                Fact::Switched(s) => {
                    assert forall|h: u64| h >= s.log_gen implies #[trigger] sim_file(rd1, wd1, FileId::Log(h)) by {
                        assert(h >= lg);
                    }
                },
                _ => {},
            }
        }
    }
}

/// No log generation the checkpointer's current superblock names is in the
/// real disk's grave: only the checkpointer removes a log generation, and
/// only one below that superblock's.
pub proof fn lemma_no_grave(d0: DiskM, g0: u64, e0: u64, sb0: Superblock, it: Seq<(bool, Fact)>)
    requires
        every(side(it, true), wq(d0, g0, e0)),
        every(side(it, false), cq(sb0, d0)),
        ckpts_fresh(d0, sb0.ckpt_id),
        forall|h: u64| h >= sb0.log_gen ==> !#[trigger] d0.grave.contains_key(FileId::Log(h)),
    ensures
        forall|h: u64|
            h >= cur_sb(sb0, side(it, false)).log_gen ==> !#[trigger] disk_of(d0, real(it)).grave.contains_key(
                FileId::Log(h),
            ),
    decreases it.len(),
{
    if it.len() > 0 {
        let it1 = it.drop_last();
        let (b, x) = it.last();
        let wt1 = side(it1, true);
        let ct1 = side(it1, false);
        if b {
            lemma_every_pop(wt1, x, wq(d0, g0, e0));
        } else {
            lemma_every_pop(ct1, x, cq(sb0, d0));
        }
        lemma_no_grave(d0, g0, e0, sb0, it1);
        lemma_disk_push(d0, real(it1), x);
        let rd1 = disk_of(d0, real(it1));
        let lg = cur_sb(sb0, ct1).log_gen;
        if b {
            if let Fact::Done(io, r) = x {
                assert(w_io(cur_gen(g0, wt1), io));
            }
        } else {
            lemma_c_fresh(sb0, d0, ct1);
            let ct = ct1.push(x);
            assert(ct.drop_last() =~= ct1);
            match x {
                Fact::Done(io, r) => {
                    assert(c_issue(disk_of(d0, ct1), max_id(sb0, ct1), cur_sb(sb0, ct1), io));
                },
                Fact::Switched(s) => {
                    assert forall|h: u64| h >= s.log_gen implies !#[trigger] rd1.grave.contains_key(
                        FileId::Log(h),
                    ) by {
                        assert(h >= lg);
                    }
                },
                _ => {},
            }
        }
    }
}

/// Trace `t`, then the completion (result `r`) of command `o`, if any: a
/// command the driver ran and has not reported yet.
pub open spec fn with_owed(t: Seq<Fact>, o: Option<IoV>, r: ResV) -> Seq<Fact> {
    match o {
        Some(io) => t.push(Fact::Done(io, r)),
        None => t,
    }
}

/// A predicate that holds at every point of a trace holds at every point
/// of its prefix.
pub proof fn lemma_every_prefix(s: Seq<Fact>, t: Seq<Fact>, q: spec_fn(Seq<Fact>, Fact) -> bool)
    requires
        every(t, q),
        s.is_prefix_of(t),
    ensures
        every(s, q),
{
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] q(s.take(i), s[i]) by {
        assert(s.take(i) =~= t.take(i));
        assert(s[i] == t.subrange(0, s.len() as int)[i]);
        assert(q(t.take(i), t[i]));
    }
}

/// THE CHECKPOINT CRASH LIFT. The checkpointer keeps its safety
/// properties over trace `t`, from a start disk `d0` recovery left with no
/// checkpoint above `sb0`'s; the real disk `rd` simulates its ghost disk
/// on the manifest and every checkpoint, and crashes to `c`. Then `c` keeps
/// the manifest, which names a superblock; each superblock it names has
/// log generations from at least the current one's, and is `sb0` or that
/// of a request of `t`, with its checkpoint surviving with exactly the
/// start checkpoint or the request's image (`ckpt_survives`).
pub proof fn lemma_ck_lift(sb0: Superblock, d0: DiskM, t: Seq<Fact>, rd: DiskM, c: DiskM)
    requires
        ck_start(d0, sb0),
        ckpts_fresh(d0, sb0.ckpt_id),
        every(t, cq(sb0, d0)),
        sim_file(rd, disk_of(d0, t), FileId::Manifest),
        forall|i: u64| #[trigger] sim_file(rd, disk_of(d0, t), FileId::Ckpt(i)),
        crash_disk(rd, c),
    ensures
        ({
            let img0 = d0.files[FileId::Ckpt(sb0.ckpt_id)].durable;
            let m = c.files[FileId::Manifest].data;
            &&& c.files.contains_key(FileId::Manifest)
            &&& exists|s: Superblock| #[trigger] names_sb(m, s)
            &&& forall|s: Superblock| #[trigger]
                names_sb(m, s) ==> s.log_gen >= cur_sb(sb0, t).log_gen && {
                    ||| s == sb0 && ckpt_survives(c, s, img0)
                    ||| exists|i: int| #[trigger] from_req(t, i, s) && ckpt_survives(c, s, t[i]->Request_3)
                }
        }),
{
    lemma_ck_crash(sb0, d0, t);
    let cd = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let mf = FileId::Manifest;
    let img0 = d0.files[FileId::Ckpt(sb0.ckpt_id)].durable;
    assert(c.files.contains_key(mf));
    assert(crash_file(mf, cd.files[mf], c.files[mf].data));
    lemma_mf_crash(cd.files[mf], cur, c.files[mf].data);
    assert forall|s: Superblock| #[trigger] names_sb(c.files[mf].data, s) implies s.log_gen >= cur.log_gen
        && {
        ||| s == sb0 && ckpt_survives(c, s, img0)
        ||| exists|i: int| #[trigger] from_req(t, i, s) && ckpt_survives(c, s, t[i]->Request_3)
    } by {
        assert(sim_file(rd, cd, FileId::Ckpt(s.ckpt_id)));
        if s == cur && cur == sb0 && ck_clean(cd, cur, img0) {
            assert(ck_clean(rd, s, img0));
            lemma_ckpt_crash(rd, c, s, img0);
        } else {
            if s != cur {
                assert(staged(cd, t, cur, s));
            }
            let i = choose|i: int| #[trigger] from_req(t, i, s) && ck_clean(cd, s, t[i]->Request_3);
            assert(ck_clean(rd, s, t[i]->Request_3));
            lemma_ckpt_crash(rd, c, s, t[i]->Request_3);
        }
    }
}

} // verus!
