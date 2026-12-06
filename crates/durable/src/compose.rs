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
//! name differs between them (`lemma_sim_own`).
// Used only by proofs, which rustc builds erase.
use vstd::prelude::*;
#[allow(unused_imports)]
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

/// The machine's own command, applied to both disks, keeps the simulation,
/// unless it (re)makes `f` while `f`'s durable name differs between them.
pub proof fn lemma_sim_own(rd: DiskM, gd: DiskM, io: IoV, r: ResV, f: FileId)
    requires
        sim_file(rd, gd, f),
        adds(gd, io, f) ==> rd.dnames.contains(f) == gd.dnames.contains(f),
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

} // verus!
