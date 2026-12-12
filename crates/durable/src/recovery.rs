//! Recovery: manifest choice, checkpoint and log replay, a fresh log
//! generation, garbage collection.
//!
//! One command at a time; the first failure ends recovery (`Fail`):
//! 1. `List` the directory once. Everything below uses this listing. Then
//!    `SyncDir`: a name a crashed process left without a directory sync
//!    becomes durable before recovery relies on it or creates a name of its
//!    own (else a crash could keep the new name and lose the old one).
//! 2. `MANIFEST` listed: `Open`, `Read`, choose the superblock (`pick`:
//!    the valid slot with the higher sequence number; a slot only counts
//!    if the sequence number selects it), `Sync`. Absent or naming no
//!    superblock, and no log or checkpoint file listed: a fresh database:
//!    `Create`, one `WriteAt` of both slots (slot 1: superblock seq 1),
//!    `Sync`, `SyncDir`. Otherwise `Fail(NoSuperblock)`.
//! 3. The superblock names a checkpoint: `Open` (failure: `CkptMissing`),
//!    `Read`, `recover`; the block count must match the superblock and
//!    every record must carry the checkpoint epoch; `Sync`; `Replay`.
//! 4. Log generations from `log_gen` on, while listed: `Open`, `Read`,
//!    `recover`; epochs must continue contiguously; `Sync`; `Replay`.
//! 5. No later generation may be listed (`StrayLog`). The next generation
//!    is created: `Create`, `Sync`, `SyncDir`. Recovery never appends to a
//!    generation it found.
//! 6. Every listed file the superblock does not name is removed, then
//!    `SyncDir`. Before the first removal, recovery writes the superblock
//!    with the sequence number one lower (`prev_sb`) into the other slot,
//!    then `Sync`: both slots then name the same files, so no slot that a
//!    read took for bad can name a removed file when it reads well again
//!    (a sequence number of 0 has no lower one, and then the other slot
//!    holds no valid superblock). Given truthful results (`tq`), no log
//!    generation above the new one and no checkpoint above the
//!    superblock's is left, as an entry or a durable name (`clean`,
//!    `finish`).
//! 7. `Done(sb, gen, epoch)`; `finish` hands out the log writer (on the new
//!    generation) and the checkpointer (on the superblock).
//!
//! The streaming driver stages records privately before sync. The buffered
//! driver applies `Replay(file, records)` in order and calls `step`.
use crate::ckpt::*;
use crate::log_stream::LogStream;
use crate::model::*;
use crate::stream::CheckpointStream;
use crate::writer::*;
use clank_wal::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

broadcast use lemma_dones_push;

pub enum RFail {
    Io,
    /// The manifest is missing or holds no valid superblock, but log or
    /// checkpoint files exist.
    NoSuperblock,
    /// The checkpoint the superblock names cannot be opened.
    CkptMissing,
    /// The checkpoint has `.0` valid blocks; the superblock says `.1`.
    CkptBlocks(u64, u64),
    /// A checkpoint record carries an epoch other than the checkpoint's.
    CkptEpoch,
    /// Epoch `.0` found where `.1` was expected.
    EpochGap(u64, u64),
    /// Log generation `.0` exists past the first missing generation.
    StrayLog(u64),
    /// The records of log generation `.0` stop at block `.1`, but its valid
    /// block `.2` was written when `.3` blocks were synced, more than `.1`:
    /// a synced record is damaged, not a torn tail.
    LogCut(u64, u64, u64, u64),
    Overflow,
    /// An event out of protocol (a driver bug).
    Protocol,
}

pub enum RCmd {
    Io(Io),
    /// Apply these records of this file in order, then call `next`.
    Replay(FileId, Vec<EpochRecord>),
    /// Recovered: superblock, new log generation, epoch.
    Done(Superblock, u64, u64),
    Fail(RFail),
}

pub enum RPhase {
    Start,
    List,
    LSyncDir,
    MfOpen,
    MfRead,
    MfSync,
    FCreate,
    FWrite,
    FSync,
    FSyncDir,
    CkOpen,
    CkRead,
    CkSync,
    /// Records handed out; waiting for `next`.
    Apply,
    LogOpen,
    LogRead,
    LogSync,
    NewCreate,
    NewSync,
    NewSyncDir,
    /// The new generation is ready; garbage collection is next.
    Gc,
    /// `prev_sb` into the other manifest slot, then its sync: before the
    /// first removal.
    SbWrite,
    SbSync,
    Remove,
    GcSync,
    Done,
    Failed,
}

// ------------------------------------------------------------- trace fold

/// What recovery learned and did, folded over its trace.
pub struct RS {
    /// The listing (canonical files) and whether other `log.*`/`ckpt.*`
    /// names exist.
    pub listed: Option<Seq<FileId>>,
    pub other: bool,
    /// The directory was synced after the listing.
    pub dsync: bool,
    /// The superblock recovery works from.
    pub picked: Option<Superblock>,
    /// The checkpoint was replayed.
    pub ckpt: bool,
    /// The next log generation to replay.
    pub next: u64,
    /// The epoch of the state replayed so far.
    pub ep: u64,
}

/// The epoch of the state a superblock's checkpoint holds.
pub open spec fn start_ep(sb: Superblock) -> u64 {
    if sb.ckpt_id == 0 {
        0
    } else {
        sb.ckpt_epoch
    }
}

pub open spec fn rs_step(p: RS, x: Fact) -> RS {
    match x {
        Fact::Done(IoV::List, ResV::Names(n, o)) => RS { listed: Some(n), other: o, ..p },
        Fact::Done(IoV::SyncDir, ResV::Ok) => RS { dsync: p.listed is Some, ..p },
        Fact::Picked(sb) => RS { picked: Some(sb), next: sb.log_gen, ep: start_ep(sb), ..p },
        Fact::Replay(FileId::Ckpt(_), _) => RS { ckpt: true, ..p },
        Fact::Replay(FileId::Log(g), recs) => RS {
            next: (g + 1) as u64,
            ep: if recs.len() > 0 {
                recs.last().0
            } else {
                p.ep
            },
            ..p
        },
        _ => p,
    }
}

pub open spec fn rs(t: Seq<Fact>) -> RS
    decreases t.len(),
{
    if t.len() == 0 {
        RS { listed: None, other: false, dsync: false, picked: None, ckpt: false, next: 0, ep: 0 }
    } else {
        rs_step(rs(t.drop_last()), t.last())
    }
}

pub open spec fn listed(s: RS, f: FileId) -> bool {
    s.listed is Some && s.listed->Some_0.contains(f)
}

/// Log or checkpoint files exist.
pub open spec fn has_data(s: RS) -> bool {
    s.other || exists|f: FileId| #[trigger] listed(s, f) && f != FileId::Manifest
}

/// No log generation `>= g` is listed.
pub open spec fn no_logs_from(s: RS, g: u64) -> bool {
    forall|h: u64| h >= g ==> !#[trigger] listed(s, FileId::Log(h))
}

/// `f` is newer than superblock `sb` and log generation `g`: a generation
/// above `g` or a checkpoint above `sb`'s.
pub open spec fn newer(sb: Superblock, g: u64, f: FileId) -> bool {
    match f {
        FileId::Manifest => false,
        FileId::Ckpt(j) => j > sb.ckpt_id,
        FileId::Log(h) => h > g,
        FileId::Pages => false,
    }
}

/// `f` is on `d` (an entry or a durable name) only if it was on `d0`.
pub open spec fn kept(d0: DiskM, d: DiskM, f: FileId) -> bool {
    !unborn(d, f) ==> d0.files.contains_key(f)
}

/// Every file newer than `(sb, g)` left on `d` was on `d0` and is not in
/// listing `s`.
pub open spec fn clean(d0: DiskM, d: DiskM, s: RS, sb: Superblock, g: u64) -> bool {
    forall|f: FileId| newer(sb, g, f) && !#[trigger] unborn(d, f) ==> d0.files.contains_key(f) && !listed(s, f)
}

/// Given a listing of `d0` (`truthful`), a clean disk holds no log generation
/// above `g` and no checkpoint above `sb`'s.
pub proof fn lemma_clean_fresh(d0: DiskM, d: DiskM, s: RS, sb: Superblock, g: u64)
    requires
        clean(d0, d, s, sb, g),
        s.listed is Some,
        forall|f: FileId| #[trigger] d0.files.contains_key(f) ==> s.listed->Some_0.contains(f),
    ensures
        logs_fresh(d, g),
        ckpts_fresh(d, sb.ckpt_id),
{
    assert forall|h: u64| h > g implies #[trigger] unborn(d, FileId::Log(h)) by {
        assert(newer(sb, g, FileId::Log(h)));
    }
    assert forall|j: u64| j > sb.ckpt_id implies #[trigger] unborn(d, FileId::Ckpt(j)) by {
        assert(newer(sb, g, FileId::Ckpt(j)));
    }
}

/// A command that (re)makes no file newer than `(sb, g)` keeps them `kept`.
proof fn lemma_kept_newer(d0: DiskM, d: DiskM, io: IoV, r: ResV, sb: Superblock, g: u64)
    requires
        forall|f: FileId| newer(sb, g, f) ==> #[trigger] kept(d0, d, f),
        io_file(io) is Some && !(io is Remove) ==> !newer(sb, g, io_file(io)->Some_0),
    ensures
        forall|f: FileId| newer(sb, g, f) ==> #[trigger] kept(d0, io_effect(d, io, r), f),
{
    assert forall|f: FileId| newer(sb, g, f) implies #[trigger] kept(d0, io_effect(d, io, r), f) by {
        assert(kept(d0, d, f));
        if unborn(d, f) {
            lemma_unborn_keep(d, io, r, f);
        }
    }
}

/// A command on the manifest, or none, keeps every other file `kept`.
proof fn lemma_kept_mf(d0: DiskM, d: DiskM, io: IoV, r: ResV)
    requires
        forall|f: FileId| f != FileId::Manifest ==> #[trigger] kept(d0, d, f),
        io_file(io) is Some ==> io_file(io) == Some(FileId::Manifest),
    ensures
        forall|f: FileId| f != FileId::Manifest ==> #[trigger] kept(d0, io_effect(d, io, r), f),
{
    assert forall|f: FileId| f != FileId::Manifest implies #[trigger] kept(d0, io_effect(d, io, r), f) by {
        assert(kept(d0, d, f));
        if unborn(d, f) {
            lemma_unborn_keep(d, io, r, f);
        }
    }
}

/// `recs` and `blocks` are what `clank_wal::recover` returns for a file of
/// generation `gen` holding `bytes` (its verified postcondition): a function
/// of the file's blocks (`scan`), and for every log the file may hold by the
/// crash model, a prefix of it containing every durable record.
pub open spec fn recovered_from(gen: u64, bytes: Seq<u8>, recs: Seq<RecordV>, blocks: u64) -> bool {
    &&& blocks <= disk_blocks(bytes).len()
    &&& (recs, blocks as int) == scan(gen, disk_blocks(bytes), 0, Seq::empty())
    &&& forall|want: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
        crash_ok(gen, want, ms, synced, disk_blocks(bytes)) ==> exists|m: nat| #![trigger want.take(m as int)]
            synced <= m <= want.len() && recs == want.take(m as int) && blocks == log_blocks(
                gen,
                want.take(m as int),
                ms,
            ).len()
}

/// No valid block of log generation `h` of `d` past the block where its
/// records stop claims more synced blocks than that (`clank_wal::tail_ok`):
/// the records stop at a torn tail, not at a damaged synced block.
pub open spec fn log_tail_ok(d: DiskM, h: u64) -> bool {
    blocks_tail_ok(h, disk_blocks(d.files[FileId::Log(h)].data))
}

/// `log_tail_ok` of the blocks `bl` of a log of generation `h`. Opaque, so
/// that the proofs that only carry it from disk to disk do not unfold its
/// quantifier.
#[verifier::opaque]
pub open spec fn blocks_tail_ok(h: u64, bl: Seq<Seq<u8>>) -> bool {
    tail_ok(h, bl, scan(h, bl, 0, Seq::empty()).1)
}

/// The manifest is durable with no write pending and names `sb`.
pub open spec fn mf_ok(d: DiskM, sb: Superblock) -> bool {
    &&& d.files.contains_key(FileId::Manifest)
    &&& names_sb(d.files[FileId::Manifest].durable, sb)
    &&& d.files[FileId::Manifest].data == d.files[FileId::Manifest].durable
    &&& d.files[FileId::Manifest].pending.len() == 0
}

/// The superblock of a fresh database.
pub open spec fn fresh_sb() -> Superblock {
    Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 }
}

/// The manifest of a fresh database: slot 0 zero, slot 1 `fresh_sb`.
pub open spec fn fresh_image() -> Seq<u8> {
    Seq::new(SB_SLOT as nat, |i: int| 0u8) + slot_bytes(fresh_sb())
}

/// `sb` with the sequence number one lower: it names the same files, and
/// goes in the other slot. Recovery writes it there before it removes a
/// file, so that the other slot cannot name a file it removes.
pub open spec fn prev_sb(sb: Superblock) -> Superblock {
    Superblock { seq: (sb.seq - 1) as u64, ..sb }
}

/// The offset of the slot of `prev_sb(sb)`.
pub open spec fn prev_off(sb: Superblock) -> u64 {
    ((prev_sb(sb).seq % 2) as int * SB_SLOT as int) as u64
}

/// Every superblock valid in a slot of manifest image `m` names the files
/// `sb` names.
pub open spec fn slots_name(m: Seq<u8>, sb: Superblock) -> bool {
    forall|k: int, o: Superblock| #[trigger] slot_sb(m, k, o) ==> o.ckpt_id == sb.ckpt_id && o.log_gen == sb.log_gen
}

/// No superblock valid in a slot of manifest image `m` names `f`.
pub open spec fn unnamed(m: Seq<u8>, f: FileId) -> bool {
    forall|k: int, o: Superblock| #[trigger] slot_sb(m, k, o) ==> !named(o, f)
}

/// If `m` names `sb` and every superblock valid in the other slot names
/// the files `sb` names, every slot does.
proof fn lemma_slots_name(m: Seq<u8>, sb: Superblock)
    requires
        names_sb(m, sb),
        forall|o: Superblock| #[trigger]
            slot_sb(m, 1 - (sb.seq % 2) as int, o) ==> o.ckpt_id == sb.ckpt_id && o.log_gen == sb.log_gen,
    ensures
        slots_name(m, sb),
{
    assert forall|k: int, o: Superblock| #[trigger] slot_sb(m, k, o) implies o.ckpt_id == sb.ckpt_id && o.log_gen
        == sb.log_gen by {
        if k == (sb.seq % 2) as int {
            lemma_sb_inj(o, sb);
        } else {
            assert(k == 1 - (sb.seq % 2) as int);
            assert(slot_sb(m, 1 - (sb.seq % 2) as int, o));
        }
    }
}

/// A file that `sb` does not name is named by no slot that names the files
/// `sb` names.
proof fn lemma_unnamed(m: Seq<u8>, sb: Superblock, f: FileId)
    requires
        slots_name(m, sb),
        !named(sb, f),
    ensures
        unnamed(m, f),
{
    assert forall|k: int, o: Superblock| #[trigger] slot_sb(m, k, o) implies !named(o, f) by {
        assert(o.ckpt_id == sb.ckpt_id && o.log_gen == sb.log_gen);
    }
}

/// Writing `prev_sb(sb)` into its slot of a manifest image that names
/// `sb` leaves one that names `sb`, in which every slot names the files
/// `sb` names.
proof fn lemma_prev_write(m: Seq<u8>, sb: Superblock)
    requires
        names_sb(m, sb),
        sb.seq > 0,
    ensures
        names_sb(write_into(m, prev_off(sb) as int, slot_bytes(prev_sb(sb))), sb),
        slots_name(write_into(m, prev_off(sb) as int, slot_bytes(prev_sb(sb))), sb),
        write_into(m, prev_off(sb) as int, slot_bytes(prev_sb(sb))).len() == m.len(),
{
    let p = prev_sb(sb);
    let k = (sb.seq % 2) as int;
    let k2 = (p.seq % 2) as int;
    let b = slot_bytes(p);
    let off = k2 * SB_SLOT;
    assert(k2 == 1 - k);
    assert(prev_off(sb) as int == off);
    lemma_sb_layout(p);
    lemma_sb_layout(sb);
    assert(b.len() == SB_SLOT);
    lemma_write_inside(m, off, b);
    lemma_write_within(m, off, b, off, SB_SIZE as int);
    assert(b.subrange(0, SB_SIZE as int) =~= enc_superblock(p));
    lemma_write_outside(m, off, b, k * SB_SLOT, SB_SIZE as int);
    let m2 = write_into(m, off, b);
    assert(slot_sb(m2, k2, p));
    assert(slot_sb(m2, k, sb));
    assert forall|o: Superblock| #[trigger] slot_sb(m2, 1 - k, o) implies o.seq < sb.seq && o.ckpt_id == sb.ckpt_id
        && o.log_gen == sb.log_gen by {
        lemma_sb_inj(o, p);
    }
    lemma_slots_name(m2, sb);
}

/// THE RECOVERY SAFETY PROPERTIES (P5). Fact `x` may follow trace `t`, for
/// recovery started on disk `d0` (`d0` is unconstrained: nothing is assumed
/// about the directory). `s` below is what the trace has established.
///
/// * Fail-stop: nothing is issued or concluded after a failure.
/// * The directory is listed once, first.
/// * Nothing is created before a directory sync after the listing: every
///   name recovery found is durable before it adds one.
/// * The manifest is created (truncated) only when no superblock was picked,
///   no log or checkpoint file is listed, and the manifest is unlisted or
///   was read and names no superblock; it is written then only once, with
///   the fresh image (both slots, slot 1 holding `fresh_sb`), while empty.
///   After the pick it is written only with `prev_sb` of the picked
///   superblock, into the other slot, while it durably names the picked
///   superblock with nothing pending: it still names it after the write.
/// * `Picked(sb)`: the manifest's durable contents name `sb` (it is in its
///   slot and the other slot holds nothing newer) and equal what was read.
/// * A completion is of the command issued just before it.
/// * `Replay(ckpt i, recs)`: `i` is the superblock's checkpoint, replayed
///   once, before any log; its durable contents are what was read, with
///   nothing pending; `recs`
///   is what `recover` returns for them with exactly the superblock's block
///   count; every record carries the checkpoint epoch.
/// * `Replay(log g, recs)`: after the checkpoint (if any); `g` is the next
///   generation (`log_gen`, then the previous replayed one plus one); `g`
///   is listed; its durable contents are what was read, with nothing
///   pending; `recs` is what
///   `recover` returns for them; epochs continue contiguously from the
///   state replayed so far.
/// * A log generation is created only after the checkpoint and the logs
///   were replayed: it is the next generation, and no generation from it
///   on is listed (so recovery never appends to, nor recreates, a
///   generation that existed).
/// * A file is removed only when the manifest durably names the picked
///   superblock with no write pending, the superblock does not name the
///   file (never the manifest, its checkpoint, a log `>= log_gen`), no
///   superblock valid in either slot of the durable manifest names it
///   (`unnamed`: a slot that a read took for bad cannot name it when it
///   reads well again), and the file is listed.
/// * `Recovered(sb, g, e)`: `sb` was picked, its checkpoint and logs
///   replayed, `g` is the next generation and none from `g` on is listed,
///   `e` is the replayed epoch; the new generation is created, durably
///   empty and its directory entry durable (`writer_start`), the directory
///   synced (every entry durable, no removed name left), and the manifest
///   durably names `sb` (`ckpt_start`, `mf_names`); a log
///   generation above `g` or checkpoint above `sb`'s that is still on the
///   disk, as an entry or a durable name, was on `d0` and is not listed
///   (`clean`): so given a listing of `d0`, there is none (`finish`).
/// * Nothing else is emitted (open, read, sync and directory sync are
///   harmless and always allowed).
pub open spec fn rec_ok(d0: DiskM, t: Seq<Fact>, x: Fact) -> bool {
    let d = disk_of(d0, t);
    let s = rs(t);
    let sb = s.picked->Some_0;
    let mf = FileId::Manifest;
    match x {
        Fact::Issue(io) => !failed(t) && match io {
            IoV::List => t.len() == 0,
            IoV::Open(_) => true,
            IoV::Read(_) => true,
            IoV::Sync(_) => true,
            IoV::SyncDir => true,
            IoV::Create(f) => s.dsync && match f {
                FileId::Manifest => {
                    &&& s.listed is Some
                    &&& s.picked is None
                    &&& !has_data(s)
                    &&& (listed(s, mf) ==> d.files.contains_key(mf) && forall|o: Superblock|
                        !#[trigger] names_sb(d.files[mf].data, o))
                },
                FileId::Log(g) => {
                    &&& s.picked is Some
                    &&& (sb.ckpt_id != 0 ==> s.ckpt)
                    &&& g == s.next
                    &&& no_logs_from(s, g)
                },
                FileId::Ckpt(_) => false,
                FileId::Pages => false,
            },
            IoV::WriteAt(f, off, b) => {
                &&& f == mf
                &&& d.files.contains_key(mf)
                &&& if s.picked is None {
                    &&& off == 0
                    &&& b == fresh_image()
                    &&& d.files[mf].data == Seq::<u8>::empty()
                } else {
                    &&& sb.seq > 0
                    &&& off == prev_off(sb)
                    &&& b == slot_bytes(prev_sb(sb))
                    &&& mf_ok(d, sb)
                }
            },
            IoV::Remove(f) => {
                &&& s.picked is Some
                &&& mf_names(d, sb)
                &&& !named(sb, f)
                &&& unnamed(d.files[mf].durable, f)
                &&& listed(s, f)
            },
        },
        Fact::Picked(p) => {
            &&& !failed(t)
            &&& s.listed is Some
            &&& s.picked is None
            &&& mf_ok(d, p)
        },
        Fact::Replay(f, recs) => !failed(t) && s.picked is Some && match f {
            FileId::Ckpt(i) => {
                &&& i == sb.ckpt_id
                &&& i != 0
                &&& !s.ckpt
                &&& d.files.contains_key(f)
                &&& d.files[f].durable == d.files[f].data
                &&& d.files[f].pending.len() == 0
                &&& recovered_from(i, d.files[f].durable, recs, sb.ckpt_blocks)
                &&& forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).0 == sb.ckpt_epoch
            },
            FileId::Log(g) => {
                &&& (sb.ckpt_id != 0 ==> s.ckpt)
                &&& g == s.next
                &&& g < u64::MAX
                &&& listed(s, f)
                &&& d.files.contains_key(f)
                &&& d.files[f].durable == d.files[f].data
                &&& d.files[f].pending.len() == 0
                &&& exists|n: u64| #[trigger] recovered_from(g, d.files[f].durable, recs, n)
                &&& log_tail_ok(d, g)
                &&& forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).0 == s.ep + 1 + j
            },
            FileId::Manifest => false,
            FileId::Pages => false,
        },
        Fact::Recovered(p, g, e) => {
            &&& !failed(t)
            &&& s.picked == Some(p)
            &&& (p.ckpt_id != 0 ==> s.ckpt)
            &&& g == s.next
            &&& e == s.ep
            &&& no_logs_from(s, g)
            &&& writer_start(d, g)
            &&& ckpt_start(d, p)
            &&& mf_names(d, p)
            &&& d.dnames == d.files.dom()
            &&& d.grave == Map::<FileId, Seq<u8>>::empty()
            &&& clean(d0, d, s, p, g)
        },
        Fact::Done(io, _) => t.len() > 0 && t.last() == Fact::Issue(io),
        Fact::Fail => true,
        _ => false,
    }
}

pub open spec fn rq(d0: DiskM) -> spec_fn(Seq<Fact>, Fact) -> bool {
    |t: Seq<Fact>, x: Fact| rec_ok(d0, t, x)
}

/// The records `recover` finds in log generation `h` of `d`.
pub open spec fn log_recs(d: DiskM, h: u64) -> Seq<RecordV> {
    scan(h, disk_blocks(d.files[FileId::Log(h)].data), 0, Seq::empty()).0
}

/// What `recover` finds in checkpoint image `bytes` agrees with `sb`: its
/// block count, and every record at the checkpoint epoch.
pub open spec fn ck_ok(sb: Superblock, bytes: Seq<u8>) -> bool {
    let r = scan(sb.ckpt_id, disk_blocks(bytes), 0, Seq::empty());
    &&& r.1 == sb.ckpt_blocks
    &&& forall|j: int| 0 <= j < r.0.len() ==> (#[trigger] r.0[j]).0 == sb.ckpt_epoch
}

/// WHY RECOVERY FAILS. Failure `why` after trace `t` (on disk `d0`) is
/// justified by the disk: no superblock in a listed manifest, a checkpoint
/// that disagrees with the superblock, an epoch gap inside the next log
/// generation, a valid block past where its records stop that claims more
/// synced blocks, or a listed generation past the first unlisted one. `Io`,
/// `CkptMissing`, `Overflow` and `Protocol` need no justification.
pub open spec fn why_ok(d0: DiskM, t: Seq<Fact>, why: RFail) -> bool {
    let d = disk_of(d0, t);
    let s = rs(t);
    let sb = s.picked->Some_0;
    let mf = FileId::Manifest;
    let ck = FileId::Ckpt(sb.ckpt_id);
    let lg = FileId::Log(s.next);
    match why {
        RFail::NoSuperblock => {
            &&& s.listed is Some
            &&& s.picked is None
            &&& (listed(s, mf) ==> d.files.contains_key(mf) && forall|o: Superblock|
                !#[trigger] names_sb(d.files[mf].data, o))
        },
        RFail::CkptBlocks(_, _) => {
            &&& s.picked is Some
            &&& sb.ckpt_id != 0
            &&& d.files.contains_key(ck)
            &&& !ck_ok(sb, d.files[ck].data)
        },
        RFail::CkptEpoch => {
            &&& s.picked is Some
            &&& sb.ckpt_id != 0
            &&& d.files.contains_key(ck)
            &&& !ck_ok(sb, d.files[ck].data)
        },
        RFail::EpochGap(_, _) => {
            &&& s.picked is Some
            &&& (sb.ckpt_id != 0 ==> s.ckpt)
            &&& listed(s, lg)
            &&& d.files.contains_key(lg)
            &&& exists|j: int|
                0 <= j < log_recs(d, s.next).len() && (#[trigger] log_recs(d, s.next)[j]).0 != s.ep + 1 + j
        },
        RFail::LogCut(..) => {
            &&& s.picked is Some
            &&& (sb.ckpt_id != 0 ==> s.ckpt)
            &&& listed(s, lg)
            &&& d.files.contains_key(lg)
            &&& !log_tail_ok(d, s.next)
        },
        RFail::StrayLog(h) => {
            &&& s.picked is Some
            &&& !listed(s, lg)
            &&& h >= s.next
            &&& listed(s, FileId::Log(h))
        },
        _ => true,
    }
}

/// Independent of listing accuracy. No recovery command may truncate
/// a log or an unlisted manifest, even when List omitted an existing file.
pub open spec fn safe_create(s: RS, io: Io) -> bool {
    match io {
        Io::Create(f) => f == FileId::Manifest && listed(s, f),
        Io::CreateNew(f) => !listed(s, f),
        _ => true,
    }
}

/// Command `c` is what trace `t` ends with; a failure is justified
/// (`why_ok`) by the trace before it.
pub open spec fn r_cmd_ok(d0: DiskM, t: Seq<Fact>, c: RCmd) -> bool {
    match c {
        RCmd::Io(io) => t.len() > 0 && t.last() == Fact::Issue(io@) && safe_create(rs(t), io),
        RCmd::Replay(f, recs) => t.len() > 0 && t.last() == Fact::Replay(f, records_view(recs@)),
        RCmd::Done(sb, g, e) => t.len() > 0 && t.last() == Fact::Recovered(sb, g, e),
        RCmd::Fail(why) => {
            &&& failed(t)
            &&& t.len() > 0
            &&& t.last() == Fact::Fail
            &&& why_ok(d0, t.drop_last(), why)
        },
    }
}

proof fn lemma_rpush(d0: DiskM, t: Seq<Fact>, x: Fact)
    requires
        every(t, rq(d0)),
        rec_ok(d0, t, x),
    ensures
        every(t.push(x), rq(d0)),
        disk_of(d0, t.push(x)) == (match x {
            Fact::Done(io, r) => io_effect(disk_of(d0, t), io, r),
            _ => disk_of(d0, t),
        }),
        rs(t.push(x)) == rs_step(rs(t), x),
        failed(t.push(x)) == (failed(t) || is_failure(x)),
        grows(t, t.push(x)),
        t.push(x).len() > 0,
        t.push(x).last() == x,
{
    assert(t.push(x).drop_last() =~= t);
    lemma_disk_push(d0, t, x);
    lemma_every_push(t, x, rq(d0));
    lemma_failed_push(t, x);
}

/// The replayed epoch is at least that of the picked superblock's
/// checkpoint.
proof fn lemma_rs_ep(d0: DiskM, t: Seq<Fact>)
    requires
        every(t, rq(d0)),
        rs(t).picked is Some,
    ensures
        rs(t).ep >= start_ep(rs(t).picked->Some_0),
    decreases t.len(),
{
    let t1 = t.drop_last();
    let x = t.last();
    assert(t1.push(x) =~= t);
    crate::compose::lemma_every_pop(t1, x, rq(d0));
    if !(x is Picked) {
        lemma_rs_ep(d0, t1);
        if let Fact::Replay(FileId::Log(_), recs) = x {
            if recs.len() > 0 {
                assert(recs[recs.len() - 1].0 == rs(t1).ep + recs.len());
            }
        }
    }
}

proof fn lemma_replay_log(d0: DiskM, t: Seq<Fact>, g: u64, recs: Seq<RecordV>, n: u64)
    requires
        !failed(t),
        rs(t).picked is Some,
        rs(t).picked->Some_0.ckpt_id != 0 ==> rs(t).ckpt,
        g == rs(t).next,
        g < u64::MAX,
        listed(rs(t), FileId::Log(g)),
        disk_of(d0, t).files.contains_key(FileId::Log(g)),
        disk_of(d0, t).files[FileId::Log(g)].durable == disk_of(d0, t).files[FileId::Log(g)].data,
        disk_of(d0, t).files[FileId::Log(g)].pending.len() == 0,
        recovered_from(g, disk_of(d0, t).files[FileId::Log(g)].durable, recs, n),
        log_tail_ok(disk_of(d0, t), g),
        forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).0 == rs(t).ep + 1 + j,
    ensures
        rec_ok(d0, t, Fact::Replay(FileId::Log(g), recs)),
{
    let f = FileId::Log(g);
    let d = disk_of(d0, t);
    let x = Fact::Replay(f, recs);
    assert(x->Replay_0 == f && x->Replay_1 == recs);
    assert(recovered_from(g, d.files[f].durable, recs, n));
    assert(exists|m: u64| #[trigger] recovered_from(g, d.files[f].durable, recs, m));
}

proof fn lemma_fresh()
    ensures
        names_sb(fresh_image(), fresh_sb()),
        fresh_image().len() == 2 * SB_SLOT,
{
    let m = fresh_image();
    let s = fresh_sb();
    lemma_sb_layout(s);
    assert(m.len() == 2 * SB_SLOT);
    assert(m.subrange(SB_SLOT as int, SB_SLOT + SB_SIZE) =~= enc_superblock(s));
    assert(slot_sb(m, 1, s));
    assert forall|o: Superblock| #[trigger] slot_sb(m, 1 - (s.seq % 2) as int, o) implies o.seq < s.seq by {
        lemma_sb_layout(o);
        let e = enc_superblock(o);
        assert(e == m.subrange(0, SB_SIZE as int));
        assert forall|i: int| 0 <= i < 8 implies #[trigger] e.subrange(8, 16)[i] == 0u8 by {
            assert(e.subrange(8, 16)[i] == e[8 + i]);
            assert(m[8 + i] == 0u8);
        }
        assert(e.subrange(8, 16) =~= Seq::new(8, |i: int| 0u8));
        lemma_sb_zero_seq(o);
    }
}

// ------------------------------------------------------------- exec helpers

/// The superblock valid in slot `k` of manifest image `m` (it must be the
/// slot its sequence number selects).
fn slot_of(m: &[u8], k: usize) -> (r: Option<Superblock>)
    requires
        k < 2,
    ensures
        r matches Some(s) ==> slot_sb(m@, k as int, s),
        forall|s: Superblock| #[trigger] slot_sb(m@, k as int, s) ==> r == Some(s),
{
    if m.len() < (k + 1) * SB_SLOT {
        return None;
    }
    let w = slice_subrange(m, k * SB_SLOT, (k + 1) * SB_SLOT);
    proof {
        assert(w@.subrange(0, SB_SIZE as int) =~= m@.subrange(
            k * SB_SLOT as int,
            k * SB_SLOT as int + SB_SIZE as int,
        ));
    }
    let r = decode_superblock(w);
    proof {
        assert forall|s: Superblock| #[trigger] slot_sb(m@, k as int, s) implies r == Some(s) by {
            assert(enc_superblock(s) == w@.subrange(0, SB_SIZE as int));
        }
    }
    if let Some(s) = r {
        if s.seq % 2 == k as u64 {
            return Some(s);
        }
    }
    None
}

/// The superblock manifest image `m` names, if any (none unless both
/// slots are whole).
pub fn pick(m: &[u8]) -> (r: Option<Superblock>)
    ensures
        r matches Some(s) ==> names_sb(m@, s),
        r is None ==> forall|s: Superblock| !#[trigger] names_sb(m@, s),
{
    if m.len() < 2 * SB_SLOT {
        return None;
    }
    let a = slot_of(m, 0);
    let b = slot_of(m, 1);
    // The higher sequence number wins.
    let r = match a {
        Some(x) => match b {
            Some(y) => if x.seq >= y.seq {
                Some(x)
            } else {
                Some(y)
            },
            None => Some(x),
        },
        None => b,
    };
    proof {
        if r is Some {
            let s = r->Some_0;
            if a == Some(s) {
                assert(s.seq % 2 == 0);
                assert forall|o: Superblock| #[trigger] slot_sb(m@, 1 - (s.seq % 2) as int, o) implies o.seq
                    < s.seq by {
                    assert(b == Some(o));
                    assert(o.seq % 2 == 1);
                }
            } else {
                assert(b == Some(s));
                assert(s.seq % 2 == 1);
                assert forall|o: Superblock| #[trigger] slot_sb(m@, 1 - (s.seq % 2) as int, o) implies o.seq
                    < s.seq by {
                    assert(a == Some(o));
                    assert(o.seq % 2 == 0);
                }
            }
        } else {
            assert forall|s: Superblock| !#[trigger] names_sb(m@, s) by {
                if names_sb(m@, s) {
                    if s.seq % 2 == 0 {
                        assert(slot_sb(m@, 0, s));
                    } else {
                        assert(slot_sb(m@, 1, s));
                    }
                }
            }
        }
    }
    r
}

fn fresh_bytes() -> (v: Vec<u8>)
    ensures
        v@ == fresh_image(),
{
    let mut v: Vec<u8> = vec![0u8; SB_SLOT];
    let s = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 };
    let mut b = slot_image(&s);
    v.append(&mut b);
    assert(v@ =~= fresh_image());
    v
}

fn same(a: FileId, b: FileId) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (FileId::Manifest, FileId::Manifest) => true,
        (FileId::Log(x), FileId::Log(y)) => x == y,
        (FileId::Ckpt(x), FileId::Ckpt(y)) => x == y,
        (FileId::Pages, FileId::Pages) => true,
        _ => false,
    }
}

fn has_file(names: &[FileId], f: FileId) -> (r: bool)
    ensures
        r == names@.contains(f),
{
    let mut i: usize = 0;
    while i < names.len()
        invariant
            0 <= i <= names.len(),
            forall|j: int| 0 <= j < i ==> names@[j] != f,
        decreases names.len() - i,
    {
        if same(names[i], f) {
            assert(names@[i as int] == f);
            return true;
        }
        i += 1;
    }
    false
}

/// Some listed file is not the manifest.
fn any_data(names: &[FileId]) -> (r: bool)
    ensures
        r == exists|f: FileId| names@.contains(f) && f != FileId::Manifest,
{
    let mut i: usize = 0;
    while i < names.len()
        invariant
            0 <= i <= names.len(),
            forall|j: int| 0 <= j < i ==> names@[j] == FileId::Manifest,
        decreases names.len() - i,
    {
        match names[i] {
            FileId::Manifest => {},
            _ => {
                assert(names@.contains(names@[i as int]));
                return true;
            },
        }
        i += 1;
    }
    proof {
        assert forall|f: FileId| names@.contains(f) implies f == FileId::Manifest by {
            let j = choose|j: int| 0 <= j < names@.len() && names@[j] == f;
        }
    }
    false
}

/// A listed log generation `>= g`, if any.
fn log_from(names: &[FileId], g: u64) -> (r: Option<u64>)
    ensures
        r is None ==> forall|h: u64| h >= g ==> !#[trigger] names@.contains(FileId::Log(h)),
        r matches Some(h) ==> h >= g && names@.contains(FileId::Log(h)),
{
    let mut i: usize = 0;
    while i < names.len()
        invariant
            0 <= i <= names.len(),
            forall|j: int, h: u64| 0 <= j < i && h >= g ==> names@[j] != FileId::Log(h),
        decreases names.len() - i,
    {
        if let FileId::Log(h) = names[i] {
            if h >= g {
                assert(names@[i as int] == FileId::Log(h));
                return Some(h);
            }
        }
        i += 1;
    }
    proof {
        assert forall|h: u64| h >= g implies !#[trigger] names@.contains(FileId::Log(h)) by {
            if names@.contains(FileId::Log(h)) {
                let j = choose|j: int| 0 <= j < names@.len() && names@[j] == FileId::Log(h);
            }
        }
    }
    None
}

/// Every record carries epoch `e`.
fn same_epoch(recs: &[EpochRecord], e: u64) -> (b: bool)
    ensures
        b ==> forall|j: int| 0 <= j < recs@.len() ==> (#[trigger] records_view(recs@)[j]).0 == e,
        !b ==> exists|j: int| 0 <= j < recs@.len() && (#[trigger] records_view(recs@)[j]).0 != e,
{
    let mut i: usize = 0;
    while i < recs.len()
        invariant
            0 <= i <= recs.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] records_view(recs@)[j]).0 == e,
        decreases recs.len() - i,
    {
        if recs[i].epoch != e {
            assert(records_view(recs@)[i as int].0 == recs@[i as int].epoch);
            return false;
        }
        assert(records_view(recs@)[i as int].0 == recs@[i as int].epoch);
        i += 1;
    }
    true
}

/// The records carry epochs `start + 1`, `start + 2`, ... (`None`), or the
/// first violation.
fn next_epochs(recs: &[EpochRecord], start: u64) -> (r: Option<RFail>)
    ensures
        r is None ==> forall|j: int|
            0 <= j < recs@.len() ==> (#[trigger] records_view(recs@)[j]).0 == start + 1 + j,
        r is Some ==> r == Some(RFail::Overflow) || (r->Some_0 is EpochGap && exists|j: int|
            0 <= j < recs@.len() && (#[trigger] records_view(recs@)[j]).0 != start + 1 + j),
{
    let mut e = start;
    let mut i: usize = 0;
    while i < recs.len()
        invariant
            0 <= i <= recs.len(),
            e == start + i,
            forall|j: int| 0 <= j < i ==> (#[trigger] records_view(recs@)[j]).0 == start + 1 + j,
        decreases recs.len() - i,
    {
        if e == u64::MAX {
            return Some(RFail::Overflow);
        }
        let want = e + 1;
        let got = recs[i].epoch;
        if got != want {
            assert(records_view(recs@)[i as int].0 == got);
            return Some(RFail::EpochGap(got, want));
        }
        assert(records_view(recs@)[i as int].0 == got);
        e = want;
        i += 1;
    }
    None
}

// ------------------------------------------------------------- the machine

/// The recovery machine: manifest, checkpoint and log replay, fresh log.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct Recovery {
    phase: RPhase,
    /// The listing.
    names: Vec<FileId>,
    other: bool,
    /// The superblock (once picked).
    sb: Superblock,
    /// The next log generation; at the end, the new one.
    gen: u64,
    /// The epoch of the state replayed so far.
    epoch: u64,
    /// Records read, until handed out.
    recs: Vec<EpochRecord>,
    /// Some when the driver has staged records in private state, with their final epoch.
    staged: Option<(u64, Ghost<Seq<RecordV>>)>,
    /// Files to remove, and the next one.
    dead: Vec<FileId>,
    idx: usize,
    trace: Ghost<Seq<Fact>>,
    d0: Ghost<DiskM>,
    /// The bytes read from the file being replayed, and its block count.
    bytes: Ghost<Seq<u8>>,
    nb: Ghost<u64>,
}

impl Recovery {
    pub closed spec fn trace(&self) -> Seq<Fact> {
        self.trace@
    }

    pub closed spec fn d0(&self) -> DiskM {
        self.d0@
    }

    pub closed spec fn done(&self) -> bool {
        self.phase is Done
    }

    /// The command outstanding in an IO phase.
    closed spec fn pio(&self) -> IoV {
        let ck = FileId::Ckpt(self.sb.ckpt_id);
        let lg = FileId::Log(self.gen);
        let mf = FileId::Manifest;
        match self.phase {
            RPhase::List => IoV::List,
            RPhase::LSyncDir => IoV::SyncDir,
            RPhase::MfOpen => IoV::Open(mf),
            RPhase::MfRead => IoV::Read(mf),
            RPhase::MfSync => IoV::Sync(mf),
            RPhase::FCreate => IoV::Create(mf),
            RPhase::FWrite => IoV::WriteAt(mf, 0, fresh_image()),
            RPhase::FSync => IoV::Sync(mf),
            RPhase::FSyncDir => IoV::SyncDir,
            RPhase::CkOpen => IoV::Open(ck),
            RPhase::CkRead => IoV::Read(ck),
            RPhase::CkSync => IoV::Sync(ck),
            RPhase::LogOpen => IoV::Open(lg),
            RPhase::LogRead => IoV::Read(lg),
            RPhase::LogSync => IoV::Sync(lg),
            RPhase::NewCreate => IoV::Create(lg),
            RPhase::NewSync => IoV::Sync(lg),
            RPhase::NewSyncDir => IoV::SyncDir,
            RPhase::SbWrite => IoV::WriteAt(mf, prev_off(self.sb), slot_bytes(prev_sb(self.sb))),
            RPhase::SbSync => IoV::Sync(mf),
            RPhase::Remove => IoV::Remove(self.dead@[self.idx as int]),
            RPhase::GcSync => IoV::SyncDir,
            _ => IoV::List,
        }
    }

    /// The outstanding IO command, if any: issued, its completion not yet
    /// recorded.
    pub closed spec fn owed(&self) -> Option<IoV> {
        if self.io_phase() {
            Some(self.pio())
        } else {
            None
        }
    }

    /// A command is outstanding.
    closed spec fn io_phase(&self) -> bool {
        !(self.phase is Start || self.phase is Apply || self.phase is Gc || self.phase is Done
            || self.phase is Failed)
    }

    closed spec fn pre_pick(&self) -> bool {
        ||| self.phase is List
        ||| self.phase is LSyncDir
        ||| self.phase is MfOpen
        ||| self.phase is MfRead
        ||| self.phase is MfSync
        ||| self.phase is FCreate
        ||| self.phase is FWrite
        ||| self.phase is FSync
        ||| self.phase is FSyncDir
    }

    closed spec fn ck_pending(&self) -> bool {
        ||| self.phase is CkOpen
        ||| self.phase is CkRead
        ||| self.phase is CkSync
    }

    /// Garbage collection may run: the new generation is ready.
    closed spec fn gc_ready(&self) -> bool {
        let d = disk_of(self.d0@, self.trace@);
        &&& no_logs_from(rs(self.trace@), self.gen)
        &&& writer_start(d, self.gen)
        &&& d.dnames.contains(FileId::Manifest)
        &&& self.sb.ckpt_id != 0 ==> d.dnames.contains(FileId::Ckpt(self.sb.ckpt_id))
    }

    closed spec fn pending_records(&self) -> Seq<RecordV> {
        match self.staged {
            Some((_, rs)) => rs@,
            None => records_view(self.recs@),
        }
    }

    closed spec fn live_inv(&self) -> bool {
        let t = self.trace@;
        let d = disk_of(self.d0@, t);
        let s = rs(t);
        let mf = FileId::Manifest;
        let sb = self.sb;
        let lg = FileId::Log(self.gen);
        let ck = FileId::Ckpt(sb.ckpt_id);
        let rv = self.pending_records();
        &&& (!(self.phase is List) ==> s.listed == Some(self.names@) && s.other == self.other)
        &&& (!(self.phase is List) && !(self.phase is LSyncDir) ==> s.dsync)
        &&& (self.phase is List ==> t.len() == 1 && t[0] == Fact::Issue(IoV::List))
        &&& (self.io_phase() ==> t.last() == Fact::Issue(self.pio()))
        &&& (!(self.phase is List) ==> {
            &&& t.len() >= 2
            &&& t[0] == Fact::Issue(IoV::List)
            &&& t[1] == Fact::Done(IoV::List, ResV::Names(self.names@, self.other))
        })
        &&& (self.phase is List || self.phase is LSyncDir ==> d == self.d0@)
        &&& (self.pre_pick() && !(self.phase is List) && !(self.phase is LSyncDir) ==> forall|f: FileId|
            f != mf ==> #[trigger] kept(self.d0@, d, f))
        &&& (!self.pre_pick() ==> forall|f: FileId| newer(sb, self.gen, f) ==> #[trigger] kept(self.d0@, d, f))
        &&& (self.pre_pick() ==> s.picked is None && !s.ckpt)
        &&& (!self.pre_pick() ==> {
            &&& s.picked == Some(sb)
            &&& s.next == self.gen
            &&& s.ep == self.epoch
            &&& self.gen >= sb.log_gen
            &&& (!(self.phase is SbSync) ==> mf_ok(d, sb))
            &&& (self.ck_pending() ==> sb.ckpt_id != 0 && !s.ckpt)
            &&& (!self.ck_pending() ==> (sb.ckpt_id != 0 ==> s.ckpt))
            &&& (!self.ck_pending() && sb.ckpt_id != 0 ==> {
                &&& d.files.contains_key(ck)
                &&& d.files[ck].data == d.files[ck].durable
                &&& d.files[ck].pending.len() == 0
            })
        })
        &&& match self.phase {
            RPhase::MfOpen => listed(s, mf),
            RPhase::MfRead => listed(s, mf),
            RPhase::MfSync => d.files.contains_key(mf) && names_sb(d.files[mf].data, sb),
            RPhase::FWrite => d.files.contains_key(mf) && d.files[mf].data == Seq::<u8>::empty(),
            RPhase::FSync => d.files.contains_key(mf) && d.files[mf].data == fresh_image(),
            RPhase::FSyncDir => {
                &&& d.files.contains_key(mf)
                &&& d.files[mf].data == fresh_image()
                &&& d.files[mf].durable == fresh_image()
                &&& d.files[mf].pending.len() == 0
            },
            RPhase::CkSync => {
                let rv = self.pending_records();
                &&& d.files.contains_key(ck)
                &&& d.files[ck].data == self.bytes@
                &&& recovered_from(sb.ckpt_id, self.bytes@, rv, sb.ckpt_blocks)
                &&& forall|j: int| 0 <= j < rv.len() ==> (#[trigger] rv[j]).0 == sb.ckpt_epoch
            },
            RPhase::LogOpen => listed(s, lg),
            RPhase::LogRead => listed(s, lg),
            RPhase::LogSync => {
                &&& listed(s, lg)
                &&& self.gen < u64::MAX
                &&& d.files.contains_key(lg)
                &&& d.files[lg].data == self.bytes@
                &&& recovered_from(self.gen, self.bytes@, rv, self.nb@)
                &&& (self.staged matches Some((e, _)) ==> e == self.epoch + rv.len())
                &&& blocks_tail_ok(self.gen, disk_blocks(self.bytes@))
                &&& forall|j: int| 0 <= j < rv.len() ==> (#[trigger] rv[j]).0 == self.epoch + 1 + j
            },
            RPhase::NewCreate => no_logs_from(s, self.gen),
            RPhase::NewSync => {
                &&& no_logs_from(s, self.gen)
                &&& d.files.contains_key(lg)
                &&& d.files[lg].data == Seq::<u8>::empty()
            },
            RPhase::NewSyncDir => {
                &&& no_logs_from(s, self.gen)
                &&& d.files.contains_key(lg)
                &&& d.files[lg].data == Seq::<u8>::empty()
                &&& d.files[lg].durable == Seq::<u8>::empty()
                &&& d.files[lg].pending.len() == 0
            },
            RPhase::Gc => {
                &&& self.gc_ready()
                &&& d.dnames == d.files.dom()
                &&& d.grave == Map::<FileId, Seq<u8>>::empty()
            },
            RPhase::SbWrite => {
                &&& self.gc_ready()
                &&& sb.seq > 0
                &&& 0 == self.idx < self.dead@.len()
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> !named(sb, #[trigger] self.dead@[j])
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> self.names@.contains(#[trigger] self.dead@[j])
                &&& forall|f: FileId| #[trigger] listed(s, f) && !named(sb, f) ==> self.dead@.contains(f)
            },
            RPhase::SbSync => {
                &&& self.gc_ready()
                &&& 0 == self.idx < self.dead@.len()
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> !named(sb, #[trigger] self.dead@[j])
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> self.names@.contains(#[trigger] self.dead@[j])
                &&& forall|f: FileId| #[trigger] listed(s, f) && !named(sb, f) ==> self.dead@.contains(f)
                &&& d.files.contains_key(mf)
                &&& names_sb(d.files[mf].data, sb)
                &&& slots_name(d.files[mf].data, sb)
            },
            RPhase::Remove => {
                &&& self.gc_ready()
                &&& self.idx < self.dead@.len()
                &&& slots_name(d.files[mf].durable, sb)
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> !named(sb, #[trigger] self.dead@[j])
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> self.names@.contains(#[trigger] self.dead@[j])
                &&& forall|f: FileId| #[trigger] listed(s, f) && !named(sb, f) ==> self.dead@.contains(f)
                &&& forall|j: int| 0 <= j < self.idx ==> !d.files.contains_key(#[trigger] self.dead@[j])
            },
            RPhase::GcSync => {
                &&& self.gc_ready()
                &&& forall|f: FileId| #[trigger] listed(s, f) && !named(sb, f) ==> self.dead@.contains(f)
                &&& forall|j: int| 0 <= j < self.dead@.len() ==> !d.files.contains_key(#[trigger] self.dead@[j])
            },
            RPhase::Done => {
                &&& self.gc_ready()
                &&& t.last() == Fact::Recovered(sb, self.gen, self.epoch)
                &&& clean(self.d0@, d, s, sb, self.gen)
            },
            _ => true,
        }
    }

    pub closed spec fn inv(&self) -> bool {
        let t = self.trace@;
        &&& every(t, rq(self.d0@))
        &&& (t.len() > 0 && t.last() is Issue ==> self.io_phase())
        &&& match self.phase {
            RPhase::Start => t.len() == 0,
            RPhase::Failed => failed(t),
            _ => t.len() > 0 && !failed(t) && self.live_inv(),
        }
    }

    /// Recovery's safety properties hold for everything it has done.
    pub proof fn lemma_safe(&self)
        requires
            self.inv(),
        ensures
            every(self.trace(), rq(self.d0())),
    {
    }

    /// Start recovery. The initial disk `d0()` is left unconstrained, so the
    /// properties hold whatever the directory holds.
    pub fn start() -> (r: Self)
        ensures
            r.inv(),
            r.trace() == Seq::<Fact>::empty(),
    {
        Self::start_from(Ghost(arbitrary()))
    }

    /// Start recovery on directory `d0`, a ghost: a proof that runs
    /// recovery on a disk it knows names it.
    pub fn start_from(d0: Ghost<DiskM>) -> (r: Self)
        ensures
            r.inv(),
            r.trace() == Seq::<Fact>::empty(),
            r.d0() == d0@,
    {
        Recovery {
            phase: RPhase::Start,
            names: Vec::new(),
            other: false,
            sb: Superblock { seq: 0, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 0 },
            gen: 0,
            epoch: 0,
            recs: Vec::new(),
            staged: None,
            dead: Vec::new(),
            idx: 0,
            trace: Ghost(Seq::empty()),
            d0,
            bytes: Ghost(Seq::empty()),
            nb: Ghost(0),
        }
    }

    // --------------------------------------------------------- trace steps

    fn issue(&mut self, io: Io, ph: RPhase) -> (c: RCmd)
        requires
            every(old(self).trace@, rq(old(self).d0@)),
            rec_ok(old(self).d0@, old(self).trace@, Fact::Issue(io@)),
            safe_create(rs(old(self).trace@), io),
        ensures
            final(self).trace@ == old(self).trace@.push(Fact::Issue(io@)),
            final(self).phase == ph,
            final(self).names == old(self).names,
            final(self).other == old(self).other,
            final(self).sb == old(self).sb,
            final(self).gen == old(self).gen,
            final(self).epoch == old(self).epoch,
            final(self).recs == old(self).recs,
            final(self).staged == old(self).staged,
            final(self).dead == old(self).dead,
            final(self).idx == old(self).idx,
            final(self).d0 == old(self).d0,
            final(self).bytes == old(self).bytes,
            final(self).nb == old(self).nb,
            every(final(self).trace@, rq(final(self).d0@)),
            disk_of(final(self).d0@, final(self).trace@) == disk_of(old(self).d0@, old(self).trace@),
            rs(final(self).trace@) == rs(old(self).trace@),
            failed(final(self).trace@) == failed(old(self).trace@),
            grows(old(self).trace@, final(self).trace@),
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
    {
        let ghost t0 = self.trace@;
        let ghost x = Fact::Issue(io@);
        proof {
            lemma_rpush(self.d0@, t0, x);
        }
        self.trace = Ghost(t0.push(x));
        self.phase = ph;
        RCmd::Io(io)
    }

    /// Record the completion `r` of the outstanding command.
    fn record(&mut self, Ghost(r): Ghost<ResV>)
        requires
            every(old(self).trace@, rq(old(self).d0@)),
            old(self).trace@.len() > 0,
            old(self).trace@.last() == Fact::Issue(old(self).pio()),
        ensures
            final(self).trace@ == old(self).trace@.push(Fact::Done(old(self).pio(), r)),
            final(self).phase == old(self).phase,
            final(self).names == old(self).names,
            final(self).other == old(self).other,
            final(self).sb == old(self).sb,
            final(self).gen == old(self).gen,
            final(self).epoch == old(self).epoch,
            final(self).recs == old(self).recs,
            final(self).staged == old(self).staged,
            final(self).dead == old(self).dead,
            final(self).idx == old(self).idx,
            final(self).d0 == old(self).d0,
            final(self).bytes == old(self).bytes,
            final(self).nb == old(self).nb,
            every(final(self).trace@, rq(final(self).d0@)),
            disk_of(final(self).d0@, final(self).trace@) == io_effect(
                disk_of(old(self).d0@, old(self).trace@),
                old(self).pio(),
                r,
            ),
            rs(final(self).trace@) == rs_step(rs(old(self).trace@), Fact::Done(old(self).pio(), r)),
            failed(final(self).trace@) == (failed(old(self).trace@) || r is Err),
            grows(old(self).trace@, final(self).trace@),
            final(self).trace@.len() > 0,
    {
        let ghost t0 = self.trace@;
        let ghost x = Fact::Done(self.pio(), r);
        proof {
            lemma_rpush(self.d0@, t0, x);
        }
        self.trace = Ghost(t0.push(x));
    }

    fn fail(&mut self, why: RFail) -> (c: RCmd)
        requires
            every(old(self).trace@, rq(old(self).d0@)),
            why_ok(old(self).d0@, old(self).trace@, why),
        ensures
            c is Fail,
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            final(self).trace@ == old(self).trace@.push(Fact::Fail),
    {
        let ghost t0 = self.trace@;
        proof {
            lemma_rpush(self.d0@, t0, Fact::Fail);
            assert(t0.push(Fact::Fail).drop_last() =~= t0);
        }
        self.trace = Ghost(t0.push(Fact::Fail));
        self.phase = RPhase::Failed;
        RCmd::Fail(why)
    }

    /// The outstanding command completed with `r`, and recovery fails.
    fn fail_done(&mut self, r: Ghost<ResV>, why: RFail) -> (c: RCmd)
        requires
            every(old(self).trace@, rq(old(self).d0@)),
            old(self).trace@.len() > 0,
            old(self).trace@.last() == Fact::Issue(old(self).pio()),
            why is Io || why is CkptMissing || why is Protocol,
        ensures
            c is Fail,
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        self.record(r);
        self.fail(why)
    }

    // --------------------------------------------------------- events

    /// The first command, and the next one after a `Replay` was applied.
    pub fn step(&mut self) -> (c: RCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            r_cmd_ok(final(self).d0(), final(self).trace(), c),
            grows(old(self).trace(), final(self).trace()),
            dones(final(self).trace()) == dones(old(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t00 = self.trace@;
        let c = match self.phase {
            RPhase::Start => {
                proof {
                    assert(disk_of(self.d0@, t00) == self.d0@);
                }
                let c = self.issue(Io::List, RPhase::List);
                proof {
                    assert(rs(self.trace@) == rs(t00));
                }
                c
            },
            RPhase::Apply => self.logs(),
            _ => self.fail(RFail::Protocol),
        };
        proof {
            lemma_grows_prefix(t00, self.trace@);
            self.lemma_owed_cmd(c);
        }
        c
    }

    proof fn lemma_owed_cmd(&self, c: RCmd)
        requires
            self.inv(),
            r_cmd_ok(self.d0@, self.trace@, c),
        ensures
            c is Io ==> self.owed() == Some(c->Io_0@),
    {
    }

    /// The outstanding command completed with `r`.
    pub fn io_done(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            r_cmd_ok(final(self).d0(), final(self).trace(), c),
            grows(old(self).trace(), final(self).trace()),
            dones(final(self).trace()) == dones(old(self).trace()) + match old(self).owed() {
                Some(io) => seq![Fact::Done(io, r@)],
                None => Seq::<Fact>::empty(),
            },
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t00 = self.trace@;
        let c = match self.phase {
            RPhase::List => self.on_list(r),
            RPhase::LSyncDir => self.on_lsync(r),
            RPhase::MfOpen => self.on_mf(r),
            RPhase::MfRead => self.on_mf(r),
            RPhase::MfSync => self.on_mf(r),
            RPhase::FCreate => self.on_fresh(r),
            RPhase::FWrite => self.on_fresh(r),
            RPhase::FSync => self.on_fresh(r),
            RPhase::FSyncDir => self.on_fresh(r),
            RPhase::CkOpen => self.on_ckpt(r),
            RPhase::CkRead => self.on_ckpt(r),
            RPhase::CkSync => self.on_ckpt(r),
            RPhase::LogOpen => self.on_log(r),
            RPhase::LogRead => self.on_log_read(r),
            RPhase::LogSync => self.on_log(r),
            RPhase::NewCreate => self.on_new(r),
            RPhase::NewSync => self.on_new(r),
            RPhase::NewSyncDir => self.on_new(r),
            RPhase::SbWrite => self.on_sb(r),
            RPhase::SbSync => self.on_sb(r),
            RPhase::Remove => self.on_gc(r),
            RPhase::GcSync => self.on_gc(r),
            _ => self.fail(RFail::Protocol),
        };
        proof {
            lemma_grows_prefix(t00, self.trace@);
            self.lemma_owed_cmd(c);
        }
        c
    }

    /// Hand out the log writer (on the new generation, after the recovered
    /// epoch) and the checkpointer (on the recovered superblock), both
    /// starting on the disk recovery left. Given truthful results (`tq`: the
    /// listing names the whole directory), that disk holds no log generation
    /// above the writer's and no checkpoint above the superblock's: an engine
    /// of the two has `Engine::fresh_start`.
    pub fn finish(self) -> (r: Option<(LogWriter, Checkpointer)>)
        requires
            self.inv(),
        ensures
            self.done() ==> r is Some,
            r is Some ==> {
                let w = r->Some_0.0;
                let c = r->Some_0.1;
                let d = disk_of(self.d0(), self.trace());
                &&& self.done()
                &&& self.trace().len() > 0
                &&& self.trace().last() == Fact::Recovered(c.sb0(), w.g0(), w.e0())
                &&& w.inv()
                &&& w.trace() == Seq::<Fact>::empty()
                &&& w.d0() == d
                &&& c.inv()
                &&& c.idle()
                &&& c.trace() == Seq::<Fact>::empty()
                &&& c.d0() == d
                &&& w.g0() >= c.sb0().log_gen
                &&& w.e0() >= start_ep(c.sb0())
                &&& every(self.trace(), tq(self.d0())) ==> logs_fresh(d, w.g0()) && ckpts_fresh(
                    d,
                    c.sb0().ckpt_id,
                )
            },
    {
        match self.phase {
            RPhase::Done => {
                let ghost d = disk_of(self.d0@, self.trace@);
                proof {
                    assert(ckpt_start(d, self.sb));
                    lemma_rs_ep(self.d0@, self.trace@);
                    let t = self.trace@;
                    if every(t, tq(self.d0@)) {
                        assert(tq(self.d0@)(t.take(1), t[1]));
                        assert(disk_of(self.d0@, Seq::<Fact>::empty()) == self.d0@);
                        assert(t.take(1).drop_last() =~= Seq::<Fact>::empty());
                        assert(disk_of(self.d0@, t.take(1)) == self.d0@);
                        lemma_clean_fresh(self.d0@, d, rs(t), self.sb, self.gen);
                    }
                }
                let w = LogWriter::new(self.gen, self.epoch, Ghost(d));
                let c = Checkpointer::new(self.sb, Ghost(d));
                Some((w, c))
            },
            _ => None,
        }
    }

    // --------------------------------------------------------- handlers

    fn on_list(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is List,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        match r {
            Res::Names(n, o) => {
                self.record(Ghost(rv));
                self.names = n;
                self.other = o;
                let ghost s = rs(self.trace@);
                assert(s.listed == Some(self.names@));
                self.issue(Io::SyncDir, RPhase::LSyncDir)
            },
            Res::Err => self.fail_done(Ghost(rv), RFail::Io),
            _ => self.fail_done(Ghost(rv), RFail::Protocol),
        }
    }

    fn on_lsync(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is LSyncDir,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        match r {
            Res::Ok => {
                self.record(Ghost(rv));
                let ghost s = rs(self.trace@);
                assert(s.dsync);
                proof {
                    let d = disk_of(self.d0@, self.trace@);
                    assert forall|f: FileId| f != FileId::Manifest implies #[trigger] kept(self.d0@, d, f) by {
                        assert(d.dnames.contains(f) ==> self.d0@.files.contains_key(f));
                    }
                }
                if has_file(&self.names, FileId::Manifest) {
                    self.issue(Io::Open(FileId::Manifest), RPhase::MfOpen)
                } else if self.other || any_data(&self.names) {
                    assert(!listed(s, FileId::Manifest));
                    self.fail(RFail::NoSuperblock)
                } else {
                    proof {
                        assert(!has_data(s));
                    }
                    self.issue(Io::CreateNew(FileId::Manifest), RPhase::FCreate)
                }
            },
            Res::Err => self.fail_done(Ghost(rv), RFail::Io),
            _ => self.fail_done(Ghost(rv), RFail::Protocol),
        }
    }

    fn on_mf(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is MfOpen || old(self).phase is MfRead || old(self).phase is MfSync,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let mf = FileId::Manifest;
        let ghost d1 = disk_of(self.d0@, self.trace@);
        let ghost io = self.pio();
        match self.phase {
            RPhase::MfOpen => match r {
                Res::Ok => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_kept_mf(self.d0@, d1, io, rv);
                    }
                    self.issue(Io::Read(mf), RPhase::MfRead)
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
            RPhase::MfRead => match r {
                Res::Data(v) => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_kept_mf(self.d0@, d1, io, rv);
                    }
                    let ghost d = disk_of(self.d0@, self.trace@);
                    let ghost s = rs(self.trace@);
                    assert(d.files.contains_key(mf) && d.files[mf].data == v@);
                    match pick(&v) {
                        Some(sb) => {
                            self.sb = sb;
                            self.issue(Io::Sync(mf), RPhase::MfSync)
                        },
                        None => if self.other || any_data(&self.names) {
                            self.fail(RFail::NoSuperblock)
                        } else {
                            proof {
                                assert(!has_data(s));
                            }
                            self.issue(Io::Create(mf), RPhase::FCreate)
                        },
                    }
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
            _ => match r {
                Res::Ok => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_kept_mf(self.d0@, d1, io, rv);
                    }
                    self.on_picked()
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
        }
    }

    fn on_fresh(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is FCreate || old(self).phase is FWrite || old(self).phase is FSync
                || old(self).phase is FSyncDir,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let mf = FileId::Manifest;
        let ghost d1 = disk_of(self.d0@, self.trace@);
        let ghost io = self.pio();
        match r {
            Res::Ok => {},
            Res::Err => return self.fail_done(Ghost(rv), RFail::Io),
            _ => return self.fail_done(Ghost(rv), RFail::Protocol),
        }
        self.record(Ghost(rv));
        proof {
            lemma_kept_mf(self.d0@, d1, io, rv);
        }
        match self.phase {
            RPhase::FCreate => {
                let img = fresh_bytes();
                self.issue(Io::WriteAt(mf, 0, img), RPhase::FWrite)
            },
            RPhase::FWrite => {
                proof {
                    lemma_write_append(Seq::<u8>::empty(), fresh_image());
                    assert(Seq::<u8>::empty() + fresh_image() =~= fresh_image());
                }
                self.issue(Io::Sync(mf), RPhase::FSync)
            },
            RPhase::FSync => self.issue(Io::SyncDir, RPhase::FSyncDir),
            _ => {
                self.sb = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 1 };
                proof {
                    lemma_fresh();
                }
                self.on_picked()
            },
        }
    }

    /// Recovery works from `self.sb`: record that, then the checkpoint or
    /// the logs.
    fn on_picked(&mut self) -> (c: RCmd)
        requires
            every(old(self).trace@, rq(old(self).d0@)),
            old(self).trace@.len() > 0,
            !failed(old(self).trace@),
            rs(old(self).trace@).listed == Some(old(self).names@),
            rs(old(self).trace@).other == old(self).other,
            rs(old(self).trace@).dsync,
            rs(old(self).trace@).picked is None,
            !rs(old(self).trace@).ckpt,
            mf_ok(disk_of(old(self).d0@, old(self).trace@), old(self).sb),
            old(self).trace@.len() >= 2,
            old(self).trace@[0] == Fact::Issue(IoV::List),
            old(self).trace@[1] == Fact::Done(IoV::List, ResV::Names(old(self).names@, old(self).other)),
            forall|f: FileId|
                f != FileId::Manifest ==> #[trigger] kept(
                    old(self).d0@,
                    disk_of(old(self).d0@, old(self).trace@),
                    f,
                ),
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@),
    {
        let ghost t0 = self.trace@;
        let ghost x = Fact::Picked(self.sb);
        proof {
            lemma_rpush(self.d0@, t0, x);
            let d = disk_of(self.d0@, t0);
            assert forall|f: FileId| newer(self.sb, self.sb.log_gen, f) implies #[trigger] kept(
                self.d0@,
                d,
                f,
            ) by {
                assert(f != FileId::Manifest);
            }
        }
        self.trace = Ghost(t0.push(x));
        self.gen = self.sb.log_gen;
        self.epoch = if self.sb.ckpt_id == 0 {
            0
        } else {
            self.sb.ckpt_epoch
        };
        if self.sb.ckpt_id != 0 {
            let id = self.sb.ckpt_id;
            self.issue(Io::Open(FileId::Ckpt(id)), RPhase::CkOpen)
        } else {
            self.phase = RPhase::Apply;
            self.logs()
        }
    }

    pub closed spec fn target(&self) -> Option<(u64, u64, u64)> {
        if self.phase is CkRead {
            Some((self.sb.ckpt_id, self.sb.ckpt_epoch, self.sb.ckpt_blocks))
        } else { None }
    }

    pub fn checkpoint_target(&self) -> (r: Option<(u64, u64, u64)>)
        ensures r == self.target(),
    {
        match self.phase {
            RPhase::CkRead => Some((self.sb.ckpt_id, self.sb.ckpt_epoch, self.sb.ckpt_blocks)),
            _ => None,
        }
    }

    /// The driver has privately staged the records returned by feed, in
    /// order. Commit the same read to the trace as a whole-file read.
    /// Only successful sync may account for the staged replay.
    pub fn checkpoint_read(&mut self, stream: CheckpointStream) -> (c: RCmd)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            r_cmd_ok(final(self).d0(), final(self).trace(), c),
            grows(old(self).trace(), final(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            c is Io ==> dones(final(self).trace()) == dones(old(self).trace()).push(
                Fact::Done(IoV::Read(FileId::Ckpt(stream.target().0)), ResV::Data(stream.bytes()))),
    {
        let ghost t = self.trace@;
        let ghost d = disk_of(self.d0@, t);
        let ghost io = self.pio();
        let c = match self.phase {
            RPhase::CkRead => {
                let id = self.sb.ckpt_id;
                if stream.complete(id, self.sb.ckpt_epoch, self.sb.ckpt_blocks) {
                    let ck = FileId::Ckpt(id);
                    let ghost rv = ResV::Data(stream.bytes());
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d, IoV::Read(ck), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d, io, rv, self.sb, self.gen);
                    }
                    self.staged = Some((self.sb.ckpt_epoch, Ghost(stream.records())));
                    self.bytes = Ghost(stream.bytes());
                    self.issue(Io::Sync(ck), RPhase::CkSync)
                } else {
                    self.fail_done(Ghost(ResV::Err), RFail::Protocol)
                }
            },
            _ => self.fail(RFail::Protocol),
        };
        proof {
            lemma_grows_prefix(t, self.trace@);
            self.lemma_owed_cmd(c);
        }
        c
    }

    fn on_ckpt(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is CkOpen || old(self).phase is CkRead || old(self).phase is CkSync,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let id = self.sb.ckpt_id;
        let ck = FileId::Ckpt(id);
        let ghost d0 = disk_of(self.d0@, self.trace@);
        let ghost io = self.pio();
        match self.phase {
            RPhase::CkOpen => match r {
                Res::Ok => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d0, IoV::Open(ck), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    }
                    self.issue(Io::Read(ck), RPhase::CkRead)
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::CkptMissing),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
            RPhase::CkRead => match r {
                Res::Data(v) => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d0, IoV::Read(ck), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    }
                    let (recs, n) = recover(id, v.as_slice());
                    let ghost d = disk_of(self.d0@, self.trace@);
                    assert(d.files.contains_key(ck) && d.files[ck].data == v@);
                    assert(rs(self.trace@).picked == Some(self.sb));
                    if n != self.sb.ckpt_blocks {
                        let want = self.sb.ckpt_blocks;
                        return self.fail(RFail::CkptBlocks(n, want));
                    }
                    if !same_epoch(&recs, self.sb.ckpt_epoch) {
                        proof {
                            let j = choose|j: int|
                                0 <= j < recs@.len() && (#[trigger] records_view(recs@)[j]).0
                                    != self.sb.ckpt_epoch;
                            assert(scan(id, disk_blocks(v@), 0, Seq::empty()).0[j].0 != self.sb.ckpt_epoch);
                        }
                        return self.fail(RFail::CkptEpoch);
                    }
                    self.staged = None;
                    self.recs = recs;
                    self.bytes = Ghost(v@);
                    self.issue(Io::Sync(ck), RPhase::CkSync)
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
            _ => match r {
                Res::Ok => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d0, IoV::Sync(ck), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    }
                    let ghost t1 = self.trace@;
                    let ghost x = Fact::Replay(ck, self.pending_records());
                    proof {
                        lemma_rpush(self.d0@, t1, x);
                    }
                    self.trace = Ghost(t1.push(x));
                    self.phase = RPhase::Apply;
                    if self.staged.is_some() {
                        return self.logs();
                    }
                    let mut recs: Vec<EpochRecord> = Vec::new();
                    core::mem::swap(&mut recs, &mut self.recs);
                    RCmd::Replay(ck, recs)
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
        }
    }

    /// Replay the next log generation if it is listed, else create it.
    fn logs(&mut self) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is Apply,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@),
    {
        let g = self.gen;
        if has_file(&self.names, FileId::Log(g)) {
            self.issue(Io::Open(FileId::Log(g)), RPhase::LogOpen)
        } else {
            match log_from(&self.names, g) {
                Some(h) => {
                    assert(listed(rs(self.trace@), FileId::Log(h)));
                    self.fail(RFail::StrayLog(h))
                },
                None => self.issue(Io::CreateNew(FileId::Log(g)), RPhase::NewCreate),
            }
        }
    }

    fn on_log(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is LogOpen || old(self).phase is LogSync,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let g = self.gen;
        let lg = FileId::Log(g);
        let ghost d0 = disk_of(self.d0@, self.trace@);
        let ghost io = self.pio();
        match self.phase {
            RPhase::LogOpen => match r {
                Res::Ok => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d0, IoV::Open(lg), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    }
                    self.issue(Io::Read(lg), RPhase::LogRead)
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
            _ => match r {
                Res::Ok => {
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d0, IoV::Sync(lg), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    }
                    let ghost t1 = self.trace@;
                    let ghost recv = self.pending_records();
                    let ghost x = Fact::Replay(lg, recv);
                    proof {
                        let d1 = disk_of(self.d0@, t1);
                        let s1 = rs(t1);
                        assert(!failed(t1));
                        assert(s1 == rs(self.trace@));
                        assert(s1.picked is Some);
                        assert(s1.picked->Some_0.ckpt_id != 0 ==> s1.ckpt);
                        assert(g == s1.next);
                        assert(g < u64::MAX);
                        assert(listed(s1, lg));
                        assert(d1.files.contains_key(lg));
                        assert(d1.files[lg].durable == d1.files[lg].data);
                        assert(recovered_from(g, d1.files[lg].durable, recv, self.nb@));
                        assert(log_tail_ok(d1, g));
                        assert(forall|j: int|
                            0 <= j < recv.len() ==> (#[trigger] recv[j]).0 == s1.ep + 1 + j);
                        lemma_replay_log(self.d0@, t1, g, recv, self.nb@);
                        lemma_rpush(self.d0@, t1, x);
                    }
                    self.trace = Ghost(t1.push(x));
                    if let Some((e, _)) = self.staged {
                        self.epoch = e;
                        self.gen = g + 1;
                        self.phase = RPhase::Apply;
                        proof { if recv.len() > 0 { assert(recv[recv.len() - 1].0 == e); } }
                        return self.logs();
                    }
                    let k = self.recs.len();
                    if k > 0 {
                        self.epoch = self.recs[k - 1].epoch;
                        assert(recv.last().0 == self.epoch);
                    }
                    self.gen = g + 1;
                    self.phase = RPhase::Apply;
                    let mut recs: Vec<EpochRecord> = Vec::new();
                    core::mem::swap(&mut recs, &mut self.recs);
                    RCmd::Replay(lg, recs)
                },
                Res::Err => self.fail_done(Ghost(rv), RFail::Io),
                _ => self.fail_done(Ghost(rv), RFail::Protocol),
            },
        }
    }

    pub closed spec fn log_target(&self) -> (u64, u64) { (self.gen, self.epoch) }

    pub fn log_stream(&self) -> (s: LogStream)
        ensures s.target() == self.log_target(), s.position() == 0, s.cut() is None,
            s.pending().len() == 0, s.records().len() == 0, s.bytes().len() == 0,
    {
        LogStream::new(self.gen, self.epoch)
    }

    /// The records have been privately staged. Record exactly one logical
    /// read (including the partial final block) before syncing the file.
    pub fn log_read(&mut self, stream: &LogStream, tail: &[u8]) -> (c: RCmd)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            r_cmd_ok(final(self).d0(), final(self).trace(), c),
            grows(old(self).trace(), final(self).trace()),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            c is Io ==> dones(final(self).trace()) == dones(old(self).trace()).push(
                Fact::Done(IoV::Read(FileId::Log(stream.target().0)), ResV::Data(stream.bytes() + tail@))),
    {
        let ghost t = self.trace@;
        let ghost d = disk_of(self.d0@, t);
        let ghost io = self.pio();
        let g = self.gen;
        let lg = FileId::Log(g);
        let c = match self.phase {
            RPhase::LogRead => {
                if !stream.matches(g, self.epoch) || tail.len() >= BLOCK_SIZE {
                    self.fail_done(Ghost(ResV::Err), RFail::Protocol)
                } else {
                    let ghost bytes = stream.bytes() + tail@;
                    let ghost rv = ResV::Data(bytes);
                    self.record(Ghost(rv));
                    proof {
                        lemma_keep(d, IoV::Read(lg), rv, FileId::Manifest);
                        lemma_kept_newer(self.d0@, d, io, rv, self.sb, self.gen);
                        reveal(blocks_tail_ok);
                    }
                    if g == u64::MAX {
                        self.fail(RFail::Overflow)
                    } else {
                        match stream.finish(tail) {
                            Err(why) => {
                                proof {
                                    let disk = disk_of(self.d0@, self.trace@);
                                    assert(log_recs(disk, g) == stream.records());
                                    if why is LogCut {
                                        assert(!log_tail_ok(disk, g)) by { reveal(blocks_tail_ok); }
                                    }
                                    if why is EpochGap {
                                        assert(exists|j: int| 0 <= j < stream.records().len()
                                            && (#[trigger] stream.records()[j]).0 != self.epoch + 1 + j);
                                    }
                                }
                                self.fail(why)
                            },
                            Ok((_n, last)) => {
                                self.staged = Some((last, Ghost(stream.records())));
                                self.bytes = Ghost(bytes);
                                self.nb = Ghost(_n);
                                self.issue(Io::Sync(lg), RPhase::LogSync)
                            },
                        }
                    }
                }
            },
            _ => self.fail(RFail::Protocol),
        };
        proof {
            lemma_grows_prefix(t, self.trace@);
            self.lemma_owed_cmd(c);
        }
        c
    }

    /// The log generation was read: recover its records, and fail if a
    /// synced record is damaged or the epochs do not follow.
    fn on_log_read(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is LogRead,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let g = self.gen;
        let lg = FileId::Log(g);
        let ghost d0 = disk_of(self.d0@, self.trace@);
        let ghost io = self.pio();
    match r {
            Res::Data(v) => {
                self.record(Ghost(rv));
                proof {
                    lemma_keep(d0, IoV::Read(lg), rv, FileId::Manifest);
                    lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                }
                if g == u64::MAX {
                    return self.fail(RFail::Overflow);
                }
                let (recs, n) = recover(g, v.as_slice());
                let ghost d = disk_of(self.d0@, self.trace@);
                assert(d.files.contains_key(lg) && d.files[lg].data == v@);
                assert(log_recs(d, g) == records_view(recs@));
                // A valid block past where the records stop, framed when
                // more blocks were synced: a synced record is damaged.
                if let Some((j, m)) = tail_witness(g, v.as_slice(), n) {
                    assert(!blocks_tail_ok(g, disk_blocks(v@))) by {
                        reveal(blocks_tail_ok);
                        assert(block_valid(g, j, disk_blocks(v@)[j as int]));
                    }
                    return self.fail(RFail::LogCut(g, n, j, m));
                }
                assert(blocks_tail_ok(g, disk_blocks(v@))) by {
                    reveal(blocks_tail_ok);
                }
                if let Some(why) = next_epochs(&recs, self.epoch) {
                    return self.fail(why);
                }
                self.staged = None;
                self.recs = recs;
                self.bytes = Ghost(v@);
                self.nb = Ghost(n);
                self.issue(Io::Sync(lg), RPhase::LogSync)
            },
            Res::Err => self.fail_done(Ghost(rv), RFail::Io),
            _ => self.fail_done(Ghost(rv), RFail::Protocol),
        }
    }

    fn on_new(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is NewCreate || old(self).phase is NewSync || old(self).phase is NewSyncDir,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let g = self.gen;
        let lg = FileId::Log(g);
        let ghost d0 = disk_of(self.d0@, self.trace@);
        let ghost io = self.pio();
        match r {
            Res::Ok => {},
            Res::Err => return self.fail_done(Ghost(rv), RFail::Io),
            _ => return self.fail_done(Ghost(rv), RFail::Protocol),
        }
        self.record(Ghost(rv));
        match self.phase {
            RPhase::NewCreate => {
                proof {
                    lemma_keep(d0, IoV::Create(lg), rv, FileId::Manifest);
                    lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                }
                self.issue(Io::Sync(lg), RPhase::NewSync)
            },
            RPhase::NewSync => {
                proof {
                    lemma_keep(d0, IoV::Sync(lg), rv, FileId::Manifest);
                    lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                }
                self.issue(Io::SyncDir, RPhase::NewSyncDir)
            },
            _ => {
                proof {
                    lemma_keep(d0, IoV::SyncDir, rv, FileId::Manifest);
                    lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                }
                self.phase = RPhase::Gc;
                self.gc_start()
            },
        }
    }

    fn gc_start(&mut self) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is Gc,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@),
    {
        let dead = dead_files(&self.sb, &self.names);
        if !dead.is_empty() {
            self.dead = dead;
            self.idx = 0;
            if self.sb.seq > 0 {
                // Both slots name the superblock's files before a removal.
                let prev = Superblock {
                    seq: self.sb.seq - 1,
                    ckpt_epoch: self.sb.ckpt_epoch,
                    ckpt_id: self.sb.ckpt_id,
                    ckpt_blocks: self.sb.ckpt_blocks,
                    log_gen: self.sb.log_gen,
                };
                let off = (prev.seq % 2) * (SB_SLOT as u64);
                let img = slot_image(&prev);
                proof {
                    assert(prev == prev_sb(self.sb));
                    assert(off as int == (prev.seq % 2) as int * SB_SLOT as int);
                }
                self.issue(Io::WriteAt(FileId::Manifest, off, img), RPhase::SbWrite)
            } else {
                // Sequence number 0: the other slot holds no valid superblock.
                proof {
                    let m = disk_of(self.d0@, self.trace@).files[FileId::Manifest].durable;
                    lemma_slots_name(m, self.sb);
                    lemma_unnamed(m, self.sb, self.dead@[0]);
                }
                let f = self.dead[0];
                self.issue(Io::Remove(f), RPhase::Remove)
            }
        } else {
            proof {
                let d = disk_of(self.d0@, self.trace@);
                let s = rs(self.trace@);
                assert forall|f: FileId| newer(self.sb, self.gen, f) && !#[trigger] unborn(d, f) implies self.d0@.files.contains_key(f)
                    && !listed(s, f) by {
                    assert(kept(self.d0@, d, f));
                    match f {
                        FileId::Log(h) => assert(!listed(s, FileId::Log(h))),
                        _ => if listed(s, f) {
                            assert(self.names@.contains(f));
                            assert(dead@.contains(f));
                        },
                    }
                }
            }
            self.finish_ok()
        }
    }

    fn on_sb(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is SbWrite || old(self).phase is SbSync,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let ghost d0 = disk_of(self.d0@, self.trace@);
        let ghost lg = FileId::Log(self.gen);
        let ghost ck = FileId::Ckpt(self.sb.ckpt_id);
        let ghost mf = FileId::Manifest;
        match r {
            Res::Ok => {},
            Res::Err => return self.fail_done(Ghost(rv), RFail::Io),
            _ => return self.fail_done(Ghost(rv), RFail::Protocol),
        }
        let ghost io = self.pio();
        self.record(Ghost(rv));
        proof {
            lemma_keep(d0, io, rv, lg);
            lemma_keep(d0, io, rv, ck);
            lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
        }
        match self.phase {
            RPhase::SbWrite => {
                proof {
                    lemma_prev_write(d0.files[mf].data, self.sb);
                }
                self.issue(Io::Sync(FileId::Manifest), RPhase::SbSync)
            },
            _ => {
                proof {
                    let d1 = disk_of(self.d0@, self.trace@);
                    lemma_unnamed(d1.files[mf].durable, self.sb, self.dead@[0]);
                }
                let f = self.dead[0];
                self.issue(Io::Remove(f), RPhase::Remove)
            },
        }
    }

    fn on_gc(&mut self, r: Res) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is Remove || old(self).phase is GcSync,
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@).push(Fact::Done(old(self).pio(), r@)),
    {
        let ghost rv = r@;
        let ghost d0 = disk_of(self.d0@, self.trace@);
        let ghost lg = FileId::Log(self.gen);
        match r {
            Res::Ok => {},
            Res::Err => return self.fail_done(Ghost(rv), RFail::Io),
            _ => return self.fail_done(Ghost(rv), RFail::Protocol),
        }
        let ghost io = self.pio();
        self.record(Ghost(rv));
        match self.phase {
            RPhase::Remove => {
                proof {
                    let f = self.dead@[self.idx as int];
                    assert(!named(self.sb, f));
                    lemma_keep(d0, io, rv, FileId::Manifest);
                    lemma_keep(d0, io, rv, lg);
                    lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    let d1 = disk_of(self.d0@, self.trace@);
                    assert forall|j: int| 0 <= j <= self.idx implies !d1.files.contains_key(
                        #[trigger] self.dead@[j],
                    ) by {
                        if j < self.idx {
                            assert(!d0.files.contains_key(self.dead@[j]));
                        }
                    }
                }
                let n = self.dead.len();
                let i = self.idx + 1;
                if i < n {
                    self.idx = i;
                    proof {
                        let d1 = disk_of(self.d0@, self.trace@);
                        lemma_unnamed(d1.files[FileId::Manifest].durable, self.sb, self.dead@[i as int]);
                    }
                    let f = self.dead[i];
                    self.issue(Io::Remove(f), RPhase::Remove)
                } else {
                    self.issue(Io::SyncDir, RPhase::GcSync)
                }
            },
            _ => {
                proof {
                    lemma_keep(d0, io, rv, FileId::Manifest);
                    lemma_keep(d0, io, rv, lg);
                    lemma_kept_newer(self.d0@, d0, io, rv, self.sb, self.gen);
                    let d1 = disk_of(self.d0@, self.trace@);
                    let s = rs(self.trace@);
                    assert forall|f: FileId| newer(self.sb, self.gen, f) && !#[trigger] unborn(d1, f) implies self.d0@.files.contains_key(
                        f,
                    ) && !listed(s, f) by {
                        assert(kept(self.d0@, d1, f));
                        match f {
                            FileId::Log(h) => assert(!listed(s, FileId::Log(h))),
                            _ => if listed(s, f) {
                                assert(self.dead@.contains(f));
                                let j = choose|j: int| 0 <= j < self.dead@.len() && self.dead@[j] == f;
                                assert(!d0.files.contains_key(self.dead@[j]));
                            },
                        }
                    }
                }
                self.phase = RPhase::Gc;
                self.finish_ok()
            },
        }
    }

    fn finish_ok(&mut self) -> (c: RCmd)
        requires
            old(self).inv(),
            old(self).phase is Gc,
            clean(
                old(self).d0@,
                disk_of(old(self).d0@, old(self).trace@),
                rs(old(self).trace@),
                old(self).sb,
                old(self).gen,
            ),
        ensures
            final(self).inv(),
            grows(old(self).trace@, final(self).trace@),
            final(self).d0 == old(self).d0,
            r_cmd_ok(final(self).d0@, final(self).trace@, c),
            dones(final(self).trace@) == dones(old(self).trace@),
    {
        let ghost t0 = self.trace@;
        let ghost x = Fact::Recovered(self.sb, self.gen, self.epoch);
        proof {
            let d = disk_of(self.d0@, t0);
            assert(ckpt_start(d, self.sb));
            lemma_rpush(self.d0@, t0, x);
        }
        self.trace = Ghost(t0.push(x));
        self.phase = RPhase::Done;
        RCmd::Done(self.sb, self.gen, self.epoch)
    }
}

} // verus!
