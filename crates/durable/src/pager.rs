//! The page checkpointer: page writes, manifest switch, garbage collection.
//! It is built next to the checkpointer (`ckpt`), which it is to replace
//! (`backlog/pages-checkpoint.md`).
//!
//! The page file (`FileId::Pages`) is a sequence of 4 KiB blocks. Each
//! superblock has a page image: the blocks its tree reaches, each with its
//! bytes. The image of the next superblock is the current one, less the
//! blocks the request frees, plus the blocks it writes. One run per
//! `start(req)`: `WriteAt(Pages)` of each run of new blocks, `Sync(Pages)`,
//! `WriteAt(MANIFEST, slot, superblock)` with the slot chosen by the new
//! sequence number (`seq % 2`), `Sync(MANIFEST)`; then the new superblock
//! is current; `List`, `Remove` of every listed file the new superblock does
//! not name, `SyncDir`, and `Done(superblock)`.
//!
//! A run writes only blocks that neither the current superblock nor the one
//! before it reaches (`held`; at the start, every block of the page file),
//! so a block is reused only after a newer superblock is durable, and never
//! while a valid superblock in either manifest slot reaches it.
//!
//! The first failed IO ends the run (`Fail`). Before the manifest write the
//! caller may retry. A failed manifest write or sync leaves publication
//! uncertain and the machine refuses further runs until reopen. Cleanup
//! failures report the already published superblock. Retrying the page
//! writes after such a failure could overwrite the new image.
//!
//! A crash leaves the manifest naming the current superblock or the next
//! one, and the page file holding the page image of the one it names
//! (`pg_crash_inv`, `lemma_pages_survive`).
// Apart from `dead_files`, only spec and proof items come from `ckpt`,
// and rustc erases them.
use crate::ckpt::dead_files;
#[cfg(verus_keep_ghost)]
use crate::ckpt::*;
use crate::model::*;
use clank_wal::*;
use vstd::prelude::*;

verus! {

broadcast use clank_wal::codec::le::group_le;

pub enum PFail {
    /// Page IO failed before the manifest switch.
    Io,
    /// The manifest is durable. Only cleanup failed.
    Cleanup(Superblock),
    /// An event out of protocol, or a request the machine refuses (a driver
    /// bug).
    Protocol,
    /// Manifest write or sync failed. Reopen to resolve publication.
    Stuck,
}

pub enum PCmd {
    Idle,
    Io(Io),
    /// The run is complete; the manifest names this superblock.
    Done(Superblock),
    Fail(PFail),
}

pub enum PPhase {
    Idle,
    Write,
    Sync,
    MfWrite,
    MfSync,
    List,
    Remove,
    GcSync,
}

/// A page image: block number to the block's bytes.
pub type PImg = IMap<int, Seq<u8>>;

/// Block numbers a run may write are below this (256 TiB of pages).
pub const MAX_BLOCK: u64 = 0x10_0000_0000;

/// New pages: whole blocks from block `block` on.
pub struct PageRun {
    pub block: u64,
    pub bytes: Vec<u8>,
}

/// A checkpoint request.
pub struct PageReq {
    /// The epoch the pages reflect.
    pub epoch: u64,
    /// The first log generation to replay after them.
    pub log_gen: u64,
    /// The root the superblock names (opaque to this machine).
    pub root: u64,
    /// The new pages, in block order and apart.
    pub runs: Vec<PageRun>,
    /// The blocks of the current image the new one drops.
    pub frees: Vec<u64>,
}

/// A request, as the trace records it.
pub struct PReqV {
    pub epoch: u64,
    pub log_gen: u64,
    pub root: u64,
    pub img: PImg,
}

// ------------------------------------------------------------- runs

pub open spec fn runs_v(rs: Seq<PageRun>) -> Seq<(u64, Seq<u8>)> {
    Seq::new(rs.len(), |i: int| (rs[i].block, rs[i].bytes@))
}

/// The number of blocks of run `w`.
pub open spec fn nblk(w: (u64, Seq<u8>)) -> int {
    w.1.len() as int / BLOCK_SIZE as int
}

/// Run `w` writes block `b`.
pub open spec fn run_has(w: (u64, Seq<u8>), b: int) -> bool {
    w.0 <= b < w.0 + nblk(w)
}

/// The byte offset run `w` is written at.
pub open spec fn run_off(w: (u64, Seq<u8>)) -> u64 {
    (w.0 * BLOCK_SIZE) as u64
}

/// The blocks run `w` writes, each to its bytes.
pub open spec fn run_img(w: (u64, Seq<u8>)) -> PImg {
    IMap::new(
        |b: int| run_has(w, b),
        |b: int| w.1.subrange((b - w.0) * BLOCK_SIZE, (b - w.0 + 1) * BLOCK_SIZE),
    )
}

pub open spec fn runs_img(ws: Seq<(u64, Seq<u8>)>) -> PImg
    decreases ws.len(),
{
    if ws.len() == 0 {
        IMap::empty()
    } else {
        runs_img(ws.drop_last()).union_prefer_right(run_img(ws.last()))
    }
}

/// Each run is whole blocks below `MAX_BLOCK`, and the runs are in block
/// order and apart.
pub open spec fn runs_ok(ws: Seq<(u64, Seq<u8>)>) -> bool {
    &&& forall|i: int|
        0 <= i < ws.len() ==> {
            &&& (#[trigger] ws[i]).1.len() > 0
            &&& ws[i].1.len() % (BLOCK_SIZE as nat) == 0
            &&& ws[i].0 + nblk(ws[i]) <= MAX_BLOCK
        }
    &&& forall|i: int, j: int| 0 <= i < j < ws.len() ==> #[trigger] ws[i].0 + nblk(ws[i]) <= #[trigger] ws[j].0
}

/// The image after a run that frees `fs` and writes `ws`.
pub open spec fn next_img(cur: PImg, ws: Seq<(u64, Seq<u8>)>, fs: Seq<u64>) -> PImg {
    IMap::new(
        |b: int| (cur.dom().contains(b) && !fs.contains(b as u64)) || runs_img(ws).dom().contains(b),
        |b: int|
            if runs_img(ws).dom().contains(b) {
                runs_img(ws)[b]
            } else {
                cur[b]
            },
    )
}

// ------------------------------------------------------------- trace folds

/// The newest request.
pub open spec fn last_preq(t: Seq<Fact>) -> Option<PReqV>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else {
        match t.last() {
            Fact::PageRequest(e, lg, root, img) => Some(PReqV { epoch: e, log_gen: lg, root, img }),
            _ => last_preq(t.drop_last()),
        }
    }
}

/// The page image of the current superblock (`img0` at first).
pub open spec fn cur_img(img0: PImg, t: Seq<Fact>) -> PImg
    decreases t.len(),
{
    if t.len() == 0 {
        img0
    } else {
        match t.last() {
            Fact::Switched(_) => match last_preq(t.drop_last()) {
                Some(r) => r.img,
                None => img0,
            },
            _ => cur_img(img0, t.drop_last()),
        }
    }
}

/// The blocks of the superblock before the current one: at first every
/// block below `n0`, whatever reaches them.
pub open spec fn held(n0: nat, img0: PImg, t: Seq<Fact>) -> ISet<int>
    decreases t.len(),
{
    if t.len() == 0 {
        ISet::new(|b: int| 0 <= b < n0)
    } else {
        match t.last() {
            Fact::Switched(_) => cur_img(img0, t.drop_last()).dom(),
            _ => held(n0, img0, t.drop_last()),
        }
    }
}

/// A run is in progress and nothing failed since it started.
pub open spec fn prun_ok(t: Seq<Fact>) -> bool
    decreases t.len(),
{
    if t.len() == 0 {
        false
    } else {
        match t.last() {
            Fact::PageRequest(_, _, _, _) => true,
            x => !is_failure(x) && prun_ok(t.drop_last()),
        }
    }
}

/// A switch in this request, excluding all earlier publications.
pub open spec fn publication(t: Seq<Fact>) -> Option<Superblock>
    decreases t.len(),
{
    if t.len() == 0 { None } else {
        match t.last() {
            Fact::PageRequest(_, _, _, _) => None,
            Fact::Switched(s) => Some(s),
            _ => publication(t.drop_last()),
        }
    }
}

/// A manifest write was issued since the last switch.
pub open spec fn mf_dirty(t: Seq<Fact>) -> bool
    decreases t.len(),
{
    if t.len() == 0 {
        false
    } else {
        match t.last() {
            Fact::Switched(_) => false,
            Fact::Issue(IoV::WriteAt(FileId::Manifest, _, _)) => true,
            _ => mf_dirty(t.drop_last()),
        }
    }
}

/// The superblock a run for request `r` switches to.
pub open spec fn next_psb(cur: Superblock, r: PReqV) -> Superblock {
    Superblock { seq: (cur.seq + 1) as u64, ckpt_epoch: r.epoch, ckpt_id: r.root, ckpt_blocks: 0, log_gen: r.log_gen }
}

// ------------------------------------------------------------- page images on disk

/// Block `b` of file state `m` holds `v`, durably and currently, and no
/// pending write touches it.
pub open spec fn blk_clean(m: FileM, b: int, v: Seq<u8>) -> bool {
    &&& 0 <= b
    &&& (b + 1) * BLOCK_SIZE <= m.durable.len()
    &&& (b + 1) * BLOCK_SIZE <= m.data.len()
    &&& pg(m.durable, b) == v
    &&& pg(m.data, b) == v
    &&& forall|k: int| 0 <= k < m.pending.len() ==> !#[trigger] touches(m.pending[k], b)
}

/// The page file has a durable name and holds image `img` clean.
pub open spec fn pages_clean(d: DiskM, img: PImg) -> bool {
    &&& d.files.contains_key(FileId::Pages)
    &&& d.dnames.contains(FileId::Pages)
    &&& forall|b: int| #[trigger] img.dom().contains(b) ==> blk_clean(d.files[FileId::Pages], b, img[b])
}

/// The page file of crash image `c` holds image `img`.
pub open spec fn pages_hold(c: DiskM, img: PImg) -> bool {
    &&& c.files.contains_key(FileId::Pages)
    &&& forall|b: int| #[trigger]
        img.dom().contains(b) ==> {
            &&& 0 <= b
            &&& (b + 1) * BLOCK_SIZE <= c.files[FileId::Pages].data.len()
            &&& c.files[FileId::Pages].data.subrange(b * BLOCK_SIZE, (b + 1) * BLOCK_SIZE) == img[b]
        }
}

/// The start disk for superblock `s` with page image `img`: the manifest
/// durably names `s` with nothing pending, and the page file holds `img`
/// clean.
pub open spec fn pg_start(d: DiskM, s: Superblock, img: PImg) -> bool {
    &&& mf_names(d, s)
    &&& d.files[FileId::Manifest].data == d.files[FileId::Manifest].durable
    &&& pages_clean(d, img)
}

// ------------------------------------------------------------- safety

/// THE PAGE CHECKPOINTER'S SAFETY PROPERTIES. Fact `x` may follow trace
/// `t`, for a page checkpointer that started on disk `d0` with superblock
/// `sb0` current, its page image `img0`, and a page file of `n0` blocks.
///
/// * A request comes only when no manifest write was issued since the last
///   switch, with log generations from at least `cur.log_gen` and an epoch
///   of at least `cur.ckpt_epoch`.
/// * IO happens only during a run in which nothing failed yet.
/// * A page write touches no block of the current image or of the one
///   before it (`held`), and comes before the run's manifest write.
/// * The manifest is written only when the page file holds the request's
///   image clean, the request's log generation is at least `cur`'s, and
///   the manifest durably names `cur`; the write is the slot image of the
///   next superblock (`seq = cur.seq + 1`) at slot `seq % 2`.
/// * `Switched(s)` only when `s` is that superblock, the manifest durably
///   names it, and the page file holds its image clean.
/// * A file is removed only when the manifest durably names `cur` and
///   `cur` does not name the file: never the manifest or the page file,
///   never a log generation `>= cur.log_gen`.
/// * Nothing is opened, created or read.
/// * A completion is of the command issued just before it.
pub open spec fn pager_ok(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>, x: Fact) -> bool {
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let r = last_preq(t)->Some_0;
    match x {
        Fact::PageRequest(e, lg, _, _) => {
            &&& !mf_dirty(t)
            &&& cur.seq < u64::MAX
            &&& lg >= cur.log_gen
            &&& e >= cur.ckpt_epoch
        },
        Fact::Issue(io) => prun_ok(t) && last_preq(t) is Some && match io {
            IoV::WriteAt(f, off, b) => {
                ||| {
                    &&& f == FileId::Pages
                    &&& !mf_dirty(t)
                    &&& forall|q: int| #[trigger]
                        touches((off as int, b), q) ==> !cur_img(img0, t).dom().contains(q) && !held(
                            n0,
                            img0,
                            t,
                        ).contains(q)
                }
                ||| {
                    &&& f == FileId::Manifest
                    &&& pages_clean(d, r.img)
                    &&& cur.seq < u64::MAX
                    &&& r.log_gen >= cur.log_gen
                    &&& d.files.contains_key(f)
                    &&& d.dnames.contains(f)
                    &&& names_sb(d.files[f].durable, cur)
                    &&& off == (next_psb(cur, r).seq % 2) * SB_SLOT
                    &&& b == slot_bytes(next_psb(cur, r))
                }
            },
            IoV::Sync(f) => f == FileId::Pages || f == FileId::Manifest,
            IoV::SyncDir => true,
            IoV::List => true,
            IoV::Remove(f) => mf_names(d, cur) && !named(cur, f),
            _ => false,
        },
        Fact::Switched(s) => {
            &&& prun_ok(t)
            &&& last_preq(t) is Some
            &&& cur.seq < u64::MAX
            &&& s == next_psb(cur, r)
            &&& mf_names(d, s)
            &&& pages_clean(d, r.img)
        },
        Fact::Finished(s) => prun_ok(t) && s == cur && mf_names(d, s),
        Fact::Done(io, _) => t.len() > 0 && t.last() == Fact::Issue(io),
        Fact::Fail => true,
        _ => false,
    }
}

pub open spec fn pq(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg) -> spec_fn(Seq<Fact>, Fact) -> bool {
    |t: Seq<Fact>, x: Fact| pager_ok(sb0, d0, n0, img0, t, x)
}

pub open spec fn p_cmd_ok(t: Seq<Fact>, c: PCmd) -> bool {
    match c {
        PCmd::Idle => true,
        PCmd::Io(io) => t.len() > 0 && t.last() == Fact::Issue(io@),
        PCmd::Done(s) => t.len() > 0 && t.last() == Fact::Finished(s),
        PCmd::Fail(_) => !prun_ok(t),
    }
}

/// The folds after one more fact.
proof fn lemma_ppush(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>, x: Fact)
    ensures
        disk_of(d0, t.push(x)) == (match x {
            Fact::Done(io, r) => io_effect(disk_of(d0, t), io, r),
            _ => disk_of(d0, t),
        }),
        cur_sb(sb0, t.push(x)) == (match x {
            Fact::Switched(s) => s,
            _ => cur_sb(sb0, t),
        }),
        last_preq(t.push(x)) == (match x {
            Fact::PageRequest(e, lg, root, img) => Some(PReqV { epoch: e, log_gen: lg, root, img }),
            _ => last_preq(t),
        }),
        cur_img(img0, t.push(x)) == (match x {
            Fact::Switched(_) => match last_preq(t) {
                Some(r) => r.img,
                None => img0,
            },
            _ => cur_img(img0, t),
        }),
        held(n0, img0, t.push(x)) == (match x {
            Fact::Switched(_) => cur_img(img0, t).dom(),
            _ => held(n0, img0, t),
        }),
        prun_ok(t.push(x)) == (match x {
            Fact::PageRequest(_, _, _, _) => true,
            _ => !is_failure(x) && prun_ok(t),
        }),
        publication(t.push(x)) == (match x {
            Fact::PageRequest(_, _, _, _) => None,
            Fact::Switched(s) => Some(s),
            _ => publication(t),
        }),
        mf_dirty(t.push(x)) == (match x {
            Fact::Switched(_) => false,
            Fact::Issue(IoV::WriteAt(FileId::Manifest, _, _)) => true,
            _ => mf_dirty(t),
        }),
{
    assert(t.push(x).drop_last() =~= t);
    lemma_disk_push(d0, t, x);
}

// ------------------------------------------------------------- block lemmas

/// A write that does not touch page `q` leaves it, and shortens nothing.
pub proof fn lemma_write_untouched(d: Seq<u8>, w: (int, Seq<u8>), q: int)
    requires
        0 <= q,
        (q + 1) * BLOCK_SIZE <= d.len(),
        !touches(w, q),
    ensures
        write_into(d, w.0, w.1).len() >= d.len(),
        pg(write_into(d, w.0, w.1), q) == pg(d, q),
{
    assert(pg(write_into(d, w.0, w.1), q) =~= pg(d, q));
}

/// Applying writes that do not touch page `q` leaves it.
pub proof fn lemma_applied_untouched(d: Seq<u8>, ws: Seq<(int, Seq<u8>)>, keep: Set<int>, q: int)
    requires
        0 <= q,
        (q + 1) * BLOCK_SIZE <= d.len(),
        forall|j: int| 0 <= j < ws.len() ==> !#[trigger] touches(ws[j], q),
    ensures
        applied(d, ws, keep).len() >= d.len(),
        pg(applied(d, ws, keep), q) == pg(d, q),
    decreases ws.len(),
{
    if ws.len() > 0 {
        let w0 = ws.drop_last();
        assert forall|j: int| 0 <= j < w0.len() implies !#[trigger] touches(w0[j], q) by {
            assert(w0[j] == ws[j]);
        }
        lemma_applied_untouched(d, w0, keep, q);
        let v = applied(d, w0, keep);
        if keep.contains(ws.len() - 1) {
            assert(!touches(ws[ws.len() - 1], q));
            lemma_write_untouched(v, ws.last(), q);
        }
    }
}

/// A completed command keeps image `img` clean, unless it writes a block
/// of it, or reads, creates or removes the page file.
pub proof fn lemma_clean_step(d: DiskM, io: IoV, r: ResV, img: PImg)
    requires
        pages_clean(d, img),
        !(r is Err) ==> match io {
            IoV::Open(f) => f != FileId::Pages,
            IoV::Read(f) => f != FileId::Pages,
            IoV::Create(f) => f != FileId::Pages,
            IoV::Remove(f) => f != FileId::Pages,
            IoV::WriteAt(f, off, b) => f == FileId::Pages ==> forall|q: int| #[trigger]
                img.dom().contains(q) ==> !touches((off as int, b), q),
            _ => true,
        },
    ensures
        pages_clean(io_effect(d, io, r), img),
{
    let f = FileId::Pages;
    let d2 = io_effect(d, io, r);
    if !(r is Err) {
        if io_file(io) != Some(f) {
            lemma_keep(d, io, r, f);
        } else if io is WriteAt {
            let m = d.files[f];
            let m2 = d2.files[f];
            let w = (io->WriteAt_1 as int, io->WriteAt_2);
            assert(m2.pending == m.pending.push(w));
            assert forall|q: int| #[trigger] img.dom().contains(q) implies blk_clean(m2, q, img[q]) by {
                lemma_write_untouched(m.data, w, q);
                assert forall|k: int| 0 <= k < m2.pending.len() implies !#[trigger] touches(m2.pending[k], q) by {
                    if k < m.pending.len() {
                        assert(m2.pending[k] == m.pending[k]);
                    }
                }
            }
        } else if io is Sync {
            let m2 = d2.files[f];
            assert forall|q: int| #[trigger] img.dom().contains(q) implies blk_clean(m2, q, img[q]) by {
                assert(m2.pending.len() == 0);
            }
        }
    }
}

/// THE PAGE FILE CRASH LEMMA. A crash image of a page file that holds
/// `img` clean holds `img`.
pub proof fn lemma_pages_crash(m: FileM, img: PImg, c: Seq<u8>)
    requires
        forall|b: int| #[trigger] img.dom().contains(b) ==> blk_clean(m, b, img[b]),
        crash_file(FileId::Pages, m, c),
    ensures
        forall|b: int| #[trigger]
            img.dom().contains(b) ==> {
                &&& 0 <= b
                &&& (b + 1) * BLOCK_SIZE <= c.len()
                &&& c.subrange(b * BLOCK_SIZE, (b + 1) * BLOCK_SIZE) == img[b]
            },
{
    let f = FileId::Pages;
    assert forall|b: int| #[trigger] img.dom().contains(b) implies {
        &&& 0 <= b
        &&& (b + 1) * BLOCK_SIZE <= c.len()
        &&& c.subrange(b * BLOCK_SIZE, (b + 1) * BLOCK_SIZE) == img[b]
    } by {
        assert(blk_clean(m, b, img[b]));
        let p = c.subrange(b * BLOCK_SIZE, (b + 1) * BLOCK_SIZE);
        assert(crash_page(f, m, b, p));
        assert(!(exists|k: int| 0 <= k < m.pending.len() && #[trigger] touches(m.pending[k], b)));
        let keep = choose|keep: Set<int>|
            #![trigger applied(m.durable, m.pending, keep)]
            key(f, p) == key(f, pg(applied(m.durable, m.pending, keep), b));
        lemma_applied_untouched(m.durable, m.pending, keep, b);
    }
}

// ------------------------------------------------------------- crash invariant

/// Superblock `o` may be in the manifest's other slot while `cur` is
/// current: the next one of the newest request, whose image the page file
/// holds clean.
pub open spec fn pstaged(d: DiskM, t: Seq<Fact>, cur: Superblock, o: Superblock) -> bool {
    &&& last_preq(t) is Some
    &&& cur.seq < u64::MAX
    &&& o == next_psb(cur, last_preq(t)->Some_0)
    &&& o.log_gen >= cur.log_gen
    &&& pages_clean(d, last_preq(t)->Some_0.img)
}

/// THE PAGE CHECKPOINTER'S CRASH INVARIANT, for trace `t`: the manifest
/// has a durable name and holds the current superblock `cur` in its slot
/// (`mf_file`); what its other slot holds, in any form, is older than
/// `cur`, or, once the run's manifest write is issued, `pstaged`; and the
/// page file holds `cur`'s image clean.
pub open spec fn pg_crash_inv(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>) -> bool {
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let m = d.files[FileId::Manifest];
    &&& d.files.contains_key(FileId::Manifest)
    &&& d.dnames.contains(FileId::Manifest)
    &&& mf_file(m, cur)
    &&& forall|o: Superblock| #[trigger]
        in_slot(m, 1 - (cur.seq % 2) as int, o) ==> o.seq < cur.seq || (mf_dirty(t) && pstaged(d, t, cur, o))
    &&& pages_clean(d, cur_img(img0, t))
}

proof fn lemma_slot_head(s: Superblock)
    ensures
        slot_bytes(s).len() == SB_SLOT,
        slot_bytes(s).subrange(0, SB_SIZE as int) == enc_superblock(s),
{
    lemma_sb_layout(s);
    assert(slot_bytes(s).subrange(0, SB_SIZE as int) =~= enc_superblock(s));
}

/// A completion keeps the manifest part of the crash invariant.
proof fn lemma_pg_mf_done(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>, x: Fact)
    requires
        pg_crash_inv(sb0, d0, n0, img0, t),
        t.len() > 0,
        t.last() == Fact::Issue(x->Done_0),
        pager_ok(sb0, d0, n0, img0, t.drop_last(), t.last()),
        x is Done,
    ensures
        ({
            let d2 = disk_of(d0, t.push(x));
            let cur = cur_sb(sb0, t);
            let m2 = d2.files[FileId::Manifest];
            &&& d2.files.contains_key(FileId::Manifest)
            &&& d2.dnames.contains(FileId::Manifest)
            &&& mf_file(m2, cur)
            &&& forall|o: Superblock| #[trigger]
                in_slot(m2, 1 - (cur.seq % 2) as int, o) ==> o.seq < cur.seq || in_slot(
                    disk_of(d0, t).files[FileId::Manifest],
                    1 - (cur.seq % 2) as int,
                    o,
                ) || (o == next_psb(cur, last_preq(t)->Some_0) && io_file(x->Done_0) == Some(FileId::Manifest)
                    && x->Done_0 is WriteAt && !(x->Done_1 is Err))
        }),
{
    let io = x->Done_0;
    let r = x->Done_1;
    let t1 = t.drop_last();
    assert(t1.push(t.last()) =~= t);
    lemma_ppush(sb0, d0, n0, img0, t1, t.last());
    lemma_ppush(sb0, d0, n0, img0, t, x);
    let d = disk_of(d0, t);
    let d2 = io_effect(d, io, r);
    let cur = cur_sb(sb0, t);
    let k = (cur.seq % 2) as int;
    let mf = FileId::Manifest;
    let m = d.files[mf];
    let m2 = d2.files[mf];
    let rq = last_preq(t)->Some_0;
    let nx = next_psb(cur, rq);
    lemma_slot_head(nx);
    if r is Err {
        assert(d2 == d);
    } else if io_file(io) != Some(mf) {
        lemma_keep(d, io, r, mf);
    } else if io is WriteAt {
        let off = io->WriteAt_1 as int;
        let b = io->WriteAt_2;
        assert(off == (1 - k) * SB_SLOT);
        lemma_write_outside(m.data, off, b, k * SB_SLOT, SB_SIZE as int);
        assert forall|j: int| 0 <= j < m2.pending.len() implies (#[trigger] m2.pending[j]).0 == (1 - k) * SB_SLOT
            && m2.pending[j].1.len() == SB_SLOT by {
            if j < m.pending.len() {
                assert(m2.pending[j] == m.pending[j]);
            } else {
                assert(m2.pending[j] == (off, b));
            }
        }
        assert(mf_file(m2, cur));
        assert forall|o: Superblock| #[trigger] in_slot(m2, 1 - k, o) implies o.seq < cur.seq || in_slot(
            m,
            1 - k,
            o,
        ) || o == nx by {
            lemma_write_within(m.data, off, b, off, SB_SIZE as int);
            if slot_sb(m2.data, 1 - k, o) {
                lemma_sb_inj(o, nx);
            }
            if exists|j: int|
                0 <= j < m2.pending.len() && (#[trigger] m2.pending[j]).1.subrange(0, SB_SIZE as int)
                    == enc_superblock(o) {
                let j = choose|j: int|
                    0 <= j < m2.pending.len() && (#[trigger] m2.pending[j]).1.subrange(0, SB_SIZE as int)
                        == enc_superblock(o);
                if j == m.pending.len() {
                    assert(m2.pending[j] == (off, b));
                    lemma_sb_inj(o, nx);
                } else {
                    assert(m2.pending[j] == m.pending[j]);
                }
            }
        }
    } else {
        assert(io is Sync);
        assert(mf_file(m2, cur));
        assert forall|o: Superblock| #[trigger] in_slot(m2, 1 - k, o) implies in_slot(m, 1 - k, o) by {
            assert(slot_sb(m.data, 1 - k, o));
        }
    }
}

/// A completion keeps the crash invariant.
proof fn lemma_pg_crash_done(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>, x: Fact)
    requires
        pg_crash_inv(sb0, d0, n0, img0, t),
        every(t, pq(sb0, d0, n0, img0)),
        pager_ok(sb0, d0, n0, img0, t, x),
        x is Done,
    ensures
        pg_crash_inv(sb0, d0, n0, img0, t.push(x)),
{
    let io = x->Done_0;
    let r = x->Done_1;
    let t2 = t.push(x);
    let t1 = t.drop_last();
    let d = disk_of(d0, t);
    let d2 = io_effect(d, io, r);
    let cur = cur_sb(sb0, t);
    let k = (cur.seq % 2) as int;
    let mf = FileId::Manifest;
    let m = d.files[mf];
    let m2 = d2.files[mf];
    let rq = last_preq(t)->Some_0;
    let nx = next_psb(cur, rq);
    lemma_ppush(sb0, d0, n0, img0, t, x);
    assert(t1.push(Fact::Issue(io)) =~= t);
    crate::compose::lemma_every_pop(t1, Fact::Issue(io), pq(sb0, d0, n0, img0));
    assert(pager_ok(sb0, d0, n0, img0, t1, Fact::Issue(io)));
    lemma_ppush(sb0, d0, n0, img0, t1, Fact::Issue(io));
    lemma_pg_mf_done(sb0, d0, n0, img0, t, x);
    let pw = !(r is Err) && io is WriteAt && io->WriteAt_0 == FileId::Pages;
    // The current image.
    lemma_clean_step(d, io, r, cur_img(img0, t));
    // What the manifest's other slot holds.
    assert forall|o: Superblock| #[trigger] in_slot(m2, 1 - k, o) implies o.seq < cur.seq || (mf_dirty(t2)
        && pstaged(d2, t2, cur, o)) by {
        if !(o.seq < cur.seq) {
            if in_slot(m, 1 - k, o) {
                assert(mf_dirty(t) && pstaged(d, t, cur, o));
                assert(!pw);
                lemma_clean_step(d, io, r, rq.img);
            } else {
                assert(o == nx);
                assert(pages_clean(d, rq.img));
                lemma_clean_step(d, io, r, rq.img);
            }
        }
    }
}

/// Any step keeps the crash invariant.
proof fn lemma_pg_crash_step(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>, x: Fact)
    requires
        pg_crash_inv(sb0, d0, n0, img0, t),
        every(t, pq(sb0, d0, n0, img0)),
        pager_ok(sb0, d0, n0, img0, t, x),
    ensures
        pg_crash_inv(sb0, d0, n0, img0, t.push(x)),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let k = (cur.seq % 2) as int;
    let m = d.files[FileId::Manifest];
    lemma_ppush(sb0, d0, n0, img0, t, x);
    if x is Done {
        lemma_pg_crash_done(sb0, d0, n0, img0, t, x);
    } else if x is Switched {
        let s = x->Switched_0;
        assert(m.data == m.durable);
        assert forall|o: Superblock| #[trigger] in_slot(m, 1 - (s.seq % 2) as int, o) implies o.seq < s.seq by {
            assert(slot_sb(m.durable, 1 - (s.seq % 2) as int, o));
        }
    }
}

/// THE PAGE CHECKPOINTER'S CRASH INVARIANT holds for every trace its safety
/// properties allow, from a start disk.
pub proof fn lemma_pg_crash(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>)
    requires
        pg_start(d0, sb0, img0),
        every(t, pq(sb0, d0, n0, img0)),
    ensures
        pg_crash_inv(sb0, d0, n0, img0, t),
    decreases t.len(),
{
    if t.len() == 0 {
        let m = d0.files[FileId::Manifest];
        assert forall|o: Superblock| #[trigger] in_slot(m, 1 - (sb0.seq % 2) as int, o) implies o.seq
            < sb0.seq by {
            assert(slot_sb(m.durable, 1 - (sb0.seq % 2) as int, o));
        }
    } else {
        let t1 = t.drop_last();
        assert(t1.push(t.last()) =~= t);
        crate::compose::lemma_every_pop(t1, t.last(), pq(sb0, d0, n0, img0));
        lemma_pg_crash(sb0, d0, n0, img0, t1);
        lemma_pg_crash_step(sb0, d0, n0, img0, t1, t.last());
    }
}

/// THE PAGES SURVIVE. After a crash at any point of a trace the page
/// checkpointer's safety properties allow, the manifest names a
/// superblock; each one it names is the current one, with the current
/// page image in the page file, or the next one of the newest request,
/// with that request's page image in the page file.
pub proof fn lemma_pages_survive(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>, c: DiskM)
    requires
        pg_start(d0, sb0, img0),
        every(t, pq(sb0, d0, n0, img0)),
        crash_disk(disk_of(d0, t), c),
    ensures
        c.files.contains_key(FileId::Manifest),
        exists|s: Superblock| #[trigger] names_sb(c.files[FileId::Manifest].data, s),
        forall|s: Superblock| #[trigger]
            names_sb(c.files[FileId::Manifest].data, s) ==> {
                ||| s == cur_sb(sb0, t) && pages_hold(c, cur_img(img0, t))
                ||| {
                    &&& last_preq(t) is Some
                    &&& s == next_psb(cur_sb(sb0, t), last_preq(t)->Some_0)
                    &&& s.log_gen >= cur_sb(sb0, t).log_gen
                    &&& pages_hold(c, last_preq(t)->Some_0.img)
                }
            },
{
    lemma_pg_crash(sb0, d0, n0, img0, t);
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let mf = FileId::Manifest;
    let pf = FileId::Pages;
    assert(c.files.contains_key(mf));
    assert(c.files.contains_key(pf));
    let cm = c.files[mf].data;
    let cp = c.files[pf].data;
    assert(crash_file(mf, d.files[mf], cm));
    assert(crash_file(pf, d.files[pf], cp));
    lemma_mf_crash(d.files[mf], cur, cm);
    lemma_pages_crash(d.files[pf], cur_img(img0, t), cp);
    if last_preq(t) is Some {
        let rq = last_preq(t)->Some_0;
        if pages_clean(d, rq.img) {
            lemma_pages_crash(d.files[pf], rq.img, cp);
        }
    }
}

// ------------------------------------------------------------- run lemmas

/// Bitmap `v` has every block of `s` set.
pub open spec fn covers(v: Seq<bool>, s: ISet<int>) -> bool {
    forall|b: int| #[trigger] s.contains(b) ==> 0 <= b < v.len() && v[b]
}

/// File contents `m` hold the blocks of runs `ws[lo..]`.
pub open spec fn written(m: Seq<u8>, ws: Seq<(u64, Seq<u8>)>, lo: int) -> bool {
    forall|j: int, b: int|
        lo <= j < ws.len() && #[trigger] run_has(ws[j], b) ==> {
            &&& (b + 1) * BLOCK_SIZE <= m.len()
            &&& pg(m, b) == run_img(ws[j])[b]
        }
}

/// No run of `ws` has a block of `cur` or of `held`.
pub open spec fn runs_free(ws: Seq<(u64, Seq<u8>)>, cur: ISet<int>, held: ISet<int>) -> bool {
    forall|j: int, b: int| 0 <= j < ws.len() && #[trigger] run_has(ws[j], b) ==> !cur.contains(b) && !held.contains(b)
}

/// `rs` are the first runs of `ws`.
pub open spec fn unwritten(rs: Seq<PageRun>, ws: Seq<(u64, Seq<u8>)>) -> bool {
    &&& rs.len() <= ws.len()
    &&& forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).block == ws[i].0 && rs[i].bytes@ == ws[i].1
}

/// The write of run `w` touches exactly its blocks.
proof fn lemma_run_touches(w: (u64, Seq<u8>), q: int)
    requires
        w.1.len() % (BLOCK_SIZE as nat) == 0,
        w.0 + nblk(w) <= MAX_BLOCK,
    ensures
        run_off(w) as int == w.0 * BLOCK_SIZE,
        w.1.len() == nblk(w) * BLOCK_SIZE,
        touches((run_off(w) as int, w.1), q) == run_has(w, q),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w.1.len() as int, BLOCK_SIZE as int);
}

/// After the write of run `w`, the file holds its blocks.
proof fn lemma_run_write(m: Seq<u8>, w: (u64, Seq<u8>), b: int)
    requires
        w.1.len() % (BLOCK_SIZE as nat) == 0,
        w.0 + nblk(w) <= MAX_BLOCK,
        run_has(w, b),
    ensures
        (b + 1) * BLOCK_SIZE <= write_into(m, run_off(w) as int, w.1).len(),
        pg(write_into(m, run_off(w) as int, w.1), b) == run_img(w)[b],
{
    lemma_run_touches(w, b);
    let off = run_off(w) as int;
    let a = b * BLOCK_SIZE;
    lemma_write_within(m, off, w.1, a, BLOCK_SIZE as int);
    let m2 = write_into(m, off, w.1);
    assert(pg(m2, b) =~= m2.subrange(a, a + BLOCK_SIZE));
    assert(run_img(w).dom().contains(b));
}

proof fn lemma_runs_ok_drop(ws: Seq<(u64, Seq<u8>)>)
    requires
        runs_ok(ws),
        ws.len() > 0,
    ensures
        runs_ok(ws.drop_last()),
{
    let w0 = ws.drop_last();
    assert forall|i: int| 0 <= i < w0.len() implies {
        &&& (#[trigger] w0[i]).1.len() > 0
        &&& w0[i].1.len() % (BLOCK_SIZE as nat) == 0
        &&& w0[i].0 + nblk(w0[i]) <= MAX_BLOCK
    } by {
        assert(w0[i] == ws[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < w0.len() implies #[trigger] w0[i].0 + nblk(w0[i]) <= #[trigger] w0[j].0 by {
        assert(w0[i] == ws[i]);
        assert(w0[j] == ws[j]);
    }
}

/// A block of a run is in the runs' image, with that run's bytes.
proof fn lemma_runs_img(ws: Seq<(u64, Seq<u8>)>, j: int, b: int)
    requires
        runs_ok(ws),
        0 <= j < ws.len(),
        run_has(ws[j], b),
    ensures
        runs_img(ws).dom().contains(b),
        runs_img(ws)[b] == run_img(ws[j])[b],
    decreases ws.len(),
{
    let w0 = ws.drop_last();
    let l = ws.last();
    assert(run_img(ws[j]).dom().contains(b));
    if j < ws.len() - 1 {
        lemma_runs_ok_drop(ws);
        assert(w0[j] == ws[j]);
        lemma_runs_img(w0, j, b);
        assert(ws[j].0 + nblk(ws[j]) <= ws[ws.len() - 1].0);
        assert(!run_img(l).dom().contains(b));
    }
}

/// A block of the runs' image is a block of one of the runs.
proof fn lemma_runs_dom(ws: Seq<(u64, Seq<u8>)>, b: int) -> (j: int)
    requires
        runs_img(ws).dom().contains(b),
    ensures
        0 <= j < ws.len(),
        run_has(ws[j], b),
    decreases ws.len(),
{
    if ws.len() == 0 {
        assert(!runs_img(ws).dom().contains(b));
        0
    } else if run_has(ws.last(), b) {
        ws.len() - 1
    } else {
        let w0 = ws.drop_last();
        assert(!run_img(ws.last()).dom().contains(b));
        let j = lemma_runs_dom(w0, b);
        assert(w0[j] == ws[j]);
        j
    }
}

/// The write of run `ws[k]` keeps the runs after it and adds its own.
proof fn lemma_written_step(m: Seq<u8>, ws: Seq<(u64, Seq<u8>)>, k: int)
    requires
        runs_ok(ws),
        0 <= k < ws.len(),
        written(m, ws, k + 1),
    ensures
        written(write_into(m, run_off(ws[k]) as int, ws[k].1), ws, k),
{
    let w = ws[k];
    let m2 = write_into(m, run_off(w) as int, w.1);
    assert forall|j: int, b: int| k <= j < ws.len() && #[trigger] run_has(ws[j], b) implies {
        &&& (b + 1) * BLOCK_SIZE <= m2.len()
        &&& pg(m2, b) == run_img(ws[j])[b]
    } by {
        if j == k {
            lemma_run_write(m, w, b);
        } else {
            assert(ws[k].0 + nblk(ws[k]) <= ws[j].0);
            lemma_run_touches(w, b);
            lemma_write_untouched(m, (run_off(w) as int, w.1), b);
        }
    }
}

/// Once the runs are written and the page file synced, it holds the next
/// image clean.
proof fn lemma_runs_clean(d: DiskM, cur: PImg, ws: Seq<(u64, Seq<u8>)>, fs: Seq<u64>)
    requires
        pages_clean(d, cur),
        runs_ok(ws),
        written(d.files[FileId::Pages].data, ws, 0),
        d.files[FileId::Pages].pending.len() == 0,
        d.files[FileId::Pages].durable == d.files[FileId::Pages].data,
    ensures
        pages_clean(d, next_img(cur, ws, fs)),
{
    let m = d.files[FileId::Pages];
    let img = next_img(cur, ws, fs);
    assert forall|b: int| #[trigger] img.dom().contains(b) implies blk_clean(m, b, img[b]) by {
        if runs_img(ws).dom().contains(b) {
            let j = lemma_runs_dom(ws, b);
            lemma_runs_img(ws, j, b);
            assert(run_has(ws[j], b));
        } else {
            assert(cur.dom().contains(b));
            assert(blk_clean(m, b, cur[b]));
        }
    }
}

/// With no manifest write since the last switch, the manifest durably
/// names the current superblock.
proof fn lemma_mf_cur(sb0: Superblock, d0: DiskM, n0: nat, img0: PImg, t: Seq<Fact>)
    requires
        pg_crash_inv(sb0, d0, n0, img0, t),
        !mf_dirty(t),
    ensures
        names_sb(disk_of(d0, t).files[FileId::Manifest].durable, cur_sb(sb0, t)),
{
    let m = disk_of(d0, t).files[FileId::Manifest];
    let cur = cur_sb(sb0, t);
    assert forall|o: Superblock| #[trigger] slot_sb(m.durable, 1 - (cur.seq % 2) as int, o) implies o.seq
        < cur.seq by {
        assert(in_slot(m, 1 - (cur.seq % 2) as int, o));
    }
}

/// The slot image of `nx` written into the other slot of a manifest that
/// holds `cur` in its slot leaves one that names `nx`.
proof fn lemma_mf_next(m: Seq<u8>, cur: Superblock, nx: Superblock)
    requires
        m.len() >= 2 * SB_SLOT,
        slot_sb(m, (cur.seq % 2) as int, cur),
        nx.seq == cur.seq + 1,
    ensures
        names_sb(write_into(m, (nx.seq % 2) as int * SB_SLOT, slot_bytes(nx)), nx),
{
    let k = (cur.seq % 2) as int;
    let k2 = (nx.seq % 2) as int;
    let b = slot_bytes(nx);
    let off = k2 * SB_SLOT;
    lemma_slot_head(nx);
    lemma_write_within(m, off, b, off, SB_SIZE as int);
    lemma_write_outside(m, off, b, k * SB_SLOT, SB_SIZE as int);
    let m2 = write_into(m, off, b);
    assert(slot_sb(m2, k2, nx));
    assert(slot_sb(m2, k, cur));
    assert forall|o: Superblock| #[trigger] slot_sb(m2, 1 - k2, o) implies o.seq < nx.seq by {
        lemma_sb_inj(o, cur);
    }
}

// ------------------------------------------------------------- bitmaps

/// `n` set bits.
fn all_set(n: usize) -> (v: Vec<bool>)
    ensures
        v@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] v@[i],
{
    let mut v: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] v@[j],
        decreases n - i,
    {
        v.push(true);
        i += 1;
    }
    v
}

/// Bit `b` of `v` (unset past its end).
fn bit(v: &[bool], b: u64) -> (r: bool)
    ensures
        r == (b < v@.len() && v@[b as int]),
{
    if b < v.len() as u64 {
        v[b as usize]
    } else {
        false
    }
}

/// `cur` with the blocks of `frees` cleared, then the blocks of `runs` set.
fn next_bits(cur: &[bool], runs: &[PageRun], frees: &[u64]) -> (v: Vec<bool>)
    requires
        runs_ok(runs_v(runs@)),
        forall|j: int| 0 <= j < runs@.len() ==> #[trigger] runs@[j].block + nblk(runs_v(runs@)[j]) <= usize::MAX,
    ensures
        forall|b: int|
            0 <= b < cur@.len() && #[trigger] cur@[b] && !frees@.contains(b as u64) ==> b < v@.len() && v@[b],
        forall|j: int, b: int|
            0 <= j < runs@.len() && #[trigger] run_has(runs_v(runs@)[j], b) ==> 0 <= b < v@.len() && v@[b],
{
    let ghost ws = runs_v(runs@);
    let mut v: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < cur.len()
        invariant
            i <= cur@.len(),
            v@ == cur@.take(i as int),
        decreases cur@.len() - i,
    {
        v.push(cur[i]);
        i += 1;
        proof {
            assert(v@ =~= cur@.take(i as int));
        }
    }
    assert(v@ =~= cur@);
    let mut i: usize = 0;
    while i < frees.len()
        invariant
            i <= frees@.len(),
            v@.len() == cur@.len(),
            forall|b: int|
                0 <= b < cur@.len() && #[trigger] cur@[b] && (forall|k: int| 0 <= k < i ==> frees@[k] as int != b)
                    ==> v@[b],
        decreases frees@.len() - i,
    {
        let f = frees[i];
        if f < v.len() as u64 {
            v.set(f as usize, false);
        }
        i += 1;
        proof {
            assert forall|b: int|
                0 <= b < cur@.len() && #[trigger] cur@[b] && (forall|k: int| 0 <= k < i ==> frees@[k] as int != b)
                    implies v@[b] by {
                assert(frees@[i - 1] as int != b);
            }
        }
    }
    let mut i: usize = 0;
    while i < runs.len()
        invariant
            ws == runs_v(runs@),
            runs_ok(ws),
            forall|j: int| 0 <= j < runs@.len() ==> #[trigger] runs@[j].block + nblk(runs_v(runs@)[j]) <= usize::MAX,
            i <= runs@.len(),
            v@.len() >= cur@.len(),
            forall|b: int|
                0 <= b < cur@.len() && #[trigger] cur@[b] && (forall|k: int| 0 <= k < frees@.len() ==> frees@[k] as int != b)
                    ==> v@[b],
            forall|j: int, b: int| 0 <= j < i && #[trigger] run_has(ws[j], b) ==> 0 <= b < v@.len() && v@[b],
        decreases runs@.len() - i,
    {
        let run = &runs[i];
        let ghost w = ws[i as int];
        proof {
            assert(w == (runs@[i as int].block, runs@[i as int].bytes@));
            assert(runs@[i as int].block + nblk(runs_v(runs@)[i as int]) <= usize::MAX);
        }
        let n = (run.bytes.len() / BLOCK_SIZE) as u64;
        let start = run.block;
        let end = start + n;
        let endu = end as usize;
        while v.len() < endu
            invariant
                i < ws.len(),
                v@.len() >= cur@.len(),
                forall|q: int|
                    0 <= q < cur@.len() && #[trigger] cur@[q] && (forall|k: int|
                        0 <= k < frees@.len() ==> frees@[k] as int != q) ==> v@[q],
                forall|j: int, q: int| 0 <= j < i && #[trigger] run_has(ws[j], q) ==> 0 <= q < v@.len() && v@[q],
            decreases endu - v@.len(),
        {
            v.push(false);
        }
        let mut b = start;
        while b < end
            invariant
                i < ws.len(),
                start == w.0,
                end == w.0 + nblk(w),
                end <= v@.len(),
                end <= usize::MAX,
                start <= b <= end,
                v@.len() >= cur@.len(),
                forall|q: int|
                    0 <= q < cur@.len() && #[trigger] cur@[q] && (forall|k: int|
                        0 <= k < frees@.len() ==> frees@[k] as int != q) ==> v@[q],
                forall|j: int, q: int| 0 <= j < i && #[trigger] run_has(ws[j], q) ==> 0 <= q < v@.len() && v@[q],
                forall|q: int| start <= q < b ==> #[trigger] v@[q],
            decreases end - b,
        {
            let ghost v0 = v@;
            v.set(b as usize, true);
            proof {
                assert forall|q: int| start <= q < b + 1 implies #[trigger] v@[q] by {
                    if q < b {
                        assert(v@[q] == v0[q]);
                    }
                }
            }
            b += 1;
        }
        i += 1;
        proof {
            assert forall|j: int, q: int| 0 <= j < i && #[trigger] run_has(ws[j], q) implies 0 <= q < v@.len()
                && v@[q] by {
                if j == i - 1 {
                    assert(w.0 <= q < w.0 + nblk(w));
                    assert(v@[q]);
                }
            }
        }
    }
    proof {
        assert forall|b: int|
            0 <= b < cur@.len() && #[trigger] cur@[b] && !frees@.contains(b as u64) implies b < v@.len() && v@[b] by {
            assert forall|k: int| 0 <= k < frees@.len() implies frees@[k] as int != b by {
                if frees@[k] as int == b {
                    assert(frees@[k] == b as u64);
                }
            }
        }
    }
    v
}

/// A conservative mask of blocks that cannot be written. A prefix
/// keeps even skipped and logically freed blocks protected on disk.
enum Coverage {
    Prefix(usize),
    Bitmap(Vec<bool>),
}

impl View for Coverage {
    type V = Seq<bool>;

    closed spec fn view(&self) -> Seq<bool> {
        match self {
            Self::Prefix(end) => Seq::new(*end as nat, |_: int| true),
            Self::Bitmap(bits) => bits@,
        }
    }
}

impl Coverage {
    fn initial(n: usize, append: bool) -> (v: Self)
        ensures
            v@.len() == n,
            forall|i: int| 0 <= i < n ==> #[trigger] v@[i],
    {
        if append { Self::Prefix(n) } else { Self::Bitmap(all_set(n)) }
    }

    fn contains(&self, b: u64) -> (r: bool)
        ensures r == (b < self@.len() && self@[b as int]),
    {
        match self {
            Self::Prefix(end) => b < *end as u64,
            Self::Bitmap(bits) => bit(bits, b),
        }
    }

    fn next(&self, runs: &[PageRun], frees: &[u64]) -> (v: Self)
        requires
            runs_ok(runs_v(runs@)),
            forall|j: int| 0 <= j < runs@.len() ==> #[trigger] runs@[j].block + nblk(runs_v(runs@)[j]) <= usize::MAX,
        ensures
            forall|b: int|
                0 <= b < self@.len() && #[trigger] self@[b] && !frees@.contains(b as u64) ==> b < v@.len() && v@[b],
            forall|j: int, b: int|
                0 <= j < runs@.len() && #[trigger] run_has(runs_v(runs@)[j], b) ==> 0 <= b < v@.len() && v@[b],
    {
        match self {
            Self::Bitmap(bits) => Self::Bitmap(next_bits(bits, runs, frees)),
            Self::Prefix(end) => {
                if runs.is_empty() { return Self::Prefix(*end); }
                // Runs are ordered and disjoint. Only the last can
                // determine the new exclusive end.
                let i = runs.len() - 1;
                let last = &runs[i];
                let ghost ws = runs_v(runs@);
                proof {
                    assert(ws[i as int] == (last.block, last.bytes@));
                    assert(runs@[i as int].block + nblk(ws[i as int]) <= usize::MAX);
                }
                let after = last.block + (last.bytes.len() / BLOCK_SIZE) as u64;
                let v = Self::Prefix(if after > *end as u64 { after as usize } else { *end });
                assert forall|j: int, b: int|
                    0 <= j < runs@.len() && #[trigger] run_has(ws[j], b) implies 0 <= b < v@.len() && v@[b] by {
                    if j < i { assert(ws[j].0 + nblk(ws[j]) <= ws[i as int].0); }
                }
                v
            },
        }
    }
}

// ------------------------------------------------------------- the machine

/// The page checkpointer.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct Pager {
    cur: Superblock,
    phase: PPhase,
    /// A manifest write was issued since the last switch (`mf_dirty`).
    dirty: bool,
    /// The superblock this run switches to.
    next: Superblock,
    /// Every block of the current superblock's image is set.
    in_cur: Coverage,
    /// Every block of the image before it is set (`held`).
    in_prev: Coverage,
    /// Every block of the run's image is set.
    in_next: Coverage,
    /// The run's page runs not yet written; the last one is next.
    runs: Vec<PageRun>,
    /// Files to remove, and the next one.
    dead: Vec<FileId>,
    idx: usize,
    trace: Ghost<Seq<Fact>>,
    d0: Ghost<DiskM>,
    sb0: Ghost<Superblock>,
    n0: Ghost<nat>,
    img0: Ghost<PImg>,
    io: Ghost<IoV>,
    /// The run's page runs and frees, as requested.
    ws: Ghost<Seq<(u64, Seq<u8>)>>,
    fs: Ghost<Seq<u64>>,
}

impl Pager {
    pub closed spec fn trace(&self) -> Seq<Fact> {
        self.trace@
    }

    pub closed spec fn d0(&self) -> DiskM {
        self.d0@
    }

    pub closed spec fn sb0(&self) -> Superblock {
        self.sb0@
    }

    pub closed spec fn n0(&self) -> nat {
        self.n0@
    }

    pub closed spec fn img0(&self) -> PImg {
        self.img0@
    }

    closed spec fn base_inv(&self) -> bool {
        let t = self.trace@;
        &&& every(t, pq(self.sb0@, self.d0@, self.n0@, self.img0@))
        &&& pg_start(self.d0@, self.sb0@, self.img0@)
        &&& pg_crash_inv(self.sb0@, self.d0@, self.n0@, self.img0@, t)
        &&& self.cur == cur_sb(self.sb0@, t)
        &&& self.dirty == mf_dirty(t)
        &&& covers(self.in_cur@, cur_img(self.img0@, t).dom())
        &&& covers(self.in_prev@, held(self.n0@, self.img0@, t))
    }

    closed spec fn pre_switch(&self) -> bool {
        ||| self.phase is Write
        ||| self.phase is Sync
        ||| self.phase is MfWrite
        ||| self.phase is MfSync
    }

    /// What holds through a run until its switch.
    closed spec fn run_facts(&self) -> bool {
        let t = self.trace@;
        let r = last_preq(t)->Some_0;
        let ws = self.ws@;
        &&& prun_ok(t)
        &&& last_preq(t) is Some
        &&& self.cur.seq < u64::MAX
        &&& self.next == next_psb(self.cur, r)
        &&& r.log_gen >= self.cur.log_gen
        &&& r.img == next_img(cur_img(self.img0@, t), ws, self.fs@)
        &&& runs_ok(ws)
        &&& runs_free(ws, cur_img(self.img0@, t).dom(), held(self.n0@, self.img0@, t))
        &&& covers(self.in_next@, r.img.dom())
    }

    closed spec fn run_inv(&self) -> bool {
        let t = self.trace@;
        let d = disk_of(self.d0@, t);
        let r = last_preq(t)->Some_0;
        let ws = self.ws@;
        let pf = FileId::Pages;
        let mf = FileId::Manifest;
        &&& prun_ok(t)
        &&& last_preq(t) is Some
        &&& t.len() > 0
        &&& t.last() == Fact::Issue(self.io@)
        &&& (self.pre_switch() ==> self.run_facts())
        &&& (!self.pre_switch() ==> {
            &&& publication(t) == Some(self.cur)
            &&& mf_names(d, self.cur)
            &&& forall|j: int| 0 <= j < self.dead@.len() ==> !named(self.cur, #[trigger] self.dead@[j])
        })
        &&& match self.phase {
            PPhase::Idle => true,
            PPhase::Write => {
                let k = self.runs@.len() as int;
                &&& !self.dirty
                &&& k < ws.len()
                &&& unwritten(self.runs@, ws)
                &&& self.io@ == IoV::WriteAt(pf, run_off(ws[k]), ws[k].1)
                &&& written(d.files[pf].data, ws, k + 1)
            },
            PPhase::Sync => {
                &&& !self.dirty
                &&& self.io@ == IoV::Sync(pf)
                &&& written(d.files[pf].data, ws, 0)
            },
            PPhase::MfWrite => {
                &&& self.dirty
                &&& self.io@ == IoV::WriteAt(
                    mf,
                    ((self.next.seq % 2) as int * SB_SLOT as int) as u64,
                    slot_bytes(self.next),
                )
                &&& pages_clean(d, r.img)
            },
            PPhase::MfSync => {
                &&& self.dirty
                &&& self.io@ == IoV::Sync(mf)
                &&& pages_clean(d, r.img)
                &&& names_sb(d.files[mf].data, self.next)
            },
            PPhase::List => self.io@ == IoV::List,
            PPhase::Remove => self.idx < self.dead@.len() && self.io@ == IoV::Remove(self.dead@[self.idx as int]),
            PPhase::GcSync => self.io@ == IoV::SyncDir,
        }
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.base_inv()
        &&& !(self.phase is Idle) ==> self.run_inv()
    }

    pub closed spec fn idle(&self) -> bool {
        self.phase is Idle
    }

    /// The outstanding IO command, if any: issued, its completion not yet
    /// recorded.
    pub closed spec fn owed(&self) -> Option<IoV> {
        if self.phase is Idle {
            None
        } else {
            Some(self.io@)
        }
    }

    /// Start with superblock `cur` current, its page image `img0`, and a
    /// page file of `n0` blocks, which holds every block of `img0`.
    pub fn new(cur: Superblock, n0: usize, d0: Ghost<DiskM>, img0: Ghost<PImg>) -> (p: Self)
        requires
            pg_start(d0@, cur, img0@),
            forall|b: int| #[trigger] img0@.dom().contains(b) ==> 0 <= b < n0,
        ensures
            p.inv(),
            p.idle(),
            p.trace() == Seq::<Fact>::empty(),
            p.d0() == d0@,
            p.sb0() == cur,
            p.n0() == n0 as nat,
            p.img0() == img0@,
    {
        Self::build(cur, n0, false, d0, img0)
    }

    /// Keep a constant-size protection mask for append-only allocation.
    /// On reopen use the entire file length in blocks rounded up, including
    /// skipped, fallback-only and torn blocks. The proof needs only the
    /// current image to fit. Protecting all prior addresses needs this
    /// stronger initialization by the caller.
    /// No later checkpoint may reuse a skipped or freed block below
    /// the end of a successfully published image. A failed page write
    /// before the manifest switch can still be retried.
    pub fn append_only(cur: Superblock, n0: usize, d0: Ghost<DiskM>, img0: Ghost<PImg>) -> (p: Self)
        requires
            pg_start(d0@, cur, img0@),
            forall|b: int| #[trigger] img0@.dom().contains(b) ==> 0 <= b < n0,
        ensures
            p.inv(),
            p.idle(),
            p.trace() == Seq::<Fact>::empty(),
            p.d0() == d0@,
            p.sb0() == cur,
            p.n0() == n0 as nat,
            p.img0() == img0@,
    {
        Self::build(cur, n0, true, d0, img0)
    }

    fn build(cur: Superblock, n0: usize, append: bool, d0: Ghost<DiskM>, img0: Ghost<PImg>) -> (p: Self)
        requires
            pg_start(d0@, cur, img0@),
            forall|b: int| #[trigger] img0@.dom().contains(b) ==> 0 <= b < n0,
        ensures
            p.inv(),
            p.idle(),
            p.trace() == Seq::<Fact>::empty(),
            p.d0() == d0@,
            p.sb0() == cur,
            p.n0() == n0 as nat,
            p.img0() == img0@,
    {
        let p = Pager {
            cur,
            phase: PPhase::Idle,
            dirty: false,
            next: cur,
            in_cur: Coverage::initial(n0, append),
            in_prev: Coverage::initial(n0, append),
            in_next: Coverage::Prefix(0),
            runs: Vec::new(),
            dead: Vec::new(),
            idx: 0,
            trace: Ghost(Seq::empty()),
            d0,
            sb0: Ghost(cur),
            n0: Ghost(n0 as nat),
            img0,
            io: Ghost(IoV::List),
            ws: Ghost(Seq::empty()),
            fs: Ghost(Seq::empty()),
        };
        proof {
            lemma_pg_crash(cur, d0@, n0 as nat, img0@, Seq::empty());
        }
        p
    }

    /// The current superblock.
    pub fn cur(&self) -> (s: Superblock)
        requires
            self.inv(),
        ensures
            s == cur_sb(self.sb0(), self.trace()),
    {
        self.cur
    }

    pub fn is_idle(&self) -> (b: bool)
        ensures
            b == self.idle(),
    {
        matches!(self.phase, PPhase::Idle)
    }

    /// Record fact `x` (not a request or a switch).
    fn push(&mut self, Ghost(x): Ghost<Fact>)
        requires
            old(self).base_inv(),
            pager_ok(old(self).sb0@, old(self).d0@, old(self).n0@, old(self).img0@, old(self).trace@, x),
            !(x is Switched),
            !(x is PageRequest),
        ensures
            final(self).trace@ == old(self).trace@.push(x),
            final(self).cur == old(self).cur,
            final(self).phase == old(self).phase,
            final(self).dirty == old(self).dirty,
            final(self).next == old(self).next,
            final(self).in_cur == old(self).in_cur,
            final(self).in_prev == old(self).in_prev,
            final(self).in_next == old(self).in_next,
            final(self).runs == old(self).runs,
            final(self).dead == old(self).dead,
            final(self).idx == old(self).idx,
            final(self).d0 == old(self).d0,
            final(self).sb0 == old(self).sb0,
            final(self).n0 == old(self).n0,
            final(self).img0 == old(self).img0,
            final(self).io == old(self).io,
            final(self).ws == old(self).ws,
            final(self).fs == old(self).fs,
            every(final(self).trace@, pq(final(self).sb0@, final(self).d0@, final(self).n0@, final(self).img0@)),
            pg_start(final(self).d0@, final(self).sb0@, final(self).img0@),
            pg_crash_inv(final(self).sb0@, final(self).d0@, final(self).n0@, final(self).img0@, final(self).trace@),
            final(self).cur == cur_sb(final(self).sb0@, final(self).trace@),
            covers(final(self).in_cur@, cur_img(final(self).img0@, final(self).trace@).dom()),
            covers(final(self).in_prev@, held(final(self).n0@, final(self).img0@, final(self).trace@)),
            disk_of(final(self).d0@, final(self).trace@) == (match x {
                Fact::Done(io, r) => io_effect(disk_of(old(self).d0@, old(self).trace@), io, r),
                _ => disk_of(old(self).d0@, old(self).trace@),
            }),
            publication(final(self).trace@) == publication(old(self).trace@),
            last_preq(final(self).trace@) == last_preq(old(self).trace@),
            cur_img(final(self).img0@, final(self).trace@) == cur_img(old(self).img0@, old(self).trace@),
            held(final(self).n0@, final(self).img0@, final(self).trace@) == held(
                old(self).n0@,
                old(self).img0@,
                old(self).trace@,
            ),
            prun_ok(final(self).trace@) == (!is_failure(x) && prun_ok(old(self).trace@)),
            mf_dirty(final(self).trace@) == (match x {
                Fact::Issue(IoV::WriteAt(FileId::Manifest, _, _)) => true,
                _ => mf_dirty(old(self).trace@),
            }),
    {
        proof {
            lemma_ppush(self.sb0@, self.d0@, self.n0@, self.img0@, self.trace@, x);
            lemma_every_push(self.trace@, x, pq(self.sb0@, self.d0@, self.n0@, self.img0@));
            lemma_pg_crash_step(self.sb0@, self.d0@, self.n0@, self.img0@, self.trace@, x);
        }
        self.trace = Ghost(self.trace@.push(x));
    }

    fn fail(&mut self, why: PFail) -> (c: PCmd)
        requires
            old(self).base_inv(),
        ensures
            final(self).inv(),
            final(self).idle(),
            final(self).trace@ == old(self).trace@.push(Fact::Fail),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            final(self).n0() == old(self).n0(),
            final(self).img0() == old(self).img0(),
            p_cmd_ok(final(self).trace(), c),
            c == PCmd::Fail(why),
    {
        self.push(Ghost(Fact::Fail));
        self.phase = PPhase::Idle;
        PCmd::Fail(why)
    }

    /// Issue `io` and enter `phase` (the caller proves the new state).
    fn issue(&mut self, io: Io, phase: PPhase) -> (c: PCmd)
        requires
            old(self).base_inv(),
            pager_ok(old(self).sb0@, old(self).d0@, old(self).n0@, old(self).img0@, old(self).trace@, Fact::Issue(io@)),
        ensures
            final(self).trace@ == old(self).trace@.push(Fact::Issue(io@)),
            final(self).cur == old(self).cur,
            final(self).phase == phase,
            final(self).next == old(self).next,
            final(self).in_cur == old(self).in_cur,
            final(self).in_prev == old(self).in_prev,
            final(self).in_next == old(self).in_next,
            final(self).runs == old(self).runs,
            final(self).dead == old(self).dead,
            final(self).idx == old(self).idx,
            final(self).d0 == old(self).d0,
            final(self).sb0 == old(self).sb0,
            final(self).n0 == old(self).n0,
            final(self).img0 == old(self).img0,
            final(self).ws == old(self).ws,
            final(self).fs == old(self).fs,
            final(self).io@ == io@,
            final(self).base_inv(),
            final(self).dirty == (old(self).dirty || (io@ is WriteAt && io@->WriteAt_0 == FileId::Manifest)),
            disk_of(final(self).d0@, final(self).trace@) == disk_of(old(self).d0@, old(self).trace@),
            publication(final(self).trace@) == publication(old(self).trace@),
            last_preq(final(self).trace@) == last_preq(old(self).trace@),
            cur_img(final(self).img0@, final(self).trace@) == cur_img(old(self).img0@, old(self).trace@),
            held(final(self).n0@, final(self).img0@, final(self).trace@) == held(
                old(self).n0@,
                old(self).img0@,
                old(self).trace@,
            ),
            prun_ok(final(self).trace@) == prun_ok(old(self).trace@),
            c == PCmd::Io(io),
    {
        let ghost v = io@;
        let mfw = matches!(&io, Io::WriteAt(FileId::Manifest, _, _));
        self.push(Ghost(Fact::Issue(v)));
        if mfw {
            self.dirty = true;
        }
        self.phase = phase;
        self.io = Ghost(v);
        PCmd::Io(io)
    }

    /// Issue the write of the last run not yet written, or, with none left,
    /// the page file's sync.
    fn next_write(&mut self) -> (c: PCmd)
        requires
            old(self).base_inv(),
            old(self).run_facts(),
            !old(self).dirty,
            unwritten(old(self).runs@, old(self).ws@),
            written(
                disk_of(old(self).d0@, old(self).trace@).files[FileId::Pages].data,
                old(self).ws@,
                old(self).runs@.len() as int,
            ),
        ensures
            final(self).inv(),
            final(self).trace@ == old(self).trace@.push(Fact::Issue(final(self).io@)),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            final(self).n0() == old(self).n0(),
            final(self).img0() == old(self).img0(),
            c is Io,
            p_cmd_ok(final(self).trace(), c),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t = self.trace@;
        let ghost ws = self.ws@;
        let ghost cs = cur_img(self.img0@, t).dom();
        let ghost hs = held(self.n0@, self.img0@, t);
        match self.runs.pop() {
            Some(run) => {
                let ghost k = self.runs@.len() as int;
                proof {
                    assert(old(self).runs@[k] == run);
                    assert(run.block == ws[k].0 && run.bytes@ == ws[k].1);
                    lemma_run_touches(ws[k], 0);
                }
                let off = run.block * (BLOCK_SIZE as u64);
                let io = Io::WriteAt(FileId::Pages, off, run.bytes);
                proof {
                    assert(off == run_off(ws[k]));
                    assert forall|q: int| #[trigger] touches((off as int, ws[k].1), q) implies !cs.contains(q)
                        && !hs.contains(q) by {
                        lemma_run_touches(ws[k], q);
                    }
                    assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t, Fact::Issue(io@)));
                }
                let c = self.issue(io, PPhase::Write);
                proof {
                    assert forall|i: int| 0 <= i < self.runs@.len() implies (#[trigger] self.runs@[i]).block
                        == ws[i].0 && self.runs@[i].bytes@ == ws[i].1 by {
                        assert(self.runs@[i] == old(self).runs@[i]);
                    }
                }
                c
            },
            None => {
                let io = Io::Sync(FileId::Pages);
                proof {
                    assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t, Fact::Issue(io@)));
                }
                self.issue(io, PPhase::Sync)
            },
        }
    }

    /// Whether `runs` are whole blocks, in block order and apart, end below
    /// `MAX_BLOCK` and `usize::MAX`, and have no block of the current image
    /// or of the one before it.
    fn check_runs(&self, runs: &[PageRun]) -> (ok: bool)
        requires
            self.base_inv(),
        ensures
            ok ==> runs_ok(runs_v(runs@)),
            ok ==> runs_free(
                runs_v(runs@),
                cur_img(self.img0@, self.trace@).dom(),
                held(self.n0@, self.img0@, self.trace@),
            ),
            ok ==> forall|j: int|
                0 <= j < runs@.len() ==> #[trigger] runs@[j].block + nblk(runs_v(runs@)[j]) <= usize::MAX,
    {
        let ghost ws = runs_v(runs@);
        let ghost cs = cur_img(self.img0@, self.trace@).dom();
        let ghost hs = held(self.n0@, self.img0@, self.trace@);
        let mut end: u64 = 0;
        let mut i: usize = 0;
        while i < runs.len()
            invariant
                self.base_inv(),
                ws == runs_v(runs@),
                cs == cur_img(self.img0@, self.trace@).dom(),
                hs == held(self.n0@, self.img0@, self.trace@),
                i <= runs@.len(),
                end <= MAX_BLOCK,
                end <= usize::MAX,
                forall|j: int|
                    0 <= j < i ==> {
                        &&& (#[trigger] ws[j]).1.len() > 0
                        &&& ws[j].1.len() % (BLOCK_SIZE as nat) == 0
                        &&& ws[j].0 + nblk(ws[j]) <= end
                    },
                forall|j1: int, j2: int| 0 <= j1 < j2 < i ==> #[trigger] ws[j1].0 + nblk(ws[j1]) <= #[trigger] ws[j2].0,
                forall|j: int, b: int| 0 <= j < i && #[trigger] run_has(ws[j], b) ==> !cs.contains(b) && !hs.contains(b),
            decreases runs@.len() - i,
        {
            let run = &runs[i];
            let ghost w = ws[i as int];
            let len = run.bytes.len();
            let rem = len % BLOCK_SIZE;
            if len == 0 || rem != 0 || run.block < end || run.block > MAX_BLOCK || run.block
                > usize::MAX as u64 {
                return false;
            }
            let n = (len / BLOCK_SIZE) as u64;
            if n > MAX_BLOCK - run.block || n > usize::MAX as u64 - run.block {
                return false;
            }
            let e = run.block + n;
            let mut b = run.block;
            while b < e
                invariant
                    self.base_inv(),
                    cs == cur_img(self.img0@, self.trace@).dom(),
                    hs == held(self.n0@, self.img0@, self.trace@),
                    run.block <= b <= e,
                    forall|q: int| run.block <= q < b ==> !#[trigger] cs.contains(q) && !hs.contains(q),
                decreases e - b,
            {
                if self.in_cur.contains(b) || self.in_prev.contains(b) {
                    return false;
                }
                proof {
                    assert(!cs.contains(b as int));
                    assert(!hs.contains(b as int));
                }
                b += 1;
            }
            proof {
                assert(w.0 == run.block && w.1 == run.bytes@);
                assert(nblk(w) == n);
            }
            end = run.block + n;
            i += 1;
            proof {
                assert forall|j: int| 0 <= j < i implies {
                    &&& (#[trigger] ws[j]).1.len() > 0
                    &&& ws[j].1.len() % (BLOCK_SIZE as nat) == 0
                    &&& ws[j].0 + nblk(ws[j]) <= end
                } by {}
                assert forall|j1: int, j2: int| 0 <= j1 < j2 < i implies #[trigger] ws[j1].0 + nblk(ws[j1])
                    <= #[trigger] ws[j2].0 by {}
                assert forall|j: int, q: int| 0 <= j < i && #[trigger] run_has(ws[j], q) implies !cs.contains(q)
                    && !hs.contains(q) by {}
            }
        }
        proof {
            assert forall|j: int| 0 <= j < runs@.len() implies #[trigger] runs@[j].block + nblk(runs_v(runs@)[j])
                <= usize::MAX by {
                assert(ws[j].0 + nblk(ws[j]) <= end);
            }
        }
        true
    }

    /// Start a run: write the new pages of `req`, switch the manifest to a
    /// superblock naming its root, and remove the files it does not name.
    /// A request while a run is in progress, or whose runs are not whole
    /// blocks in order and apart, or touch a block the current or the
    /// previous superblock reaches, is out of protocol. After a run that
    /// failed at or after its manifest write, every request is refused
    /// (`Stuck`).
    pub fn start(&mut self, req: PageReq) -> (c: PCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            final(self).n0() == old(self).n0(),
            final(self).img0() == old(self).img0(),
            p_cmd_ok(final(self).trace(), c),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t00 = self.trace@;
        if !matches!(self.phase, PPhase::Idle) {
            let c = self.fail(PFail::Protocol);
            proof {
                assert(self.trace@.take(t00.len() as int) =~= t00);
            }
            return c;
        }
        if self.dirty {
            let c = self.fail(PFail::Stuck);
            proof {
                assert(self.trace@.take(t00.len() as int) =~= t00);
            }
            return c;
        }
        if self.cur.seq == u64::MAX || req.log_gen < self.cur.log_gen || req.epoch < self.cur.ckpt_epoch
            || !self.check_runs(&req.runs) {
            let c = self.fail(PFail::Protocol);
            proof {
                assert(self.trace@.take(t00.len() as int) =~= t00);
            }
            return c;
        }
        let (epoch, log_gen, root, runs, frees) = (req.epoch, req.log_gen, req.root, req.runs, req.frees);
        let in_next = self.in_cur.next(&runs, &frees);
        let ghost t0 = self.trace@;
        let ghost ws = runs_v(runs@);
        let ghost cur_i = cur_img(self.img0@, t0);
        let ghost img = next_img(cur_i, ws, frees@);
        let ghost x = Fact::PageRequest(epoch, log_gen, root, img);
        proof {
            assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t0, x));
            lemma_ppush(self.sb0@, self.d0@, self.n0@, self.img0@, t0, x);
            lemma_every_push(t0, x, pq(self.sb0@, self.d0@, self.n0@, self.img0@));
            lemma_pg_crash_step(self.sb0@, self.d0@, self.n0@, self.img0@, t0, x);
        }
        self.trace = Ghost(t0.push(x));
        self.next = Superblock {
            seq: self.cur.seq + 1,
            ckpt_epoch: epoch,
            ckpt_id: root,
            ckpt_blocks: 0,
            log_gen,
        };
        self.in_next = in_next;
        self.runs = runs;
        self.dead = Vec::new();
        self.idx = 0;
        self.ws = Ghost(ws);
        self.fs = Ghost(frees@);
        proof {
            assert forall|b: int| #[trigger] img.dom().contains(b) implies 0 <= b < self.in_next@.len()
                && self.in_next@[b] by {
                if runs_img(ws).dom().contains(b) {
                    let j = lemma_runs_dom(ws, b);
                } else {
                    assert(cur_i.dom().contains(b));
                    assert(self.in_cur@[b]);
                }
            }
            assert forall|i: int| 0 <= i < self.runs@.len() implies (#[trigger] self.runs@[i]).block == ws[i].0
                && self.runs@[i].bytes@ == ws[i].1 by {}
        }
        let c = self.next_write();
        proof {
            assert(self.trace@.take(t00.len() as int) =~= t00);
        }
        c
    }

    /// The outstanding IO command completed with `r`.
    pub fn io_done(&mut self, r: Res) -> (c: PCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            final(self).n0() == old(self).n0(),
            final(self).img0() == old(self).img0(),
            p_cmd_ok(final(self).trace(), c),
            c matches PCmd::Fail(PFail::Cleanup(s)) ==> {
                &&& publication(final(self).trace()) == Some(s)
                &&& s == cur_sb(final(self).sb0(), final(self).trace())
                &&& mf_names(disk_of(final(self).d0(), final(self).trace()), s)
            },
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t00 = self.trace@;
        let c = self.io_done_inner(r);
        proof {
            assert(t00.is_prefix_of(self.trace@));
        }
        c
    }

    fn io_done_inner(&mut self, r: Res) -> (c: PCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).trace@.len() >= old(self).trace@.len(),
            final(self).trace@.take(old(self).trace@.len() as int) == old(self).trace@,
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            final(self).n0() == old(self).n0(),
            final(self).img0() == old(self).img0(),
            p_cmd_ok(final(self).trace(), c),
            c matches PCmd::Fail(PFail::Cleanup(s)) ==> {
                &&& publication(final(self).trace()) == Some(s)
                &&& s == cur_sb(final(self).sb0(), final(self).trace())
                &&& mf_names(disk_of(final(self).d0(), final(self).trace()), s)
            },
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t00 = self.trace@;
        if matches!(self.phase, PPhase::Idle) {
            let c = self.fail(PFail::Protocol);
            proof {
                assert(self.trace@.take(t00.len() as int) =~= t00);
            }
            return c;
        }
        let is_list = matches!(self.phase, PPhase::List);
        let mut names: Vec<FileId> = Vec::new();
        let mut ok = false;
        let ghost mut rv = ResV::Err;
        match r {
            Res::Ok if !is_list => {
                ok = true;
                proof {
                    rv = ResV::Ok;
                }
            },
            Res::Names(v, _other) if is_list => {
                ok = true;
                proof {
                    rv = ResV::Names(v@, _other);
                }
                names = v;
            },
            _ => {},
        }
        let ghost t0 = self.trace@;
        let ghost dk0 = disk_of(self.d0@, t0);
        let ghost io = self.io@;
        let ghost rq = last_preq(t0)->Some_0;
        let ghost ws = self.ws@;
        let ghost ci = cur_img(self.img0@, t0);
        let ghost pf = FileId::Pages;
        let ghost mf = FileId::Manifest;
        let ghost x = Fact::Done(io, rv);
        self.push(Ghost(x));
        let ghost t1 = self.trace@;
        let ghost dk1 = disk_of(self.d0@, t1);
        proof {
            assert(t1.take(t00.len() as int) =~= t00);
            assert(dk1 == io_effect(dk0, io, rv));
        }
        if !ok {
            let cleanup = matches!(self.phase, PPhase::List | PPhase::Remove | PPhase::GcSync);
            self.phase = PPhase::Idle;
            proof {
                assert(is_failure(x));
            }
            if self.dirty {
                return PCmd::Fail(PFail::Stuck);
            }
            if cleanup {
                proof {
                    lemma_ppush(self.sb0@, self.d0@, self.n0@, self.img0@, t0, x);
                    assert(publication(t1) == Some(self.cur));
                    assert(mf_names(dk1, self.cur));
                }
                return PCmd::Fail(PFail::Cleanup(self.cur));
            }
            return PCmd::Fail(PFail::Io);
        }
        proof {
            assert(!is_failure(x));
            assert(prun_ok(t1));
            assert(dk0.files.contains_key(pf));
        }
        let c = match self.phase {
            PPhase::Write => {
                proof {
                    let k = self.runs@.len() as int;
                    lemma_written_step(dk0.files[pf].data, ws, k);
                    assert(dk1.files[pf].data == write_into(dk0.files[pf].data, run_off(ws[k]) as int, ws[k].1));
                }
                self.next_write()
            },
            PPhase::Sync => {
                proof {
                    assert(dk1.files[pf].data == dk0.files[pf].data);
                    lemma_runs_clean(dk1, ci, ws, self.fs@);
                    lemma_mf_cur(self.sb0@, self.d0@, self.n0@, self.img0@, t1);
                }
                let off = (self.next.seq % 2) * (SB_SLOT as u64);
                let img = slot_image(&self.next);
                let io2 = Io::WriteAt(FileId::Manifest, off, img);
                proof {
                    assert(off as int == (self.next.seq % 2) as int * SB_SLOT as int);
                    assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t1, Fact::Issue(io2@)));
                }
                self.issue(io2, PPhase::MfWrite)
            },
            PPhase::MfWrite => {
                proof {
                    lemma_mf_next(dk0.files[mf].data, self.cur, self.next);
                    lemma_clean_step(dk0, io, rv, rq.img);
                }
                self.issue(Io::Sync(FileId::Manifest), PPhase::MfSync)
            },
            PPhase::MfSync => {
                let ghost nx = self.next;
                let ghost y = Fact::Switched(nx);
                proof {
                    lemma_clean_step(dk0, io, rv, rq.img);
                    assert(mf_names(dk1, nx));
                    assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t1, y));
                    lemma_ppush(self.sb0@, self.d0@, self.n0@, self.img0@, t1, y);
                    lemma_every_push(t1, y, pq(self.sb0@, self.d0@, self.n0@, self.img0@));
                    lemma_pg_crash_step(self.sb0@, self.d0@, self.n0@, self.img0@, t1, y);
                }
                self.trace = Ghost(self.trace@.push(y));
                self.cur = self.next;
                self.dirty = false;
                core::mem::swap(&mut self.in_prev, &mut self.in_cur);
                core::mem::swap(&mut self.in_cur, &mut self.in_next);
                self.dead = Vec::new();
                proof {
                    let t2 = self.trace@;
                    assert(t2.take(t00.len() as int) =~= t00);
                    assert(disk_of(self.d0@, t2) == dk1);
                }
                self.issue(Io::List, PPhase::List)
            },
            PPhase::List => {
                let dead = dead_files(&self.cur, &names);
                self.dead = dead;
                self.idx = 0;
                if !self.dead.is_empty() {
                    let f = self.dead[0];
                    let io2 = Io::Remove(f);
                    proof {
                        assert(!named(self.cur, self.dead@[0]));
                        assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t1, Fact::Issue(io2@)));
                    }
                    self.issue(io2, PPhase::Remove)
                } else {
                    self.issue(Io::SyncDir, PPhase::GcSync)
                }
            },
            PPhase::Remove => {
                proof {
                    let f = self.dead@[self.idx as int];
                    assert(!named(self.cur, f));
                    assert(f != mf);
                    assert(dk1.files[mf] == dk0.files[mf]);
                    assert(mf_names(dk1, self.cur));
                }
                let n = self.dead.len();
                self.idx += 1;
                if self.idx < n {
                    let f = self.dead[self.idx];
                    let io2 = Io::Remove(f);
                    proof {
                        assert(!named(self.cur, self.dead@[self.idx as int]));
                        assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t1, Fact::Issue(io2@)));
                    }
                    self.issue(io2, PPhase::Remove)
                } else {
                    self.issue(Io::SyncDir, PPhase::GcSync)
                }
            },
            PPhase::GcSync => {
                let ghost y = Fact::Finished(self.cur);
                proof {
                    assert(mf_names(dk1, self.cur));
                    assert(pager_ok(self.sb0@, self.d0@, self.n0@, self.img0@, t1, y));
                }
                self.push(Ghost(y));
                self.phase = PPhase::Idle;
                PCmd::Done(self.cur)
            },
            PPhase::Idle => {
                proof {
                    assert(false);
                }
                PCmd::Idle
            },
        };
        proof {
            assert(self.trace@.take(t00.len() as int) =~= t00);
        }
        c
    }
}

} // verus!
