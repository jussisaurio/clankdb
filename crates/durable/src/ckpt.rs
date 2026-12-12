//! The checkpointer: checkpoint file, manifest switch, garbage collection.
//!
//! A streamed run reserves an id, creates a fresh file, then appends one
//! framed record per write. Seal records a request for the completed image.
//! Buffered callers can also request an image up front with `start`.
//! Both paths continue with `Sync(ckpt id)`,
//! `SyncDir`, `WriteAt(MANIFEST, slot, superblock)` with the slot chosen by
//! the new sequence number (`seq % 2`), `Sync(MANIFEST)`; then the new
//! superblock is current; `List`, `Remove` of every listed file the new
//! superblock does not name, `SyncDir`, and `Done(superblock)`.
//!
//! The first failed IO ends the run (`Fail`); the machine stays usable and
//! the next run starts over with a fresh checkpoint id. Checkpoint ids must
//! increase from run to run.
//!
//! A crash leaves the manifest naming the current superblock or the next
//! one, each with its checkpoint durable (`ck_crash_inv`, `lemma_ck_crash`).
use crate::model::*;
use clank_wal::*;
use vstd::prelude::*;

verus! {

broadcast use clank_wal::codec::le::group_le;

pub enum CFail {
    Io,
    /// An event out of protocol, or a request that is not newer than the
    /// current checkpoint (a driver bug).
    Protocol,
}

pub enum CCmd {
    Idle,
    Io(Io),
    /// The run is complete; the manifest names this superblock.
    Done(Superblock),
    Fail(CFail),
}

pub enum CPhase {
    Draft,
    Idle,
    Create,
    Write,
    Sync,
    SyncDir,
    MfWrite,
    MfSync,
    List,
    Remove,
    GcSync,
}

/// A checkpoint request.
pub struct ReqV {
    pub id: u64,
    pub epoch: u64,
    pub log_gen: u64,
    pub image: Seq<u8>,
    pub blocks: u64,
}

// ------------------------------------------------------------- trace folds

/// The newest request, or none while a new image is under construction.
pub open spec fn last_req(t: Seq<Fact>) -> Option<ReqV>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else {
        match t.last() {
            Fact::Request(id, e, lg, img, b) => Some(ReqV { id, epoch: e, log_gen: lg, image: img, blocks: b }),
            Fact::BeginImage(_) => None,
            _ => last_req(t.drop_last()),
        }
    }
}

/// The current superblock: the newest one switched to (`sb0` at first).
pub open spec fn cur_sb(sb0: Superblock, t: Seq<Fact>) -> Superblock
    decreases t.len(),
{
    if t.len() == 0 {
        sb0
    } else {
        match t.last() {
            Fact::Switched(s) => s,
            _ => cur_sb(sb0, t.drop_last()),
        }
    }
}

/// The newest checkpoint id requested (`sb0.ckpt_id` at first).
pub open spec fn max_id(sb0: Superblock, t: Seq<Fact>) -> u64
    decreases t.len(),
{
    if t.len() == 0 {
        sb0.ckpt_id
    } else {
        match t.last() {
            Fact::Request(id, _, _, _, _) | Fact::BeginImage(id) => id,
            _ => max_id(sb0, t.drop_last()),
        }
    }
}

/// A run is in progress and nothing failed since it started.
pub open spec fn run_ok(t: Seq<Fact>) -> bool
    decreases t.len(),
{
    if t.len() == 0 {
        false
    } else {
        match t.last() {
            Fact::Request(_, _, _, _, _) | Fact::BeginImage(_) => true,
            x => !is_failure(x) && run_ok(t.drop_last()),
        }
    }
}

/// The superblock a run for request `r` switches to.
pub open spec fn next_sb(cur: Superblock, r: ReqV) -> Superblock {
    Superblock { seq: (cur.seq + 1) as u64, ckpt_epoch: r.epoch, ckpt_id: r.id, ckpt_blocks: r.blocks, log_gen: r.log_gen }
}

/// The checkpoint file of `r` is durable: its directory entry and its
/// contents (exactly the image, with no write pending).
pub open spec fn ckpt_ready(d: DiskM, r: ReqV) -> bool {
    &&& d.files.contains_key(FileId::Ckpt(r.id))
    &&& d.dnames.contains(FileId::Ckpt(r.id))
    &&& d.files[FileId::Ckpt(r.id)].durable == r.image
    &&& d.files[FileId::Ckpt(r.id)].data == r.image
    &&& d.files[FileId::Ckpt(r.id)].pending.len() == 0
}

/// The manifest durably names `s`, with no write pending, so it names `s`
/// after any crash.
pub open spec fn mf_names(d: DiskM, s: Superblock) -> bool {
    &&& d.files.contains_key(FileId::Manifest)
    &&& d.dnames.contains(FileId::Manifest)
    &&& names_sb(d.files[FileId::Manifest].durable, s)
    &&& d.files[FileId::Manifest].pending.len() == 0
}

/// What the checkpointer needs at the start (and keeps between runs): the
/// manifest's entry is durable, its durable contents name `s`, and its
/// current contents hold `s` in `s`'s slot.
pub open spec fn ckpt_start(d: DiskM, s: Superblock) -> bool {
    &&& d.files.contains_key(FileId::Manifest)
    &&& d.dnames.contains(FileId::Manifest)
    &&& slot_sb(d.files[FileId::Manifest].data, (s.seq % 2) as int, s)
    &&& names_sb(d.files[FileId::Manifest].durable, s)
}

/// The checkpoint file `s` names (if any) is durable with contents `img`
/// and no write pending.
pub open spec fn ck_clean(d: DiskM, s: Superblock, img: Seq<u8>) -> bool {
    let f = FileId::Ckpt(s.ckpt_id);
    s.ckpt_id != 0 ==> {
        &&& d.files.contains_key(f)
        &&& d.dnames.contains(f)
        &&& d.files[f].data == img
        &&& d.files[f].durable == img
        &&& d.files[f].pending.len() == 0
    }
}

/// The start disk for superblock `s` (what recovery leaves): the manifest
/// durably names `s` with nothing pending, and `s`'s checkpoint is durable
/// with nothing pending. It implies `ckpt_start`.
pub open spec fn ck_start(d: DiskM, s: Superblock) -> bool {
    &&& mf_names(d, s)
    &&& d.files[FileId::Manifest].data == d.files[FileId::Manifest].durable
    &&& ck_clean(d, s, d.files[FileId::Ckpt(s.ckpt_id)].durable)
}

/// THE CHECKPOINTER'S SAFETY PROPERTIES (P4). Fact `x` may follow trace
/// `t`, for a checkpointer that started on disk `d0` with superblock `sb0`
/// current (`cur` below: the newest superblock switched to).
///
/// * A request names an id newer than every earlier one (and than `sb0`'s
///   checkpoint), log generations from at least `cur.log_gen`, an epoch of
///   at least `cur.ckpt_epoch`, and a non-empty image that `recover`
///   reads back in the request's block count, every record of the
///   request's epoch (`img_ok`).
/// * IO happens only during a run in which nothing failed yet.
/// * A fresh id is reserved before creation. A streamed run appends
///   to that file and seals exactly the bytes it wrote. A buffered run
///   writes the requested image once at offset zero. Only the sealed
///   checkpoint and the manifest are synced.
/// * The manifest is written only when the checkpoint file is durable with
///   exactly the image and nothing pending (its write, sync and directory
///   sync completed) and
///   the manifest durably names `cur`; the write is the slot image of the
///   next superblock (`seq = cur.seq + 1`) at slot `seq % 2`.
/// * `Switched(s)` only when `s` is that superblock and the manifest
///   durably names it.
/// * A file is removed only when the manifest durably names `cur` (so the
///   switch's manifest sync completed), `cur`'s checkpoint is durable, and
///   `cur` does not name the file: never the manifest, never `cur`'s
///   checkpoint, never a log generation `>= cur.log_gen`.
/// * Nothing is opened or read.
/// * A completion is of the command issued just before it.
pub open spec fn ckpt_ok(sb0: Superblock, d0: DiskM, t: Seq<Fact>, x: Fact) -> bool {
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let r = last_req(t)->Some_0;
    let m = max_id(sb0, t);
    let ck = FileId::Ckpt(m);
    match x {
        Fact::BeginImage(id) => id > m && id > cur.ckpt_id,
        Fact::Request(id, e, lg, img, blocks) => {
            &&& id > m || (id == m && id > cur.ckpt_id && last_req(t) is None && run_ok(t)
                && d.files.contains_key(ck) && d.files[ck].data == img)
            &&& cur.seq < u64::MAX
            &&& lg >= cur.log_gen
            &&& e >= cur.ckpt_epoch
            &&& img.len() > 0
            &&& img_ok(id, e, blocks, img)
        },
        Fact::Issue(io) if last_req(t) is None => run_ok(t) && m > cur.ckpt_id && match io {
            IoV::Create(f) => t.len() > 0 && t.last() == Fact::BeginImage(m) && f == ck,
            IoV::WriteAt(f, off, _) => {
                &&& f == ck
                &&& d.files.contains_key(f)
                &&& off == d.files[f].data.len()
                &&& d.files[f].pending.len() > 0 || off == 0
            },
            _ => false,
        },
        Fact::Issue(io) => run_ok(t) && last_req(t) is Some && match io {
            IoV::Create(f) => {
                &&& t.len() > 0
                &&& t.last() is Request
                &&& max_id(sb0, t.drop_last()) < r.id
                &&& f == FileId::Ckpt(r.id)
                &&& r.id != cur.ckpt_id
            },
            IoV::WriteAt(f, off, b) => {
                ||| {
                    &&& f == FileId::Ckpt(r.id)
                    &&& r.id != cur.ckpt_id
                    &&& off == 0
                    &&& b == r.image
                    &&& d.files.contains_key(f)
                    &&& d.files[f].data == Seq::<u8>::empty()
                }
                ||| {
                    &&& f == FileId::Manifest
                    &&& ckpt_ready(d, r)
                    &&& cur.seq < u64::MAX
                    &&& d.files.contains_key(f)
                    &&& d.dnames.contains(f)
                    &&& names_sb(d.files[f].durable, cur)
                    &&& off == (next_sb(cur, r).seq % 2) * SB_SLOT
                    &&& b == slot_bytes(next_sb(cur, r))
                }
            },
            IoV::Sync(f) => f == FileId::Ckpt(r.id) || f == FileId::Manifest,
            IoV::SyncDir => true,
            IoV::List => true,
            IoV::Remove(f) => {
                &&& mf_names(d, cur)
                &&& cur.ckpt_id == r.id
                &&& ckpt_ready(d, r)
                &&& !named(cur, f)
            },
            _ => false,
        },
        Fact::Switched(s) => {
            &&& run_ok(t)
            &&& last_req(t) is Some
            &&& cur.seq < u64::MAX
            &&& s == next_sb(cur, r)
            &&& mf_names(d, s)
            &&& ckpt_ready(d, r)
        },
        Fact::Finished(s) => run_ok(t) && s == cur && mf_names(d, s),
        Fact::Done(io, _) => t.len() > 0 && t.last() == Fact::Issue(io),
        Fact::Fail => true,
        _ => false,
    }
}

pub open spec fn cq(sb0: Superblock, d0: DiskM) -> spec_fn(Seq<Fact>, Fact) -> bool {
    |t: Seq<Fact>, x: Fact| ckpt_ok(sb0, d0, t, x)
}

pub open spec fn c_cmd_ok(t: Seq<Fact>, c: CCmd) -> bool {
    match c {
        CCmd::Idle => true,
        CCmd::Io(io) => t.len() > 0 && t.last() == Fact::Issue(io@),
        CCmd::Done(s) => t.len() > 0 && t.last() == Fact::Finished(s),
        CCmd::Fail(_) => !run_ok(t),
    }
}

proof fn lemma_cpush(sb0: Superblock, d0: DiskM, t: Seq<Fact>, x: Fact)
    ensures
        disk_of(d0, t.push(x)) == (match x {
            Fact::Done(io, r) => io_effect(disk_of(d0, t), io, r),
            _ => disk_of(d0, t),
        }),
        cur_sb(sb0, t.push(x)) == (match x {
            Fact::Switched(s) => s,
            _ => cur_sb(sb0, t),
        }),
        max_id(sb0, t.push(x)) == (match x {
            Fact::Request(id, _, _, _, _) | Fact::BeginImage(id) => id,
            _ => max_id(sb0, t),
        }),
        last_req(t.push(x)) == (match x {
            Fact::Request(id, e, lg, img, b) => Some(ReqV { id, epoch: e, log_gen: lg, image: img, blocks: b }),
            Fact::BeginImage(_) => None,
            _ => last_req(t),
        }),
        run_ok(t.push(x)) == (match x {
            Fact::Request(_, _, _, _, _) | Fact::BeginImage(_) => true,
            _ => !is_failure(x) && run_ok(t),
        }),
{
    assert(t.push(x).drop_last() =~= t);
    lemma_disk_push(d0, t, x);
}

/// The newest request is in the trace.
pub proof fn lemma_last_req(t: Seq<Fact>) -> (i: int)
    requires
        last_req(t) is Some,
    ensures
        0 <= i < t.len(),
        t[i] == ({
            let r = last_req(t)->Some_0;
            Fact::Request(r.id, r.epoch, r.log_gen, r.image, r.blocks)
        }),
    decreases t.len(),
{
    match t.last() {
        Fact::Request(_, _, _, _, _) => (t.len() - 1) as int,
        _ => {
            let i = lemma_last_req(t.drop_last());
            assert(t[i] == t.drop_last()[i]);
            i
        },
    }
}

/// A requested checkpoint id is never 0, and its image is not empty.
pub proof fn lemma_req_id(sb0: Superblock, d0: DiskM, t: Seq<Fact>, i: int)
    requires
        every(t, cq(sb0, d0)),
        0 <= i < t.len(),
        t[i] is Request,
    ensures
        t[i]->Request_0 != 0,
        t[i]->Request_3.len() > 0,
{
    assert(cq(sb0, d0)(t.take(i), t[i]));
}

/// A current superblock other than `sb0` is that of a request in the
/// trace: its checkpoint id, epoch and log generation.
pub proof fn lemma_cur_req(sb0: Superblock, d0: DiskM, t: Seq<Fact>) -> (i: int)
    requires
        every(t, cq(sb0, d0)),
        cur_sb(sb0, t) != sb0,
    ensures
        0 <= i < t.len(),
        t[i] is Request,
        t[i]->Request_0 == cur_sb(sb0, t).ckpt_id,
        t[i]->Request_1 == cur_sb(sb0, t).ckpt_epoch,
        t[i]->Request_2 == cur_sb(sb0, t).log_gen,
    decreases t.len(),
{
    let t1 = t.drop_last();
    let x = t.last();
    assert(t1.push(x) =~= t);
    crate::compose::lemma_every_pop(t1, x, cq(sb0, d0));
    lemma_cpush(sb0, d0, t1, x);
    if x is Switched {
        let i = lemma_last_req(t1);
        assert(t[i] == t1[i]);
        i
    } else {
        let i = lemma_cur_req(sb0, d0, t1);
        assert(t[i] == t1[i]);
        i
    }
}

/// Reserving an id and sealing its image are separate advances.
pub open spec fn position(sb0: Superblock, t: Seq<Fact>) -> int {
    2 * max_id(sb0, t) + if last_req(t) is Some { 1int } else { 0int }
}

/// The newest id only grows along the trace.
pub proof fn lemma_max_mono(sb0: Superblock, d0: DiskM, t: Seq<Fact>, n: int)
    requires
        every(t, cq(sb0, d0)),
        0 <= n <= t.len(),
    ensures
        max_id(sb0, t.take(n)) <= max_id(sb0, t),
        position(sb0, t.take(n)) <= position(sb0, t),
    decreases t.len(),
{
    if n == t.len() {
        assert(t.take(n) =~= t);
    } else {
        let t1 = t.drop_last();
        let x = t.last();
        assert(t1.push(x) =~= t);
        crate::compose::lemma_every_pop(t1, x, cq(sb0, d0));
        lemma_cpush(sb0, d0, t1, x);
        lemma_max_mono(sb0, d0, t1, n);
        assert(t.take(n) =~= t1.take(n));
    }
}

/// Equal positions exclude both a new reservation and a new request.
pub proof fn lemma_no_req(sb0: Superblock, d0: DiskM, t: Seq<Fact>, n: int)
    requires
        every(t, cq(sb0, d0)),
        0 <= n <= t.len(),
        position(sb0, t.take(n)) == position(sb0, t),
    ensures
        forall|i: int| n <= i < t.len() ==> !(#[trigger] t[i] is Request),
    decreases t.len(),
{
    if n < t.len() {
        let t1 = t.drop_last();
        let x = t.last();
        assert(t1.push(x) =~= t);
        crate::compose::lemma_every_pop(t1, x, cq(sb0, d0));
        lemma_cpush(sb0, d0, t1, x);
        lemma_max_mono(sb0, d0, t1, n);
        assert(t.take(n) =~= t1.take(n));
        assert(!(x is Request));
        lemma_no_req(sb0, d0, t1, n);
        assert forall|i: int| n <= i < t.len() implies !(#[trigger] t[i] is Request) by {
            if i < t1.len() {
                assert(t[i] == t1[i]);
            }
        }
    }
}

/// Exec: does `s` name `f`?
pub fn is_named(s: &Superblock, f: FileId) -> (b: bool)
    ensures
        b == named(*s, f),
{
    match f {
        FileId::Manifest => true,
        FileId::Ckpt(i) => i == s.ckpt_id,
        FileId::Log(g) => g >= s.log_gen,
        FileId::Pages => true,
    }
}

/// The listed files `s` does not name.
pub fn dead_files(s: &Superblock, names: &[FileId]) -> (v: Vec<FileId>)
    ensures
        forall|j: int| 0 <= j < v.len() ==> !named(*s, #[trigger] v@[j]),
        forall|j: int| 0 <= j < v.len() ==> names@.contains(#[trigger] v@[j]),
        forall|f: FileId| #[trigger] names@.contains(f) && !named(*s, f) ==> v@.contains(f),
{
    let mut v: Vec<FileId> = Vec::new();
    let mut i: usize = 0;
    while i < names.len()
        invariant
            0 <= i <= names.len(),
            forall|j: int| 0 <= j < v.len() ==> !named(*s, #[trigger] v@[j]),
            forall|j: int| 0 <= j < v.len() ==> names@.contains(#[trigger] v@[j]),
            forall|k: int| 0 <= k < i && !named(*s, #[trigger] names@[k]) ==> v@.contains(names@[k]),
        decreases names.len() - i,
    {
        let f = names[i];
        let ghost v0 = v@;
        if !is_named(s, f) {
            proof {
                assert(names@[i as int] == f);
            }
            v.push(f);
            proof {
                assert(v@[v0.len() as int] == f);
                assert forall|k: int| 0 <= k <= i && !named(*s, #[trigger] names@[k]) implies v@.contains(
                    names@[k],
                ) by {
                    if k < i {
                        let m = choose|m: int| 0 <= m < v0.len() && v0[m] == names@[k];
                        assert(v@[m] == names@[k]);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|f: FileId| #[trigger] names@.contains(f) && !named(*s, f) implies v@.contains(f) by {
            let k = choose|k: int| 0 <= k < names@.len() && names@[k] == f;
            assert(!named(*s, names@[k]));
        }
    }
    v
}

/// A single framed record, built outside the engine lock. The machine
/// checks the generation, epoch and append position before issuing it.
pub struct ImagePart {
    id: u64,
    epoch: u64,
    first: u64,
    end: u64,
    bytes: Vec<u8>,
    rec: Ghost<RecordV>,
}

impl ImagePart {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        let fr = frame(self.id, self.first as nat, 0, enc_record(self.rec@));
        &&& self.rec@.0 == self.epoch
        &&& record_encodable(self.rec@)
        &&& self.bytes@ == flatten(fr)
        &&& self.end == self.first + fr.len()
        &&& self.end > self.first
        &&& self.end * BLOCK_SIZE <= u64::MAX
        &&& self.bytes@.len() == fr.len() * BLOCK_SIZE
    }

    pub closed spec fn represents(&self, id: u64, epoch: u64, first: u64, ops: Seq<LogOpV>) -> bool {
        self.id == id && self.epoch == epoch && self.first == first && self.rec@ == (epoch, ops)
    }

    pub fn encode(id: u64, epoch: u64, first: u64, ops: Vec<LogOp>) -> (r: Option<Self>)
        ensures
            r is Some <==> (first + nblocks(enc_record((epoch, ops.deep_view())).len())) * BLOCK_SIZE <= u64::MAX,
            r matches Some(p) ==> p.represents(id, epoch, first, ops.deep_view()),
    {
        let rec = EpochRecord { epoch, ops };
        let mut payload = Vec::new();
        encode_record(&rec, &mut payload);
        assert(payload@ =~= enc_record(rec@));
        let mut bytes = Vec::new();
        let n = frame_record_checked(id, first, 0, payload.as_slice(), &mut bytes)?;
        let end = first + n;
        if end > u64::MAX / (BLOCK_SIZE as u64) {
            return None;
        }
        proof {
            let fr = frame(id, first as nat, 0, payload@);
            lemma_frame_blocks(id, first as nat, 0, payload@);
            lemma_flatten_len(fr);
            assert(bytes@ =~= flatten(fr));
        }
        Some(Self { id, epoch, first, end, bytes, rec: Ghost(rec@) })
    }

    pub fn next_block(&self) -> (n: u64)
        ensures n == self.end_block(),
    {
        self.end
    }

    pub closed spec fn end_block(&self) -> u64 { self.end }
}

/// Start reserves a fresh file. The other events acknowledge the
/// preceding physical IO, even on a source-side failure.
pub enum ImageEvent {
    Start,
    Append(Res, ImagePart),
    Seal(Res),
    Abort(Res),
}

/// The checkpointer: checkpoint file, manifest switch, garbage collection.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct Checkpointer {
    cur: Superblock,
    max_id: u64,
    phase: CPhase,
    /// The superblock this run switches to.
    next: Superblock,
    /// The image, until it is handed out in a write.
    image: Vec<u8>,
    draft: Ghost<Seq<RecordV>>,
    /// Files to remove, and the next one.
    dead: Vec<FileId>,
    idx: usize,
    trace: Ghost<Seq<Fact>>,
    d0: Ghost<DiskM>,
    sb0: Ghost<Superblock>,
    io: Ghost<IoV>,
}

impl Checkpointer {
    pub closed spec fn trace(&self) -> Seq<Fact> {
        self.trace@
    }

    pub closed spec fn d0(&self) -> DiskM {
        self.d0@
    }

    pub closed spec fn sb0(&self) -> Superblock {
        self.sb0@
    }

    closed spec fn base_inv(&self) -> bool {
        let t = self.trace@;
        let d = disk_of(self.d0@, t);
        &&& every(t, cq(self.sb0@, self.d0@))
        &&& self.cur == cur_sb(self.sb0@, t)
        &&& self.max_id == max_id(self.sb0@, t)
        &&& self.max_id >= self.cur.ckpt_id
        &&& ckpt_start(d, self.cur)
        &&& ck_start(self.d0@, self.sb0@)
    }

    closed spec fn pre_switch(&self) -> bool {
        ||| self.phase is Create
        ||| self.phase is Write
        ||| self.phase is Sync
        ||| self.phase is SyncDir
        ||| self.phase is MfWrite
        ||| self.phase is MfSync
    }

    closed spec fn run_inv(&self) -> bool {
        let t = self.trace@;
        let d = disk_of(self.d0@, t);
        let r = last_req(t)->Some_0;
        let ck = FileId::Ckpt(r.id);
        let mf = FileId::Manifest;
        &&& run_ok(t)
        &&& last_req(t) is Some
        &&& r.id == self.max_id
        &&& t.len() > 0
        &&& t.last() == Fact::Issue(self.io@)
        &&& (self.pre_switch() ==> {
            &&& self.cur.seq < u64::MAX
            &&& self.next == next_sb(self.cur, r)
            &&& r.id != self.cur.ckpt_id
        })
        &&& (!self.pre_switch() ==> {
            &&& self.cur == self.next
            &&& self.cur.ckpt_id == r.id
            &&& mf_names(d, self.cur)
            &&& ckpt_ready(d, r)
            &&& forall|j: int| 0 <= j < self.dead@.len() ==> !named(self.cur, #[trigger] self.dead@[j])
        })
        &&& match self.phase {
            CPhase::Draft => false,
            CPhase::Idle => true,
            CPhase::Create => self.io@ == IoV::Create(ck) && self.image@ == r.image,
            CPhase::Write => {
                &&& self.io@ == IoV::WriteAt(ck, 0, r.image)
                &&& d.files.contains_key(ck)
                &&& d.files[ck].data == Seq::<u8>::empty()
            },
            CPhase::Sync => {
                &&& self.io@ == IoV::Sync(ck)
                &&& d.files.contains_key(ck)
                &&& d.files[ck].data == r.image
            },
            CPhase::SyncDir => {
                &&& self.io@ == IoV::SyncDir
                &&& d.files.contains_key(ck)
                &&& d.files[ck].data == r.image
                &&& d.files[ck].durable == r.image
                &&& d.files[ck].pending.len() == 0
            },
            CPhase::MfWrite => {
                &&& self.io@ == IoV::WriteAt(
                    mf,
                    ((self.next.seq % 2) as int * SB_SLOT as int) as u64,
                    slot_bytes(self.next),
                )
                &&& ckpt_ready(d, r)
            },
            CPhase::MfSync => {
                &&& self.io@ == IoV::Sync(mf)
                &&& ckpt_ready(d, r)
                &&& names_sb(d.files[mf].data, self.next)
            },
            CPhase::List => self.io@ == IoV::List,
            CPhase::Remove => self.idx < self.dead@.len() && self.io@ == IoV::Remove(self.dead@[self.idx as int]),
            CPhase::GcSync => self.io@ == IoV::SyncDir,
        }
    }

    // After the outstanding operation succeeds, the file is exactly
    // the canonical concatenation of the records submitted so far.
    closed spec fn draft_inv(&self) -> bool {
        let t = self.trace@;
        let s = self.next;
        let f = FileId::Ckpt(s.ckpt_id);
        let d = io_effect(disk_of(self.d0@, t), self.io@, ResV::Ok);
        let bs = log_blocks(s.ckpt_id, self.draft@, Seq::empty());
        &&& t.len() > 0 && t.last() == Fact::Issue(self.io@)
        &&& last_req(t) is None && run_ok(t)
        &&& s.ckpt_id == self.max_id && s.ckpt_id > self.cur.ckpt_id
        &&& s.ckpt_epoch >= self.cur.ckpt_epoch && s.log_gen >= self.cur.log_gen
        &&& s.seq == self.cur.seq + 1
        &&& s.ckpt_blocks == bs.len() && s.ckpt_blocks * BLOCK_SIZE <= u64::MAX
        &&& d.files.contains_key(f)
        &&& d.files[f].data == flatten(bs)
        &&& d.files[f].data.len() == s.ckpt_blocks * BLOCK_SIZE
        &&& d.files[f].data.len() == 0 || d.files[f].pending.len() > 0
        &&& io_file(self.io@) == Some(f)
        &&& forall|i: int| 0 <= i < self.draft@.len() ==>
            record_encodable(#[trigger] self.draft@[i]) && self.draft@[i].0 == s.ckpt_epoch
    }

    pub closed spec fn inv(&self) -> bool {
        &&& self.base_inv()
        &&& self.phase is Draft ==> self.draft_inv()
        &&& !(self.phase is Idle) && !(self.phase is Draft) ==> self.run_inv()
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

    /// The checkpointer's safety properties hold for everything it has
    /// done.
    pub proof fn lemma_safe(&self)
        requires
            self.inv(),
        ensures
            every(self.trace(), cq(self.sb0(), self.d0())),
    {
    }

    /// It started from a disk recovery left.
    pub proof fn lemma_start(&self)
        requires
            self.inv(),
        ensures
            ck_start(self.d0(), self.sb0()),
    {
    }

    /// They also hold once the outstanding command completes, with any
    /// result.
    pub proof fn lemma_owed(&self, r: ResV)
        requires
            self.inv(),
            self.owed() is Some,
        ensures
            every(self.trace().push(Fact::Done(self.owed()->Some_0, r)), cq(self.sb0(), self.d0())),
    {
        let x = Fact::Done(self.io@, r);
        assert(ckpt_ok(self.sb0@, self.d0@, self.trace@, x));
        lemma_every_push(self.trace@, x, cq(self.sb0@, self.d0@));
    }

    /// Start with superblock `cur` current.
    pub fn new(cur: Superblock, d0: Ghost<DiskM>) -> (c: Self)
        requires
            ck_start(d0@, cur),
        ensures
            c.inv(),
            c.idle(),
            c.trace() == Seq::<Fact>::empty(),
            c.d0() == d0@,
            c.sb0() == cur,
    {
        let c = Checkpointer {
            cur,
            max_id: cur.ckpt_id,
            phase: CPhase::Idle,
            next: cur,
            image: Vec::new(),
            draft: Ghost(Seq::empty()),
            dead: Vec::new(),
            idx: 0,
            trace: Ghost(Seq::empty()),
            d0,
            sb0: Ghost(cur),
            io: Ghost(IoV::List),
        };
        proof {
            assert(ckpt_start(d0@, cur));
        }
        c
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
        matches!(self.phase, CPhase::Idle)
    }

    fn push(&mut self, Ghost(x): Ghost<Fact>)
        requires
            old(self).base_inv(),
            ckpt_ok(old(self).sb0@, old(self).d0@, old(self).trace@, x),
            !(x is Switched),
            !(x is Request),
            !(x is BeginImage),
        ensures
            final(self).trace@ == old(self).trace@.push(x),
            final(self).cur == old(self).cur,
            final(self).max_id == old(self).max_id,
            final(self).phase == old(self).phase,
            final(self).next == old(self).next,
            final(self).image == old(self).image,
            final(self).draft == old(self).draft,
            final(self).dead == old(self).dead,
            final(self).idx == old(self).idx,
            final(self).d0 == old(self).d0,
            final(self).sb0 == old(self).sb0,
            final(self).io == old(self).io,
            every(final(self).trace@, cq(final(self).sb0@, final(self).d0@)),
            final(self).cur == cur_sb(final(self).sb0@, final(self).trace@),
            final(self).max_id == max_id(final(self).sb0@, final(self).trace@),
            disk_of(final(self).d0@, final(self).trace@) == (match x {
                Fact::Done(io, r) => io_effect(disk_of(old(self).d0@, old(self).trace@), io, r),
                _ => disk_of(old(self).d0@, old(self).trace@),
            }),
            last_req(final(self).trace@) == last_req(old(self).trace@),
            run_ok(final(self).trace@) == (!is_failure(x) && run_ok(old(self).trace@)),
    {
        proof {
            lemma_cpush(self.sb0@, self.d0@, self.trace@, x);
            lemma_every_push(self.trace@, x, cq(self.sb0@, self.d0@));
        }
        self.trace = Ghost(self.trace@.push(x));
    }

    fn fail(&mut self, why: CFail) -> (c: CCmd)
        requires
            old(self).base_inv(),
        ensures
            final(self).inv(),
            final(self).idle(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).trace@ == old(self).trace@.push(Fact::Fail),
            last_req(final(self).trace@) == last_req(old(self).trace@),
            final(self).max_id == old(self).max_id,
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            c_cmd_ok(final(self).trace(), c),
            c == CCmd::Fail(why),
    {
        self.push(Ghost(Fact::Fail));
        self.phase = CPhase::Idle;
        proof {
            assert(old(self).trace@.is_prefix_of(self.trace@));
        }
        CCmd::Fail(why)
    }

    /// Drive one physical operation. No request can name an incomplete
    /// prefix, even if a later log directory sync makes its name durable.
    pub fn stream(&mut self, id: u64, epoch: u64, lg: u64, event: ImageEvent) -> (c: CCmd)
        requires old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            c_cmd_ok(final(self).trace(), c),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            forall|i: int| old(self).trace().len() <= i < final(self).trace().len()
                && #[trigger] final(self).trace()[i] is Request ==>
                final(self).trace()[i]->Request_1 == epoch && final(self).trace()[i]->Request_2 == lg,
    {
        let ghost t0 = self.trace@;
        let s = self.next;
        let f = FileId::Ckpt(id);
        if matches!(event, ImageEvent::Start) {
            if !matches!(self.phase, CPhase::Idle) || id <= self.max_id || self.cur.seq == u64::MAX
                || epoch < self.cur.ckpt_epoch || lg < self.cur.log_gen {
                return self.fail(CFail::Protocol);
            }
            let ghost x = Fact::BeginImage(id);
            proof {
                lemma_cpush(self.sb0@, self.d0@, t0, x);
                lemma_every_push(t0, x, cq(self.sb0@, self.d0@));
            }
            self.trace = Ghost(t0.push(x));
            self.max_id = id;
            self.next = Superblock { seq: self.cur.seq + 1, ckpt_epoch: epoch, ckpt_id: id,
                ckpt_blocks: 0, log_gen: lg };
            self.draft = Ghost(Seq::empty());
            let c = self.issue(Io::CreateNew(f), CPhase::Draft);
            proof {
                assert(self.trace@.take(t0.len() as int) =~= t0);
                assert(self.trace@[t0.len() as int] == x);
            }
            return c;
        }
        if !matches!(self.phase, CPhase::Draft) {
            return self.fail(CFail::Protocol);
        }
        let (r, part, abort) = match event {
            ImageEvent::Append(r, p) => (r, Some(p), false),
            ImageEvent::Seal(r) => (r, None, false),
            ImageEvent::Abort(r) => (r, None, true),
            ImageEvent::Start => return self.fail(CFail::Protocol),
        };
        let ghost d0 = disk_of(self.d0@, t0);
        let ghost io = self.io@;
        let ghost rs = self.draft@;
        let ghost x = Fact::Done(io, r@);
        self.push(Ghost(x));
        let ghost t1 = self.trace@;
        let ghost d = disk_of(self.d0@, t1);
        proof {
            lemma_keep(d0, io, r@, FileId::Manifest);
        }
        let c = if !matches!(r, Res::Ok) || abort {
            self.fail(CFail::Io)
        } else if s.ckpt_id != id || s.ckpt_epoch != epoch || s.log_gen != lg {
            self.fail(CFail::Protocol)
        } else if let Some(p) = part {
            proof { use_type_invariant(&p); }
            if p.first != s.ckpt_blocks || p.id != id || p.epoch != epoch {
                self.fail(CFail::Protocol)
            } else {
                let ghost more = rs.push(p.rec@);
                let _record = p.rec;
                let off = p.first * (BLOCK_SIZE as u64);
                proof {
                    let prefix = log_blocks(id, rs, Seq::empty());
                    let fr = frame(id, p.first as nat, 0, enc_record(p.rec@));
                    assert(more.drop_last() =~= rs);
                    lemma_flatten_cat(prefix, fr);
                    lemma_write_append(d.files[f].data, p.bytes@);
                    assert(log_blocks(id, more, Seq::empty()) == prefix + fr);
                    assert forall|i: int| 0 <= i < more.len() implies
                        record_encodable(#[trigger] more[i]) && more[i].0 == epoch by {
                        if i < rs.len() { assert(more[i] == rs[i]); }
                    }
                }
                self.draft = Ghost(more);
                self.next.ckpt_blocks = p.end;
                self.issue(Io::WriteAt(f, off, p.bytes), CPhase::Draft)
            }
        } else if s.ckpt_blocks == 0 {
            self.fail(CFail::Protocol)
        } else {
            let ghost y = Fact::Request(id, epoch, lg, d.files[f].data, s.ckpt_blocks);
            proof {
                lemma_img_ok(id, epoch, rs);
                assert(ckpt_ok(self.sb0@, self.d0@, t1, y));
                lemma_cpush(self.sb0@, self.d0@, t1, y);
                lemma_every_push(t1, y, cq(self.sb0@, self.d0@));
            }
            self.trace = Ghost(t1.push(y));
            self.issue(Io::Sync(f), CPhase::Sync)
        };
        proof {
            assert(self.trace@.take(t0.len() as int) =~= t0);
            assert(self.trace@[t0.len() as int] == x);
        }
        c
    }

    /// Start a run: write checkpoint `id` (`image`, the state at `epoch`,
    /// with log generations `log_gen..` holding what follows) and switch
    /// the manifest to it. An empty image, or one of another checkpoint or
    /// epoch, is out of protocol.
    pub fn start(&mut self, id: u64, epoch: u64, log_gen: u64, image: CkptImage) -> (c: CCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            c_cmd_ok(final(self).trace(), c),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            c is Io ==> last_req(final(self).trace()) == Some(
                ReqV { id, epoch, log_gen, image: image.bytes(), blocks: image.blocks() },
            ),
            ({
                let t = final(self).trace();
                forall|i: int|
                    old(self).trace().len() <= i < t.len() && #[trigger] t[i] is Request ==> t[i]->Request_1
                        == epoch && t[i]->Request_2 == log_gen
            }),
    {
        let idle = matches!(self.phase, CPhase::Idle);
        if !idle || id <= self.max_id || self.cur.seq == u64::MAX || log_gen < self.cur.log_gen || epoch
            < self.cur.ckpt_epoch || !image.is_for(id, epoch) {
            return self.fail(CFail::Protocol);
        }
        let (image, blocks) = image.into_parts();
        if image.is_empty() {
            return self.fail(CFail::Protocol);
        }
        let ghost t0 = self.trace@;
        let ghost x = Fact::Request(id, epoch, log_gen, image@, blocks);
        proof {
            lemma_cpush(self.sb0@, self.d0@, t0, x);
            lemma_every_push(t0, x, cq(self.sb0@, self.d0@));
        }
        self.trace = Ghost(self.trace@.push(x));
        self.max_id = id;
        self.next = Superblock { seq: self.cur.seq + 1, ckpt_epoch: epoch, ckpt_id: id, ckpt_blocks: blocks, log_gen };
        self.image = image;
        self.dead = Vec::new();
        self.idx = 0;
        let io = Io::Create(FileId::Ckpt(id));
        let ghost y = Fact::Issue(io@);
        proof {
            let r = last_req(self.trace@)->Some_0;
            assert(r.id == id);
            assert(self.trace@.drop_last() =~= t0);
            assert(ckpt_ok(self.sb0@, self.d0@, self.trace@, y));
        }
        self.push(Ghost(y));
        self.phase = CPhase::Create;
        self.io = Ghost(io@);
        proof {
            assert(t0.is_prefix_of(self.trace@)) by {
                assert(self.trace@.take(t0.len() as int) =~= t0);
            }
            assert(self.trace@[t0.len() as int] == x);
            assert(self.trace@[t0.len() as int + 1] == y);
        }
        CCmd::Io(io)
    }

    /// Issue `io` and enter `phase` (the caller proves the new state).
    fn issue(&mut self, io: Io, phase: CPhase) -> (c: CCmd)
        requires
            old(self).base_inv(),
            ckpt_ok(old(self).sb0@, old(self).d0@, old(self).trace@, Fact::Issue(io@)),
        ensures
            final(self).trace@ == old(self).trace@.push(Fact::Issue(io@)),
            final(self).cur == old(self).cur,
            final(self).max_id == old(self).max_id,
            final(self).phase == phase,
            final(self).next == old(self).next,
            final(self).image == old(self).image,
            final(self).draft == old(self).draft,
            final(self).dead == old(self).dead,
            final(self).idx == old(self).idx,
            final(self).d0 == old(self).d0,
            final(self).sb0 == old(self).sb0,
            final(self).io@ == io@,
            final(self).base_inv(),
            disk_of(final(self).d0@, final(self).trace@) == disk_of(old(self).d0@, old(self).trace@),
            last_req(final(self).trace@) == last_req(old(self).trace@),
            run_ok(final(self).trace@) == run_ok(old(self).trace@),
            c == CCmd::Io(io),
    {
        let ghost v = io@;
        self.push(Ghost(Fact::Issue(v)));
        self.phase = phase;
        self.io = Ghost(v);
        CCmd::Io(io)
    }

    /// The outstanding IO command completed with `r`.
    pub fn io_done(&mut self, r: Res) -> (c: CCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).trace().is_prefix_of(final(self).trace()),
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            c_cmd_ok(final(self).trace(), c),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
            position(final(self).sb0(), final(self).trace()) == position(old(self).sb0(), old(self).trace()),
    {
        let ghost t00 = self.trace@;
        let c = self.io_done_inner(r);
        proof {
            assert(t00.is_prefix_of(self.trace@));
        }
        c
    }

    fn io_done_inner(&mut self, r: Res) -> (c: CCmd)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            last_req(final(self).trace@) == last_req(old(self).trace@),
            final(self).trace@.len() >= old(self).trace@.len(),
            final(self).trace@.take(old(self).trace@.len() as int) == old(self).trace@,
            final(self).max_id == old(self).max_id,
            final(self).d0() == old(self).d0(),
            final(self).sb0() == old(self).sb0(),
            c_cmd_ok(final(self).trace(), c),
            c is Io ==> final(self).owed() == Some(c->Io_0@),
    {
        let ghost t00 = self.trace@;
        let idle = matches!(self.phase, CPhase::Idle);
        if idle || matches!(self.phase, CPhase::Draft) {
            let c = self.fail(CFail::Protocol);
            proof {
                assert(self.trace@.take(t00.len() as int) =~= t00);
            }
            return c;
        }
        let is_list = matches!(self.phase, CPhase::List);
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
        let ghost rq = last_req(t0)->Some_0;
        let ghost ck = FileId::Ckpt(rq.id);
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
            self.phase = CPhase::Idle;
            proof {
                assert(is_failure(x));
                assert(dk1 == dk0);
            }
            return CCmd::Fail(CFail::Io);
        }
        proof {
            assert(!is_failure(x));
            assert(run_ok(t1));
        }
        let c = match self.phase {
            CPhase::Create => {
                proof {
                    assert(dk1.files[ck].data == Seq::<u8>::empty());
                    assert(dk1.files[mf] == dk0.files[mf]);
                }
                let mut img: Vec<u8> = Vec::new();
                core::mem::swap(&mut img, &mut self.image);
                let io2 = Io::WriteAt(FileId::Ckpt(self.next.ckpt_id), 0, img);
                proof {
                    assert(ckpt_ok(self.sb0@, self.d0@, t1, Fact::Issue(io2@)));
                }
                self.issue(io2, CPhase::Write)
            },
            CPhase::Write => {
                proof {
                    lemma_write_append(Seq::<u8>::empty(), rq.image);
                    assert(Seq::<u8>::empty() + rq.image =~= rq.image);
                    assert(dk1.files[ck].data == rq.image);
                    assert(dk1.files[mf] == dk0.files[mf]);
                }
                let io2 = Io::Sync(FileId::Ckpt(self.next.ckpt_id));
                self.issue(io2, CPhase::Sync)
            },
            CPhase::Sync => {
                proof {
                    assert(dk1.files[ck].durable == rq.image);
                    assert(dk1.files[mf] == dk0.files[mf]);
                }
                let io2 = Io::SyncDir;
                self.issue(io2, CPhase::SyncDir)
            },
            CPhase::SyncDir => {
                proof {
                    assert(dk1.dnames.contains(ck));
                    assert(ckpt_ready(dk1, rq));
                }
                let off = (self.next.seq % 2) * (SB_SLOT as u64);
                let img = slot_image(&self.next);
                let io2 = Io::WriteAt(FileId::Manifest, off, img);
                proof {
                    assert(off as int == (self.next.seq % 2) as int * SB_SLOT as int);
                    assert(ckpt_ok(self.sb0@, self.d0@, t1, Fact::Issue(io2@)));
                }
                self.issue(io2, CPhase::MfWrite)
            },
            CPhase::MfWrite => {
                proof {
                    let cur = self.cur;
                    let nx = self.next;
                    let k = (cur.seq % 2) as int;
                    let k2 = (nx.seq % 2) as int;
                    let m = dk0.files[mf].data;
                    let b = slot_bytes(nx);
                    let off = k2 * SB_SLOT;
                    assert(k2 == 1 - k);
                    lemma_sb_layout(nx);
                    lemma_sb_layout(cur);
                    assert(b.len() == SB_SLOT);
                    lemma_write_within(m, off, b, off, SB_SIZE as int);
                    assert(b.subrange(0, SB_SIZE as int) =~= enc_superblock(nx));
                    lemma_write_outside(m, off, b, k * SB_SLOT, SB_SIZE as int);
                    let m2 = write_into(m, off, b);
                    assert(dk1.files[mf].data == m2);
                    assert(slot_sb(m2, k2, nx));
                    assert(slot_sb(m2, k, cur));
                    assert forall|o: Superblock| #[trigger] slot_sb(m2, 1 - k2, o) implies o.seq < nx.seq by {
                        lemma_sb_inj(o, cur);
                    }
                    assert(names_sb(m2, nx));
                    assert(ckpt_ready(dk1, rq));
                }
                let io2 = Io::Sync(FileId::Manifest);
                self.issue(io2, CPhase::MfSync)
            },
            CPhase::MfSync => {
                let ghost nx = self.next;
                let ghost y = Fact::Switched(nx);
                proof {
                    assert(dk1.files[mf].durable == dk0.files[mf].data);
                    assert(mf_names(dk1, nx));
                    assert(ckpt_ready(dk1, rq));
                    assert(ckpt_ok(self.sb0@, self.d0@, t1, y));
                    lemma_cpush(self.sb0@, self.d0@, t1, y);
                    lemma_every_push(t1, y, cq(self.sb0@, self.d0@));
                }
                self.trace = Ghost(self.trace@.push(y));
                self.cur = self.next;
                self.dead = Vec::new();
                proof {
                    let t2 = self.trace@;
                    assert(t2.take(t00.len() as int) =~= t00);
                    assert(disk_of(self.d0@, t2) == dk1);
                    assert(ckpt_start(dk1, self.cur));
                }
                self.issue(Io::List, CPhase::List)
            },
            CPhase::List => {
                let dead = dead_files(&self.cur, &names);
                self.dead = dead;
                self.idx = 0;
                if !self.dead.is_empty() {
                    let f = self.dead[0];
                    let io2 = Io::Remove(f);
                    proof {
                        assert(!named(self.cur, self.dead@[0]));
                        assert(ckpt_ok(self.sb0@, self.d0@, t1, Fact::Issue(io2@)));
                    }
                    self.issue(io2, CPhase::Remove)
                } else {
                    self.issue(Io::SyncDir, CPhase::GcSync)
                }
            },
            CPhase::Remove => {
                proof {
                    let f = self.dead@[self.idx as int];
                    assert(!named(self.cur, f));
                    assert(f != mf);
                    assert(f != ck);
                    assert(dk1.files[mf] == dk0.files[mf]);
                    assert(dk1.files[ck] == dk0.files[ck]);
                    assert(mf_names(dk1, self.cur));
                    assert(ckpt_ready(dk1, rq));
                }
                let n = self.dead.len();
                proof {
                    assert(self.idx < n);
                }
                self.idx += 1;
                if self.idx < n {
                    let f = self.dead[self.idx];
                    let io2 = Io::Remove(f);
                    proof {
                        assert(!named(self.cur, self.dead@[self.idx as int]));
                        assert(ckpt_ok(self.sb0@, self.d0@, t1, Fact::Issue(io2@)));
                    }
                    self.issue(io2, CPhase::Remove)
                } else {
                    self.issue(Io::SyncDir, CPhase::GcSync)
                }
            },
            CPhase::GcSync => {
                let ghost y = Fact::Finished(self.cur);
                proof {
                    assert(mf_names(dk1, self.cur));
                    assert(ckpt_ok(self.sb0@, self.d0@, t1, y));
                }
                self.push(Ghost(y));
                self.phase = CPhase::Idle;
                CCmd::Done(self.cur)
            },
            CPhase::Draft | CPhase::Idle => {
                proof {
                    assert(false);
                }
                CCmd::Idle
            },
        };
        proof {
            assert(self.trace@.take(t00.len() as int) =~= t00);
        }
        c
    }
}

// ------------------------------------------------------------- crash

/// Checkpoint image `img` of id `id` holds what a superblock with epoch `e`
/// and block count `blocks` needs: `recover` reads exactly `blocks` blocks
/// of it, and every record it finds carries epoch `e` (`ck_ok`).
pub open spec fn img_ok(id: u64, e: u64, blocks: u64, img: Seq<u8>) -> bool {
    let r = scan(id, disk_blocks(img), 0, Seq::empty());
    &&& r.1 == blocks
    &&& forall|j: int| 0 <= j < r.0.len() ==> (#[trigger] r.0[j]).0 == e
}

/// Every request of trace `t` has an `img_ok` image.
pub open spec fn imgs_ok(t: Seq<Fact>) -> bool {
    forall|i: int|
        0 <= i < t.len() && #[trigger] t[i] is Request ==> img_ok(
            t[i]->Request_0,
            t[i]->Request_1,
            t[i]->Request_4,
            t[i]->Request_3,
        )
}

/// The checkpointer requests only `img_ok` images.
pub proof fn lemma_imgs_ok(sb0: Superblock, d0: DiskM, t: Seq<Fact>)
    requires
        every(t, cq(sb0, d0)),
    ensures
        imgs_ok(t),
{
    assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] is Request implies img_ok(
        t[i]->Request_0,
        t[i]->Request_1,
        t[i]->Request_4,
        t[i]->Request_3,
    ) by {
        assert(cq(sb0, d0)(t.take(i), t[i]));
    }
}

/// The bytes of the blocks of a log holding `recs` split back into those
/// blocks.
pub(crate) proof fn lemma_log_disk(gen: u64, recs: Seq<RecordV>)
    ensures
        disk_blocks(flatten(log_blocks(gen, recs, Seq::empty()))) == log_blocks(gen, recs, Seq::empty()),
{
    let s = log_blocks(gen, recs, Seq::empty());
    let b = flatten(s);
    lemma_log_blocks_pl(gen, recs, Seq::empty());
    lemma_pl_blocks(gen, enc_records(recs), Seq::empty());
    assert(b.len() / (BLOCK_SIZE as nat) == s.len()) by {
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(s.len() as int, BLOCK_SIZE as int);
    }
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] disk_blocks(b)[i] == s[i] by {
        assert((i + 1) * BLOCK_SIZE <= b.len()) by (nonlinear_arith)
            requires
                0 <= i < s.len(),
                b.len() == BLOCK_SIZE * s.len(),
        ;
        lemma_flatten_page(s, i);
        assert(pg(b, i) =~= b.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE));
    }
    assert(disk_blocks(b) =~= s);
}

/// The framing of records of epoch `e` as checkpoint `id` (all marks 0:
/// the image is checked whole, by its block count) is an `img_ok` image of
/// its block count.
pub proof fn lemma_img_ok(id: u64, e: u64, recs: Seq<RecordV>)
    requires
        log_blocks(id, recs, Seq::empty()).len() <= u64::MAX,
        forall|i: int| 0 <= i < recs.len() ==> record_encodable(#[trigger] recs[i]) && recs[i].0 == e,
    ensures
        img_ok(id, e, log_blocks(id, recs, Seq::empty()).len() as u64, flatten(log_blocks(id, recs, Seq::empty()))),
{
    let ms = Seq::<u64>::empty();
    let s = log_blocks(id, recs, ms);
    lemma_log_disk(id, recs);
    assert(recs.take(recs.len() as int) =~= recs);
    assert(crash_ok(id, recs, ms, recs.len(), s));
    lemma_scan_crash(id, recs, ms, recs.len(), s);
}

/// A checkpoint image: the records of one epoch, framed as checkpoint `id`
/// (log generation `id`) from block 0. It is `img_ok` by construction, so
/// a request carries one (`Checkpointer::start`).
pub struct CkptImage {
    bytes: Vec<u8>,
    id: u64,
    epoch: u64,
    blocks: u64,
    /// The encoding buffer, reused from record to record.
    scratch: Vec<u8>,
    recs: Ghost<Seq<RecordV>>,
}

impl CkptImage {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.bytes@ == flatten(log_blocks(self.id, self.recs@, Seq::empty()))
        &&& self.blocks == log_blocks(self.id, self.recs@, Seq::empty()).len()
        &&& forall|i: int|
            0 <= i < self.recs@.len() ==> record_encodable(#[trigger] self.recs@[i]) && self.recs@[i].0
                == self.epoch
    }

    pub closed spec fn id(&self) -> u64 {
        self.id
    }

    pub closed spec fn epoch(&self) -> u64 {
        self.epoch
    }

    pub closed spec fn bytes(&self) -> Seq<u8> {
        self.bytes@
    }

    pub closed spec fn blocks(&self) -> u64 {
        self.blocks
    }

    /// The records, in order.
    pub closed spec fn recs(&self) -> Seq<RecordV> {
        self.recs@
    }

    /// The empty image of checkpoint `id` at `epoch`.
    pub fn new(id: u64, epoch: u64) -> (r: CkptImage)
        ensures
            r.id() == id,
            r.epoch() == epoch,
            r.recs() == Seq::<RecordV>::empty(),
    {
        CkptImage { bytes: Vec::new(), id, epoch, blocks: 0, scratch: Vec::new(), recs: Ghost(Seq::empty()) }
    }

    /// Append the record of `ops`. `None` exactly when its block numbers
    /// would not fit in a `u64`.
    pub fn push(self, ops: Vec<LogOp>) -> (r: Option<CkptImage>)
        ensures
            r matches Some(n) ==> {
                &&& n.id() == self.id()
                &&& n.epoch() == self.epoch()
                &&& n.recs() == self.recs().push((self.epoch(), ops.deep_view()))
            },
            r is None <==> self.blocks() + nblocks(enc_record((self.epoch(), ops.deep_view())).len()) > u64::MAX,
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost r0 = self.recs@;
        // Each field under another name: rustc then counts the ghost one
        // as read.
        let CkptImage { bytes: mut out, id: gen, epoch: ep, blocks: nb, scratch: mut buf, recs: _recs } = self;
        buf.clear();
        let rec = EpochRecord { epoch: ep, ops };
        encode_record(&rec, &mut buf);
        assert(buf@ =~= enc_record(rec@));
        match frame_record_checked(gen, nb, 0, buf.as_slice(), &mut out) {
            Some(n) => {
                let ghost r1 = r0.push(rec@);
                proof {
                    assert(r1.drop_last() =~= r0);
                    lemma_flatten_cat(log_blocks(gen, r0, Seq::empty()), frame(gen, nb as nat, 0, enc_record(rec@)));
                    lemma_frame_blocks(gen, nb as nat, 0, enc_record(rec@));
                    assert forall|i: int| 0 <= i < r1.len() implies record_encodable(#[trigger] r1[i]) && r1[i].0
                        == ep by {
                        if i < r0.len() {
                            assert(r1[i] == r0[i]);
                        }
                    }
                }
                Some(CkptImage { bytes: out, id: gen, epoch: ep, blocks: nb + n, scratch: buf, recs: Ghost(r1) })
            },
            None => None,
        }
    }

    /// The image is of checkpoint `id` at `epoch`.
    pub fn is_for(&self, id: u64, epoch: u64) -> (r: bool)
        ensures
            r == (self.id() == id && self.epoch() == epoch),
    {
        self.id == id && self.epoch == epoch
    }

    /// The bytes and the block count, `img_ok`.
    pub fn into_parts(self) -> (r: (Vec<u8>, u64))
        ensures
            r.0@ == self.bytes(),
            r.1 == self.blocks(),
            img_ok(self.id(), self.epoch(), self.blocks(), self.bytes()),
    {
        proof {
            use_type_invariant(&self);
            lemma_img_ok(self.id, self.epoch, self.recs@);
        }
        (self.bytes, self.blocks)
    }
}

/// Request `i` of trace `t` is the one superblock `s` comes from: its
/// checkpoint id, epoch, log generation and block count.
pub open spec fn from_req(t: Seq<Fact>, i: int, s: Superblock) -> bool {
    &&& 0 <= i < t.len()
    &&& t[i] is Request
    &&& t[i]->Request_0 == s.ckpt_id
    &&& t[i]->Request_1 == s.ckpt_epoch
    &&& t[i]->Request_2 == s.log_gen
    &&& t[i]->Request_4 == s.ckpt_blocks
}

/// Superblock `s` comes from a request of `t`, and its checkpoint is
/// durable on `d` with exactly the request's image and nothing pending.
pub open spec fn req_sb(d: DiskM, t: Seq<Fact>, s: Superblock) -> bool {
    exists|i: int| #[trigger] from_req(t, i, s) && ck_clean(d, s, t[i]->Request_3)
}

/// Superblock `o` may be in the manifest's other slot while `cur` is
/// current: the next one, from a request, with log generations from
/// `cur`'s on.
pub open spec fn staged(d: DiskM, t: Seq<Fact>, cur: Superblock, o: Superblock) -> bool {
    &&& o.seq == cur.seq + 1
    &&& o.log_gen >= cur.log_gen
    &&& req_sb(d, t, o)
}

/// Superblock `o` is in slot `q` of manifest file `m`: durably, currently,
/// or at the start of a pending write.
pub open spec fn in_slot(m: FileM, q: int, o: Superblock) -> bool {
    ||| slot_sb(m.durable, q, o)
    ||| slot_sb(m.data, q, o)
    ||| exists|j: int|
        0 <= j < m.pending.len() && (#[trigger] m.pending[j]).1.subrange(0, SB_SIZE as int) == enc_superblock(o)
}

/// Manifest file `m` holds `cur` in `cur`'s slot, durably and currently,
/// both slots are whole, and each pending write is the whole other slot.
pub open spec fn mf_file(m: FileM, cur: Superblock) -> bool {
    let k = (cur.seq % 2) as int;
    &&& m.durable.len() >= 2 * SB_SLOT
    &&& m.data.len() >= 2 * SB_SLOT
    &&& slot_sb(m.durable, k, cur)
    &&& slot_sb(m.data, k, cur)
    &&& forall|j: int|
        0 <= j < m.pending.len() ==> (#[trigger] m.pending[j]).0 == (1 - k) * SB_SLOT && m.pending[j].1.len()
            == SB_SLOT
    &&& m.pending.len() == 0 ==> m.data == m.durable
}

/// THE CHECKPOINTER'S CRASH INVARIANT, for trace `t` from disk `d0` with
/// superblock `sb0`: the manifest has a durable name and holds the current
/// superblock `cur` in its slot (`mf_file`); what its other slot holds, in
/// any form, is older than `cur` or `staged`; and `cur` is `sb0` with its
/// checkpoint as on `d0`, or comes from a request with its checkpoint
/// durable (`req_sb`).
pub open spec fn ck_crash_inv(sb0: Superblock, d0: DiskM, t: Seq<Fact>) -> bool {
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let m = d.files[FileId::Manifest];
    &&& d.files.contains_key(FileId::Manifest)
    &&& d.dnames.contains(FileId::Manifest)
    &&& mf_file(m, cur)
    &&& forall|o: Superblock| #[trigger]
        in_slot(m, 1 - (cur.seq % 2) as int, o) ==> o.seq < cur.seq || staged(d, t, cur, o)
    &&& (cur == sb0 && ck_clean(d, cur, d0.files[FileId::Ckpt(sb0.ckpt_id)].durable)) || req_sb(d, t, cur)
}

proof fn lemma_req_push(d: DiskM, t: Seq<Fact>, x: Fact, s: Superblock)
    requires
        req_sb(d, t, s),
    ensures
        req_sb(d, t.push(x), s),
{
    let i = choose|i: int| #[trigger] from_req(t, i, s) && ck_clean(d, s, t[i]->Request_3);
    assert(t.push(x)[i] == t[i]);
    assert(from_req(t.push(x), i, s));
}

/// A completion keeps a checkpoint durable with image `img`: the current
/// superblock's, or one with a non-empty image unless it is a removal.
proof fn lemma_clean_step(
    sb0: Superblock,
    d0: DiskM,
    t: Seq<Fact>,
    io: IoV,
    r: ResV,
    s: Superblock,
    img: Seq<u8>,
)
    requires
        t.len() > 0,
        t.last() == Fact::Issue(io),
        ckpt_ok(sb0, d0, t.drop_last(), Fact::Issue(io)),
        crate::compose::ck_fresh(sb0, d0, t),
        ck_clean(disk_of(d0, t), s, img),
        s.ckpt_id == cur_sb(sb0, t).ckpt_id || (img.len() > 0 && !(io is Remove)) || r is Err,
    ensures
        ck_clean(io_effect(disk_of(d0, t), io, r), s, img),
{
    let t1 = t.drop_last();
    assert(t1.push(Fact::Issue(io)) =~= t);
    lemma_cpush(sb0, d0, t1, Fact::Issue(io));
    let d = disk_of(d0, t);
    let f = FileId::Ckpt(s.ckpt_id);
    if s.ckpt_id != 0 && !(r is Err) {
        if io_file(io) != Some(f) {
            lemma_keep(d, io, r, f);
        } else if io is Sync {
            assert(d.files[f].pending =~= Seq::<(int, Seq<u8>)>::empty());
        }
    }
}

/// The slot image of `s` is one slot, with `s` at its start.
proof fn lemma_slot_head(s: Superblock)
    ensures
        slot_bytes(s).len() == SB_SLOT,
        slot_bytes(s).subrange(0, SB_SIZE as int) == enc_superblock(s),
{
    lemma_sb_layout(s);
    assert(slot_bytes(s).subrange(0, SB_SIZE as int) =~= enc_superblock(s));
}

/// A completion keeps the crash invariant.
proof fn lemma_ck_crash_done(sb0: Superblock, d0: DiskM, t: Seq<Fact>, x: Fact)
    requires
        ck_crash_inv(sb0, d0, t),
        every(t, cq(sb0, d0)),
        ckpt_ok(sb0, d0, t, x),
        ckpts_fresh(d0, sb0.ckpt_id),
        x is Done,
    ensures
        ck_crash_inv(sb0, d0, t.push(x)),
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
    lemma_cpush(sb0, d0, t, x);
    assert(t1.push(Fact::Issue(io)) =~= t);
    crate::compose::lemma_every_pop(t1, Fact::Issue(io), cq(sb0, d0));
    assert(ckpt_ok(sb0, d0, t1, Fact::Issue(io)));
    lemma_cpush(sb0, d0, t1, Fact::Issue(io));
    crate::compose::lemma_c_fresh(sb0, d0, t);
    let img0 = d0.files[FileId::Ckpt(sb0.ckpt_id)].durable;
    // The current superblock's checkpoint.
    if cur == sb0 && ck_clean(d, cur, img0) {
        lemma_clean_step(sb0, d0, t, io, r, cur, img0);
    } else {
        let i = choose|i: int| #[trigger] from_req(t, i, cur) && ck_clean(d, cur, t[i]->Request_3);
        lemma_clean_step(sb0, d0, t, io, r, cur, t[i]->Request_3);
        assert(t2[i] == t[i]);
        assert(from_req(t2, i, cur));
    }
    // The manifest.
    let rq = last_req(t)->Some_0;
    let nx = next_sb(cur, rq);
    let mw = !(r is Err) && io is WriteAt && io->WriteAt_0 == mf;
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
        assert forall|j: int| 0 <= j < m2.pending.len() implies (#[trigger] m2.pending[j]).0 == (1 - k)
            * SB_SLOT && m2.pending[j].1.len() == SB_SLOT by {
            if j < m.pending.len() {
                assert(m2.pending[j] == m.pending[j]);
            } else {
                assert(m2.pending[j] == (off, b));
            }
        }
        assert(mf_file(m2, cur));
    } else {
        assert(io is Sync);
        assert(mf_file(m2, cur));
    }
    // What the manifest's other slot holds.
    assert forall|o: Superblock| #[trigger] in_slot(m2, 1 - k, o) implies o.seq < cur.seq || staged(
        d2,
        t2,
        cur,
        o,
    ) by {
        if mw && o == nx {
            let i = lemma_last_req(t);
            assert(t2[i] == t[i]);
            assert(from_req(t2, i, nx));
            lemma_keep(d, io, r, FileId::Ckpt(rq.id));
            assert(ck_clean(d2, nx, t2[i]->Request_3));
            assert(staged(d2, t2, cur, nx));
        } else if !(r is Err) && io is Remove {
            assert(m2 == m);
            assert(slot_sb(m.durable, 1 - k, o));
        } else {
            if mw {
                let off = io->WriteAt_1 as int;
                let b = io->WriteAt_2;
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
            assert(in_slot(m, 1 - k, o));
            if !(o.seq < cur.seq) {
                let i = choose|i: int| #[trigger] from_req(t, i, o) && ck_clean(d, o, t[i]->Request_3);
                lemma_req_id(sb0, d0, t, i);
                lemma_clean_step(sb0, d0, t, io, r, o, t[i]->Request_3);
                assert(t2[i] == t[i]);
                assert(from_req(t2, i, o));
            }
        }
    }
}

/// Any step keeps the crash invariant.
proof fn lemma_ck_crash_step(sb0: Superblock, d0: DiskM, t: Seq<Fact>, x: Fact)
    requires
        ck_crash_inv(sb0, d0, t),
        every(t, cq(sb0, d0)),
        ckpt_ok(sb0, d0, t, x),
        ckpts_fresh(d0, sb0.ckpt_id),
    ensures
        ck_crash_inv(sb0, d0, t.push(x)),
{
    let t2 = t.push(x);
    let d = disk_of(d0, t);
    let cur = cur_sb(sb0, t);
    let k = (cur.seq % 2) as int;
    let m = d.files[FileId::Manifest];
    lemma_cpush(sb0, d0, t, x);
    if x is Done {
        lemma_ck_crash_done(sb0, d0, t, x);
    } else if x is Switched {
        let s = x->Switched_0;
        let i = lemma_last_req(t);
        assert(t2[i] == t[i]);
        assert(from_req(t2, i, s));
        assert(ck_clean(d, s, t2[i]->Request_3));
        assert(m.data == m.durable);
        assert forall|o: Superblock| #[trigger] in_slot(m, 1 - (s.seq % 2) as int, o) implies o.seq < s.seq
            || staged(d, t2, s, o) by {
            assert(slot_sb(m.durable, 1 - (s.seq % 2) as int, o));
        }
    } else {
        if !(cur == sb0 && ck_clean(d, cur, d0.files[FileId::Ckpt(sb0.ckpt_id)].durable)) {
            lemma_req_push(d, t, x, cur);
        }
        assert forall|o: Superblock| #[trigger] in_slot(m, 1 - k, o) implies o.seq < cur.seq || staged(
            d,
            t2,
            cur,
            o,
        ) by {
            if !(o.seq < cur.seq) {
                lemma_req_push(d, t, x, o);
            }
        }
    }
}

/// THE CHECKPOINTER'S CRASH INVARIANT holds for every trace its safety
/// properties allow, from a start disk recovery left with no checkpoint
/// above `sb0`'s.
pub proof fn lemma_ck_crash(sb0: Superblock, d0: DiskM, t: Seq<Fact>)
    requires
        ck_start(d0, sb0),
        ckpts_fresh(d0, sb0.ckpt_id),
        every(t, cq(sb0, d0)),
    ensures
        ck_crash_inv(sb0, d0, t),
    decreases t.len(),
{
    if t.len() == 0 {
        let m = d0.files[FileId::Manifest];
        assert forall|o: Superblock| #[trigger] in_slot(m, 1 - (sb0.seq % 2) as int, o) implies o.seq < sb0.seq
            || staged(d0, t, sb0, o) by {
            assert(slot_sb(m.durable, 1 - (sb0.seq % 2) as int, o));
        }
    } else {
        let t1 = t.drop_last();
        assert(t1.push(t.last()) =~= t);
        crate::compose::lemma_every_pop(t1, t.last(), cq(sb0, d0));
        lemma_ck_crash(sb0, d0, t1);
        lemma_ck_crash_step(sb0, d0, t1, t.last());
    }
}

/// When every write of `ws` is the whole page `q`, applying any subset of
/// them leaves the other pages of `d`, and page `q` is `d`'s or one of the
/// writes.
pub proof fn lemma_applied_page(d: Seq<u8>, ws: Seq<(int, Seq<u8>)>, keep: Set<int>, q: int)
    requires
        0 <= q,
        (q + 1) * BLOCK_SIZE <= d.len(),
        forall|j: int|
            0 <= j < ws.len() ==> (#[trigger] ws[j]).0 == q * BLOCK_SIZE && ws[j].1.len() == BLOCK_SIZE,
    ensures
        applied(d, ws, keep).len() == d.len(),
        forall|i: int|
            0 <= i < d.len() && !(q * BLOCK_SIZE <= i < (q + 1) * BLOCK_SIZE) ==> #[trigger] applied(
                d,
                ws,
                keep,
            )[i] == d[i],
        pg(applied(d, ws, keep), q) == pg(d, q) || exists|j: int|
            0 <= j < ws.len() && pg(applied(d, ws, keep), q) == (#[trigger] ws[j]).1,
    decreases ws.len(),
{
    if ws.len() > 0 {
        let w0 = ws.drop_last();
        assert forall|j: int| 0 <= j < w0.len() implies (#[trigger] w0[j]).0 == q * BLOCK_SIZE && w0[j].1.len()
            == BLOCK_SIZE by {
            assert(w0[j] == ws[j]);
        }
        lemma_applied_page(d, w0, keep, q);
        let v = applied(d, w0, keep);
        let n = ws.len() - 1;
        if keep.contains(n) {
            let w = ws[n];
            assert(ws.last() == w);
            lemma_write_inside(v, w.0, w.1);
            let v2 = write_into(v, w.0, w.1);
            assert(applied(d, ws, keep) == v2);
            assert(pg(v2, q) =~= w.1) by {
                assert forall|j: int| 0 <= j < BLOCK_SIZE implies #[trigger] pg(v2, q)[j] == w.1[j] by {
                    assert(v2.subrange(w.0, w.0 + w.1.len())[j] == v2[w.0 + j]);
                }
            }
        } else {
            assert(applied(d, ws, keep) == v);
            if pg(v, q) != pg(d, q) {
                let j = choose|j: int| 0 <= j < w0.len() && pg(v, q) == (#[trigger] w0[j]).1;
                assert(w0[j] == ws[j]);
            }
        }
    }
}

/// THE MANIFEST CRASH LEMMA. A crash image `c` of a manifest file `m` that
/// holds `cur` in its slot names a superblock, and each superblock it
/// names is `cur`, or newer and in `m`'s other slot.
pub proof fn lemma_mf_crash(m: FileM, cur: Superblock, c: Seq<u8>)
    requires
        mf_file(m, cur),
        crash_file(FileId::Manifest, m, c),
    ensures
        exists|s: Superblock| #[trigger] names_sb(c, s),
        forall|s: Superblock| #[trigger]
            names_sb(c, s) ==> s == cur || (s.seq > cur.seq && in_slot(m, 1 - (cur.seq % 2) as int, s)),
{
    let f = FileId::Manifest;
    let k = (cur.seq % 2) as int;
    let q = 1 - k;
    let bs = BLOCK_SIZE as int;
    let n = SB_SIZE as int;
    // Slot `k` holds `cur`: no pending write touches it.
    let pk = c.subrange(k * bs, (k + 1) * bs);
    assert(crash_page(f, m, k, pk));
    assert forall|j: int| 0 <= j < m.pending.len() implies !#[trigger] touches(m.pending[j], k) by {
        assert(m.pending[j].0 == q * SB_SLOT);
    }
    let keep = choose|keep: Set<int>|
        #![trigger applied(m.durable, m.pending, keep)]
        key(f, pk) == key(f, pg(applied(m.durable, m.pending, keep), k));
    lemma_applied_page(m.durable, m.pending, keep, q);
    let v = applied(m.durable, m.pending, keep);
    assert(c.subrange(k * bs, k * bs + n) =~= key(f, pk));
    assert(key(f, pg(v, k)) =~= m.durable.subrange(k * bs, k * bs + n));
    assert(slot_sb(c, k, cur));
    assert forall|o: Superblock| #[trigger] slot_sb(c, k, o) implies o == cur by {
        lemma_sb_inj(o, cur);
    }
    // Slot `q` holds what `m`'s other slot holds, or nothing.
    assert forall|o: Superblock| #[trigger] slot_sb(c, q, o) implies in_slot(m, q, o) by {
        let pq = c.subrange(q * bs, (q + 1) * bs);
        assert(crash_page(f, m, q, pq));
        assert(key(f, pq) =~= c.subrange(q * bs, q * bs + n));
        if exists|keep: Set<int>|
            #![trigger applied(m.durable, m.pending, keep)]
            key(f, pq) == key(f, pg(applied(m.durable, m.pending, keep), q)) {
            let keep = choose|keep: Set<int>|
                #![trigger applied(m.durable, m.pending, keep)]
                key(f, pq) == key(f, pg(applied(m.durable, m.pending, keep), q));
            lemma_applied_page(m.durable, m.pending, keep, q);
            let v = applied(m.durable, m.pending, keep);
            if pg(v, q) == pg(m.durable, q) {
                assert(key(f, pg(m.durable, q)) =~= m.durable.subrange(q * bs, q * bs + n));
                assert(slot_sb(m.durable, q, o));
            } else {
                let j = choose|j: int| 0 <= j < m.pending.len() && pg(v, q) == (#[trigger] m.pending[j]).1;
                assert(m.pending[j].1.subrange(0, n) == enc_superblock(o));
            }
        } else {
            assert(pq.subrange(0, n) == enc_superblock(o));
        }
    }
    if exists|o: Superblock| #[trigger] slot_sb(c, q, o) && o.seq > cur.seq {
        let o = choose|o: Superblock| #[trigger] slot_sb(c, q, o) && o.seq > cur.seq;
        assert(names_sb(c, o));
    } else {
        assert(names_sb(c, cur));
    }
    assert forall|s: Superblock| #[trigger] names_sb(c, s) implies s == cur || (s.seq > cur.seq && in_slot(
        m,
        q,
        s,
    )) by {
        if s.seq % 2 != k {
            assert(slot_sb(c, q, s));
            assert(slot_sb(c, 1 - (s.seq % 2) as int, cur));
        }
    }
}

/// The checkpoint `s` names (if any) is a file of crash image `c`, and a
/// crash image of a file that held exactly `img`, durably, with nothing
/// pending.
pub open spec fn ckpt_survives(c: DiskM, s: Superblock, img: Seq<u8>) -> bool {
    let f = FileId::Ckpt(s.ckpt_id);
    s.ckpt_id != 0 ==> {
        &&& c.files.contains_key(f)
        &&& crash_file(f, FileM { data: img, durable: img, pending: Seq::empty() }, c.files[f].data)
    }
}

/// THE CHECKPOINT CRASH LEMMA. A checkpoint durable with `img` and nothing
/// pending survives a crash as a crash image of exactly `img`.
pub proof fn lemma_ckpt_crash(d: DiskM, c: DiskM, s: Superblock, img: Seq<u8>)
    requires
        ck_clean(d, s, img),
        crash_disk(d, c),
    ensures
        ckpt_survives(c, s, img),
{
    let f = FileId::Ckpt(s.ckpt_id);
    if s.ckpt_id != 0 {
        assert(c.files.contains_key(f));
        assert(d.files[f].pending =~= Seq::<(int, Seq<u8>)>::empty());
    }
}

} // verus!
