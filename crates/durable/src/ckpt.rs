//! The checkpointer: checkpoint file, manifest switch, garbage collection.
//!
//! One run per `start(id, epoch, log_gen, image, blocks)`:
//! `Create(ckpt id)`, `WriteAt(ckpt id, 0, image)`, `Sync(ckpt id)`,
//! `SyncDir`, `WriteAt(MANIFEST, slot, superblock)` with the slot chosen by
//! the new sequence number (`seq % 2`), `Sync(MANIFEST)`; then the new
//! superblock is current; `List`, `Remove` of every listed file the new
//! superblock does not name, `SyncDir`, and `Done(superblock)`.
//!
//! The first failed IO ends the run (`Fail`); the machine stays usable and
//! the next run starts over with a fresh checkpoint id. Checkpoint ids must
//! increase from run to run.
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

/// The newest request.
pub open spec fn last_req(t: Seq<Fact>) -> Option<ReqV>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else {
        match t.last() {
            Fact::Request(id, e, lg, img, b) => Some(ReqV { id, epoch: e, log_gen: lg, image: img, blocks: b }),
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
            Fact::Request(id, _, _, _, _) => id,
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
            Fact::Request(_, _, _, _, _) => true,
            x => !is_failure(x) && run_ok(t.drop_last()),
        }
    }
}

/// The superblock a run for request `r` switches to.
pub open spec fn next_sb(cur: Superblock, r: ReqV) -> Superblock {
    Superblock { seq: (cur.seq + 1) as u64, ckpt_epoch: r.epoch, ckpt_id: r.id, ckpt_blocks: r.blocks, log_gen: r.log_gen }
}

/// The checkpoint file of `r` is durable: its directory entry and its
/// contents (exactly the image).
pub open spec fn ckpt_ready(d: DiskM, r: ReqV) -> bool {
    &&& d.files.contains_key(FileId::Ckpt(r.id))
    &&& d.dnames.contains(FileId::Ckpt(r.id))
    &&& d.files[FileId::Ckpt(r.id)].durable == r.image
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

/// THE CHECKPOINTER'S SAFETY PROPERTIES (P4). Fact `x` may follow trace
/// `t`, for a checkpointer that started on disk `d0` with superblock `sb0`
/// current (`cur` below: the newest superblock switched to).
///
/// * A request names an id newer than every earlier one (and than `sb0`'s
///   checkpoint), log generations from at least `cur.log_gen`, an epoch of
///   at least `cur.ckpt_epoch`.
/// * IO happens only during a run in which nothing failed yet.
/// * Only the request's checkpoint file is created (never the current
///   one), right after the request, and written once, whole, at offset 0,
///   while empty. Only it and the manifest are synced.
/// * The manifest is written only when the checkpoint file is durable with
///   exactly the image (its write, sync and directory sync completed) and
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
    match x {
        Fact::Request(id, e, lg, _, _) => {
            &&& id > max_id(sb0, t)
            &&& cur.seq < u64::MAX
            &&& lg >= cur.log_gen
            &&& e >= cur.ckpt_epoch
        },
        Fact::Issue(io) => run_ok(t) && last_req(t) is Some && match io {
            IoV::Create(f) => {
                &&& t.len() > 0
                &&& t.last() is Request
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
            Fact::Request(id, _, _, _, _) => id,
            _ => max_id(sb0, t),
        }),
        last_req(t.push(x)) == (match x {
            Fact::Request(id, e, lg, img, b) => Some(ReqV { id, epoch: e, log_gen: lg, image: img, blocks: b }),
            _ => last_req(t),
        }),
        run_ok(t.push(x)) == (match x {
            Fact::Request(_, _, _, _, _) => true,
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

/// A requested checkpoint id is never 0.
pub proof fn lemma_req_id(sb0: Superblock, d0: DiskM, t: Seq<Fact>, i: int)
    requires
        every(t, cq(sb0, d0)),
        0 <= i < t.len(),
        t[i] is Request,
    ensures
        t[i]->Request_0 != 0,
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

/// The newest id only grows along the trace.
pub proof fn lemma_max_mono(sb0: Superblock, d0: DiskM, t: Seq<Fact>, n: int)
    requires
        every(t, cq(sb0, d0)),
        0 <= n <= t.len(),
    ensures
        max_id(sb0, t.take(n)) <= max_id(sb0, t),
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

/// Past a point where the newest id is what it is at the end, the trace
/// holds no request.
pub proof fn lemma_no_req(sb0: Superblock, d0: DiskM, t: Seq<Fact>, n: int)
    requires
        every(t, cq(sb0, d0)),
        0 <= n <= t.len(),
        max_id(sb0, t.take(n)) == max_id(sb0, t),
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

    /// The checkpointer's safety properties hold for everything it has done.
    pub proof fn lemma_safe(&self)
        requires
            self.inv(),
        ensures
            every(self.trace(), cq(self.sb0(), self.d0())),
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
            ckpt_start(d0@, cur),
        ensures
            c.inv(),
            c.idle(),
            c.trace() == Seq::<Fact>::empty(),
            c.d0() == d0@,
            c.sb0() == cur,
    {
        Checkpointer {
            cur,
            max_id: cur.ckpt_id,
            phase: CPhase::Idle,
            next: cur,
            image: Vec::new(),
            dead: Vec::new(),
            idx: 0,
            trace: Ghost(Seq::empty()),
            d0,
            sb0: Ghost(cur),
            io: Ghost(IoV::List),
        }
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
        ensures
            final(self).trace@ == old(self).trace@.push(x),
            final(self).cur == old(self).cur,
            final(self).max_id == old(self).max_id,
            final(self).phase == old(self).phase,
            final(self).next == old(self).next,
            final(self).image == old(self).image,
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

    /// Start a run: write checkpoint `id` (`image`, `blocks` blocks, the
    /// state at `epoch`, with log generations `log_gen..` holding what
    /// follows) and switch the manifest to it.
    pub fn start(&mut self, id: u64, epoch: u64, log_gen: u64, image: Vec<u8>, blocks: u64) -> (c: CCmd)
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
                ReqV { id, epoch, log_gen, image: image@, blocks },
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
            < self.cur.ckpt_epoch {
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
            max_id(final(self).sb0(), final(self).trace()) == max_id(old(self).sb0(), old(self).trace()),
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
        if idle {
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
            CPhase::Idle => {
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

} // verus!
