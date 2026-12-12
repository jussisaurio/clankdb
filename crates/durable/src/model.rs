//! Vocabulary shared by the machines: file ids, IO commands, the ghost
//! trace, and the abstract disk model the trace is judged by.
//!
//! DISK MODEL (`DiskM`, mirrors `SimVfs` in crates/clank):
//! * per file: `data` (what reads return), `durable` (what survives a power
//!   loss: the contents at the last completed fsync) and `pending` (the
//!   writes since that fsync, which a crash may apply, lose or tear);
//! * the directory: `files` (current entries), `dnames` (entries that are
//!   durable: present at the last completed directory sync) and `grave`
//!   (removed files whose name was durable; a crash may bring them back).
//!
//! The model advances only on completed operations (`Fact::Done` with a
//! non-error result). A failed operation is modelled as having no effect.
//! The machines never rely on the effect of a failed operation: the log
//! writer and recovery stop at the first failure, and a failed checkpoint
//! only ever touched a file or manifest slot that the next attempt
//! rewrites in full before anything depends on it.
//!
//! A completed read teaches the model the file's data (reads return the
//! page-cache contents by definition).
use clank_wal::*;
// Used only by proofs, which rustc builds erase: import it only when
// Verus keeps the ghost code.
#[cfg(verus_keep_ghost)]
use vstd::bytes::*;
use vstd::prelude::*;

verus! {

broadcast use clank_wal::codec::le::group_le;

/// The files of a database directory. The driver maps them to names
/// (`MANIFEST`, `log.<g>`, `ckpt.<i>`, `data`); this mapping is trusted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FileId {
    Manifest,
    Log(u64),
    Ckpt(u64),
    /// The page file of the page checkpointer (`pager`): every superblock
    /// names it.
    Pages,
}

/// A whole-file read continues through a final one-byte probe at the
/// advertised end. A short positive read is progress, never completion.
pub enum ReadProgress {
    More(usize),
    Complete,
    EarlyEnd,
    Invalid,
}

/// Decide from an observed byte count alone. The driver supplies the
/// actual bytes and retries interrupted calls without moving the cursor.
pub fn read_progress(expected: usize, filled: usize, count: usize) -> (r: ReadProgress)
    ensures
        r is Complete <==> filled == expected && count == 0,
        r is EarlyEnd <==> filled < expected && count == 0,
        r is Invalid <==> filled + count > expected,
        r is More ==> filled < r->More_0 <= expected && r->More_0 == filled + count,
{
    if filled > expected || count > expected - filled {
        ReadProgress::Invalid
    } else if count > 0 {
        ReadProgress::More(filled + count)
    } else if filled == expected {
        ReadProgress::Complete
    } else {
        ReadProgress::EarlyEnd
    }
}

/// One IO command for the driver to execute.
pub enum Io {
    /// List the directory (result: the canonical file ids present).
    List,
    Open(FileId),
    /// Read the whole file (result: its bytes).
    Read(FileId),
    /// Fail if the name exists. Both creation operations have the same
    /// disk effect on success. Recovery checks the concrete command mode
    /// separately in r_cmd_ok, before the driver executes it.
    CreateNew(FileId),
    /// Create or truncate.
    Create(FileId),
    WriteAt(FileId, u64, Vec<u8>),
    Sync(FileId),
    SyncDir,
    Remove(FileId),
}

pub enum IoV {
    List,
    Open(FileId),
    Read(FileId),
    Create(FileId),
    WriteAt(FileId, u64, Seq<u8>),
    Sync(FileId),
    SyncDir,
    Remove(FileId),
}

impl View for Io {
    type V = IoV;

    open spec fn view(&self) -> IoV {
        match self {
            Io::List => IoV::List,
            Io::Open(f) => IoV::Open(*f),
            Io::Read(f) => IoV::Read(*f),
            Io::CreateNew(f) => IoV::Create(*f),
            Io::Create(f) => IoV::Create(*f),
            Io::WriteAt(f, o, b) => IoV::WriteAt(*f, *o, b@),
            Io::Sync(f) => IoV::Sync(*f),
            Io::SyncDir => IoV::SyncDir,
            Io::Remove(f) => IoV::Remove(*f),
        }
    }
}

/// The result of an IO command, as the driver reports it.
pub enum Res {
    Ok,
    Err,
    /// `Read`: the file's bytes.
    Data(Vec<u8>),
    /// `List`: the canonical files present, and whether non-canonical
    /// `log.*` / `ckpt.*` names are present too.
    Names(Vec<FileId>, bool),
}

pub enum ResV {
    Ok,
    Err,
    Data(Seq<u8>),
    Names(Seq<FileId>, bool),
}

impl View for Res {
    type V = ResV;

    open spec fn view(&self) -> ResV {
        match self {
            Res::Ok => ResV::Ok,
            Res::Err => ResV::Err,
            Res::Data(b) => ResV::Data(b@),
            Res::Names(n, x) => ResV::Names(n@, *x),
        }
    }
}

/// One entry of a machine's ghost trace.
pub enum Fact {
    /// IO command emitted.
    Issue(IoV),
    /// Its completion, reported by the driver.
    Done(IoV, ResV),
    /// Log writer: epoch, generation, first block, mark (the blocks of the
    /// generation synced when it was framed), payload.
    Framed(u64, u64, u64, u64, Seq<u8>),
    Publish(u64),
    Ack(u64),
    /// Log writer switched to this generation.
    Rotated(u64),
    /// Reserve a fresh checkpoint file. A partial image cannot be named.
    BeginImage(u64),
    /// Checkpointer request: id, epoch, log_gen, image, blocks.
    Request(u64, u64, u64, Seq<u8>, u64),
    /// Page checkpointer request: epoch, log_gen, root, and the page image
    /// of the superblock it makes (block number to the block's bytes).
    PageRequest(u64, u64, u64, IMap<int, Seq<u8>>),
    /// Checkpointer: a manifest naming this superblock is durable.
    Switched(Superblock),
    Finished(Superblock),
    /// Recovery: the superblock it recovers from.
    Picked(Superblock),
    /// Recovery: records handed out for replay, from this file.
    Replay(FileId, Seq<RecordV>),
    /// Recovery done: superblock, new log generation, epoch.
    Recovered(Superblock, u64, u64),
    /// External poison (the database failed elsewhere).
    Poisoned,
    /// Failure reported to the driver.
    Fail,
}

// ------------------------------------------------------------- disk model

pub struct FileM {
    pub data: Seq<u8>,
    pub durable: Seq<u8>,
    pub pending: Seq<(int, Seq<u8>)>,
}

pub struct DiskM {
    pub files: Map<FileId, FileM>,
    pub dnames: Set<FileId>,
    pub grave: Map<FileId, Seq<u8>>,
}

pub open spec fn empty_file() -> FileM {
    FileM { data: Seq::empty(), durable: Seq::empty(), pending: Seq::empty() }
}

/// `d` with `b` written at `off` (zero-extended if `off` is past the end).
pub open spec fn write_into(d: Seq<u8>, off: int, b: Seq<u8>) -> Seq<u8> {
    let n = if off + b.len() > d.len() {
        off + b.len()
    } else {
        d.len() as int
    };
    Seq::new(
        n as nat,
        |i: int|
            if off <= i < off + b.len() {
                b[i - off]
            } else if i < d.len() {
                d[i]
            } else {
                0u8
            },
    )
}

/// The effect of one completed IO command.
pub open spec fn io_effect(d: DiskM, io: IoV, r: ResV) -> DiskM {
    if r is Err {
        d
    } else {
        match io {
            IoV::Open(f) => if d.files.contains_key(f) {
                d
            } else {
                DiskM { files: d.files.insert(f, empty_file()), ..d }
            },
            IoV::Read(f) => match r {
                ResV::Data(b) => {
                    let m = if d.files.contains_key(f) {
                        d.files[f]
                    } else {
                        empty_file()
                    };
                    DiskM { files: d.files.insert(f, FileM { data: b, ..m }), ..d }
                },
                _ => d,
            },
            IoV::Create(f) => {
                let keep = d.dnames.contains(f) && d.files.contains_key(f);
                let m = FileM {
                    data: Seq::empty(),
                    durable: if keep {
                        d.files[f].durable
                    } else {
                        Seq::empty()
                    },
                    pending: Seq::empty(),
                };
                DiskM { files: d.files.insert(f, m), ..d }
            },
            IoV::WriteAt(f, off, b) => if d.files.contains_key(f) {
                let m = d.files[f];
                let m2 = FileM {
                    data: write_into(m.data, off as int, b),
                    pending: m.pending.push((off as int, b)),
                    ..m
                };
                DiskM { files: d.files.insert(f, m2), ..d }
            } else {
                d
            },
            IoV::Sync(f) => if d.files.contains_key(f) {
                let m = d.files[f];
                DiskM { files: d.files.insert(f, FileM { durable: m.data, pending: Seq::empty(), ..m }), ..d }
            } else {
                d
            },
            IoV::SyncDir => DiskM { dnames: d.files.dom(), grave: Map::empty(), ..d },
            IoV::Remove(f) => DiskM {
                files: d.files.remove(f),
                grave: if d.dnames.contains(f) && d.files.contains_key(f) {
                    d.grave.insert(f, d.files[f].durable)
                } else {
                    d.grave
                },
                ..d
            },
            IoV::List => d,
        }
    }
}

/// The file an IO command acts on, if any.
pub open spec fn io_file(io: IoV) -> Option<FileId> {
    match io {
        IoV::Open(f) => Some(f),
        IoV::Read(f) => Some(f),
        IoV::Create(f) => Some(f),
        IoV::WriteAt(f, _, _) => Some(f),
        IoV::Sync(f) => Some(f),
        IoV::Remove(f) => Some(f),
        IoV::List => None,
        IoV::SyncDir => None,
    }
}

/// A command on another file leaves file `f` alone.
pub proof fn lemma_keep(d: DiskM, io: IoV, r: ResV, f: FileId)
    requires
        io_file(io) != Some(f),
    ensures
        io_effect(d, io, r).files.contains_key(f) == d.files.contains_key(f),
        d.files.contains_key(f) ==> io_effect(d, io, r).files[f] == d.files[f],
        d.files.contains_key(f) && d.dnames.contains(f) ==> io_effect(d, io, r).dnames.contains(f),
{
}

/// The disk after the completed operations of trace `t`, from `d0`.
pub open spec fn disk_of(d0: DiskM, t: Seq<Fact>) -> DiskM
    decreases t.len(),
{
    if t.len() == 0 {
        d0
    } else {
        let d = disk_of(d0, t.drop_last());
        match t.last() {
            Fact::Done(io, r) => io_effect(d, io, r),
            _ => d,
        }
    }
}

/// TRUTHFUL RESULTS. The model leaves the results of a listing and of a
/// read free; `truthful` ties them to the disk they ran on: a completed
/// listing names exactly the files present, and a completed read returns
/// the file's contents. The driver lists the whole directory and reads
/// whole files, so every result of a trace from `d0` is truthful
/// (`every(t, tq(d0))`): an environment assumption (DESIGN.md), which a
/// theorem that needs it takes as a hypothesis.
pub open spec fn truthful(d: DiskM, x: Fact) -> bool {
    match x {
        Fact::Done(IoV::List, ResV::Names(n, _)) => forall|f: FileId|
            #![trigger n.contains(f)]
            #![trigger d.files.contains_key(f)]
            n.contains(f) <==> d.files.contains_key(f),
        Fact::Done(IoV::Read(f), ResV::Data(b)) => d.files.contains_key(f) && b == d.files[f].data,
        _ => true,
    }
}

pub open spec fn tq(d0: DiskM) -> spec_fn(Seq<Fact>, Fact) -> bool {
    |t: Seq<Fact>, x: Fact| truthful(disk_of(d0, t), x)
}

/// File `f` was never made on `d`: no entry, no durable name.
pub open spec fn unborn(d: DiskM, f: FileId) -> bool {
    !d.files.contains_key(f) && !d.dnames.contains(f)
}

/// No log generation above `g` was ever made on `d`.
pub open spec fn logs_fresh(d: DiskM, g: u64) -> bool {
    forall|h: u64| h > g ==> #[trigger] unborn(d, FileId::Log(h))
}

/// No checkpoint above `i` was ever made on `d`.
pub open spec fn ckpts_fresh(d: DiskM, i: u64) -> bool {
    forall|j: u64| j > i ==> #[trigger] unborn(d, FileId::Ckpt(j))
}

/// A command that does not (re)make `f` keeps it unborn.
pub proof fn lemma_unborn_keep(d: DiskM, io: IoV, r: ResV, f: FileId)
    requires
        unborn(d, f),
        io != IoV::Create(f),
        io != IoV::Open(f),
        io != IoV::Read(f),
    ensures
        unborn(io_effect(d, io, r), f),
{
    if io_file(io) != Some(f) {
        lemma_keep(d, io, r, f);
    }
}

// ------------------------------------------------------------- traces

pub proof fn lemma_disk_push(d0: DiskM, t: Seq<Fact>, x: Fact)
    ensures
        disk_of(d0, t.push(x)) == (match x {
            Fact::Done(io, r) => io_effect(disk_of(d0, t), io, r),
            _ => disk_of(d0, t),
        }),
{
    assert(t.push(x).drop_last() =~= t);
}

/// `q` held at every point of `t`: for each entry, `q(entries before it, entry)`.
pub open spec fn every(t: Seq<Fact>, q: spec_fn(Seq<Fact>, Fact) -> bool) -> bool {
    forall|i: int| 0 <= i < t.len() ==> #[trigger] q(t.take(i), t[i])
}

pub proof fn lemma_every_push(t: Seq<Fact>, x: Fact, q: spec_fn(Seq<Fact>, Fact) -> bool)
    requires
        every(t, q),
        q(t, x),
    ensures
        every(t.push(x), q),
{
    let t2 = t.push(x);
    assert forall|i: int| 0 <= i < t2.len() implies #[trigger] q(t2.take(i), t2[i]) by {
        if i < t.len() {
            assert(t2.take(i) =~= t.take(i));
            assert(q(t.take(i), t[i]));
        } else {
            assert(t2.take(i) =~= t);
        }
    }
}

/// `b` extends `a` (a prefix relation whose transitivity the solver sees).
pub open spec fn grows(a: Seq<Fact>, b: Seq<Fact>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

pub proof fn lemma_grows_prefix(a: Seq<Fact>, b: Seq<Fact>)
    requires
        grows(a, b),
    ensures
        a.is_prefix_of(b),
{
    assert(a =~= b.subrange(0, a.len() as int));
}

pub proof fn lemma_prefix_push(a: Seq<Fact>, x: Fact)
    ensures
        a.is_prefix_of(a.push(x)),
{
    assert(a =~= a.push(x).subrange(0, a.len() as int));
}

/// The completions of `t`, in order: all of `t` that `disk_of` reads.
pub open spec fn dones(t: Seq<Fact>) -> Seq<Fact>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        let s = dones(t.drop_last());
        if t.last() is Done {
            s.push(t.last())
        } else {
            s
        }
    }
}

pub broadcast proof fn lemma_dones_push(t: Seq<Fact>, x: Fact)
    ensures
        #[trigger] dones(t.push(x)) == if x is Done {
            dones(t).push(x)
        } else {
            dones(t)
        },
{
    assert(t.push(x).drop_last() =~= t);
}

/// The disk a trace leaves depends only on its completions.
pub proof fn lemma_dones_disk(d0: DiskM, t: Seq<Fact>)
    ensures
        disk_of(d0, t) == disk_of(d0, dones(t)),
    decreases t.len(),
{
    if t.len() > 0 {
        let s = t.drop_last();
        lemma_dones_disk(d0, s);
        assert(s.push(t.last()) =~= t);
        lemma_dones_push(s, t.last());
        lemma_disk_push(d0, dones(s), t.last());
    }
}

pub proof fn lemma_dones_grows(s: Seq<Fact>, t: Seq<Fact>)
    requires
        grows(s, t),
    ensures
        grows(dones(s), dones(t)),
    decreases t.len(),
{
    if s.len() < t.len() {
        let u = t.drop_last();
        lemma_dones_grows(s, u);
        assert(u.push(t.last()) =~= t);
        lemma_dones_push(u, t.last());
    } else {
        assert(s =~= t);
    }
}

/// Trace `t` extends `s` by the completions `n` (and other facts): the
/// disk advances by them, and the results in `t` are truthful if those in
/// `s` and `n` are (`n` holds at most one completion).
pub proof fn lemma_dones_ext(d0: DiskM, s: Seq<Fact>, t: Seq<Fact>, n: Seq<Fact>)
    requires
        grows(s, t),
        dones(t) == dones(s) + n,
        n.len() <= 1,
    ensures
        disk_of(d0, t) == disk_of(d0, dones(s) + n),
        n.len() == 1 ==> disk_of(d0, t) == (match n[0] {
            Fact::Done(io, r) => io_effect(disk_of(d0, s), io, r),
            _ => disk_of(d0, s),
        }),
        n.len() == 0 ==> disk_of(d0, t) == disk_of(d0, s),
        every(s, tq(d0)) && (n.len() == 1 ==> truthful(disk_of(d0, s), n[0])) ==> every(t, tq(d0)),
{
    lemma_dones_disk(d0, s);
    lemma_dones_disk(d0, t);
    if n.len() == 0 {
        assert(dones(s) + n =~= dones(s));
    } else {
        assert(dones(s) + n =~= dones(s).push(n[0]));
        lemma_disk_push(d0, dones(s), n[0]);
    }
    if every(s, tq(d0)) && (n.len() == 1 ==> truthful(disk_of(d0, s), n[0])) {
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] tq(d0)(t.take(i), t[i]) by {
            if i < s.len() {
                assert(t.take(i) =~= s.take(i));
                assert(tq(d0)(s.take(i), s[i]));
            } else if t[i] is Done {
                let u = t.take(i);
                let v = t.take(i + 1);
                lemma_dones_grows(s, u);
                lemma_dones_grows(v, t);
                assert(u.push(t[i]) =~= v);
                lemma_dones_push(u, t[i]);
                assert(dones(u) =~= dones(s));
                assert(t[i] == dones(v)[dones(s).len() as int]);
                lemma_dones_disk(d0, u);
            }
        }
    }
}

pub open spec fn is_failure(x: Fact) -> bool {
    match x {
        Fact::Done(_, ResV::Err) => true,
        Fact::Poisoned => true,
        Fact::Fail => true,
        _ => false,
    }
}

/// Some IO failed, or a failure was reported or imposed, in `t`.
pub open spec fn failed(t: Seq<Fact>) -> bool {
    exists|i: int| 0 <= i < t.len() && #[trigger] is_failure(t[i])
}

pub proof fn lemma_failed_push(t: Seq<Fact>, x: Fact)
    ensures
        failed(t.push(x)) == (failed(t) || is_failure(x)),
{
    let t2 = t.push(x);
    if failed(t) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] is_failure(t[i]);
        assert(t2[i] == t[i]);
    }
    if is_failure(x) {
        assert(t2[t.len() as int] == x);
    }
    if failed(t2) {
        let i = choose|i: int| 0 <= i < t2.len() && #[trigger] is_failure(t2[i]);
        if i < t.len() {
            assert(t2[i] == t[i]);
        }
    }
}

/// `f` was created and a directory sync completed afterwards, both in `t`.
pub open spec fn created_synced(t: Seq<Fact>, f: FileId) -> bool {
    exists|j: int, k: int|
        0 <= j < k < t.len() && #[trigger] t[j] == Fact::Done(IoV::Create(f), ResV::Ok) && #[trigger] t[k]
            == Fact::Done(IoV::SyncDir, ResV::Ok)
}

pub proof fn lemma_created_synced_push(t: Seq<Fact>, x: Fact, f: FileId)
    requires
        created_synced(t, f),
    ensures
        created_synced(t.push(x), f),
{
    let (j, k) = choose|j: int, k: int|
        0 <= j < k < t.len() && #[trigger] t[j] == Fact::Done(IoV::Create(f), ResV::Ok) && #[trigger] t[k]
            == Fact::Done(IoV::SyncDir, ResV::Ok);
    assert(t.push(x)[j] == t[j]);
    assert(t.push(x)[k] == t[k]);
}

// ------------------------------------------------------------- framing

/// The blocks of a log holding `ps` (opaque payloads) with marks `ms`,
/// numbered from 0; exactly what `frame_record` produces when called with
/// consecutive `first_block`s starting at 0 and payload `k`'s mark
/// `mark_of(ms, k)`. Mirrors `clank_wal::log_blocks`.
pub open spec fn pl_blocks(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>) -> Seq<Seq<u8>>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        let prev = pl_blocks(gen, ps.drop_last(), ms);
        prev + frame(gen, prev.len(), mark_of(ms, ps.len() - 1), ps.last())
    }
}

/// The blocks of `ps` depend only on the marks of its payloads.
pub proof fn lemma_pl_marks(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>, ms2: Seq<u64>)
    requires
        forall|k: int| 0 <= k < ps.len() ==> #[trigger] mark_of(ms, k) == mark_of(ms2, k),
    ensures
        pl_blocks(gen, ps, ms) == pl_blocks(gen, ps, ms2),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_pl_marks(gen, ps.drop_last(), ms, ms2);
        assert(mark_of(ms, ps.len() - 1) == mark_of(ms2, ps.len() - 1));
    }
}

/// A mark appended past the payloads leaves their blocks alone.
pub proof fn lemma_pl_mark_push(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>, m: u64)
    requires
        ps.len() <= ms.len(),
    ensures
        pl_blocks(gen, ps, ms.push(m)) == pl_blocks(gen, ps, ms),
{
    assert forall|k: int| 0 <= k < ps.len() implies #[trigger] mark_of(ms.push(m), k) == mark_of(ms, k) by {
        assert(ms.push(m)[k] == ms[k]);
    }
    lemma_pl_marks(gen, ps, ms.push(m), ms);
}

pub open spec fn enc_records(recs: Seq<RecordV>) -> Seq<Seq<u8>> {
    recs.map_values(|r: RecordV| enc_record(r))
}

/// With encoded records as payloads, `pl_blocks` is wal's `log_blocks`.
pub proof fn lemma_log_blocks_pl(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>)
    ensures
        log_blocks(gen, recs, ms) == pl_blocks(gen, enc_records(recs), ms),
    decreases recs.len(),
{
    if recs.len() > 0 {
        lemma_log_blocks_pl(gen, recs.drop_last(), ms);
        assert(enc_records(recs).drop_last() =~= enc_records(recs.drop_last()));
    } else {
        assert(enc_records(recs) =~= Seq::<Seq<u8>>::empty());
    }
}

pub proof fn lemma_pl_push(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>, p: Seq<u8>)
    ensures
        pl_blocks(gen, ps.push(p), ms) == pl_blocks(gen, ps, ms) + frame(
            gen,
            pl_blocks(gen, ps, ms).len(),
            mark_of(ms, ps.len() as int),
            p,
        ),
{
    assert(ps.push(p).drop_last() =~= ps);
}

pub proof fn lemma_flatten_cat(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    ensures
        flatten(a + b) == flatten(a) + flatten(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flatten(a) + flatten(b) =~= flatten(a));
    } else {
        lemma_flatten_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(flatten(a) + flatten(b.drop_last()) + b.last() =~= flatten(a) + (flatten(b.drop_last())
            + b.last()));
    }
}

pub proof fn lemma_chunk_len(p: Seq<u8>, i: nat)
    requires
        i < nblocks(p.len()),
    ensures
        i * PAYLOAD_MAX <= p.len(),
        chunk_of(p, i).len() <= PAYLOAD_MAX,
{
    let n = p.len();
    if n > 0 {
        let q = ((n + PAYLOAD_MAX - 1) as int / (PAYLOAD_MAX as int)) as nat;
        assert(i + 1 <= q);
        assert(q * 4056 <= n + 4055) by (nonlinear_arith)
            requires
                q == (n + 4055) as int / 4056int,
        ;
        assert((i + 1) * 4056 <= q * 4056) by (nonlinear_arith)
            requires
                i + 1 <= q,
        ;
        assert(i * 4056 + 4056 == (i + 1) * 4056) by (nonlinear_arith);
    } else {
        assert(i == 0);
    }
}

pub proof fn lemma_nblocks_le(n: nat)
    ensures
        1 <= nblocks(n) <= n + 1,
{
    if n > 0 {
        let q = ((n + PAYLOAD_MAX - 1) as int / (PAYLOAD_MAX as int));
        assert(q <= n) by (nonlinear_arith)
            requires
                q == (n + 4055) as int / 4056int,
                n >= 1,
        ;
        assert(q >= 1) by (nonlinear_arith)
            requires
                q == (n + 4055) as int / 4056int,
                n >= 1,
        ;
    }
}

pub proof fn lemma_block_len(gen: u64, no: u64, mark: u64, flags: u8, chunk: Seq<u8>)
    requires
        chunk.len() <= PAYLOAD_MAX,
    ensures
        block_bytes(gen, no, mark, flags, chunk).len() == BLOCK_SIZE,
{
    let pre = header_prefix(gen, no, chunk.len() as u32, flags, mark);
    assert(pre.len() == 36);
}

pub open spec fn all_blocks(s: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).len() == BLOCK_SIZE
}

pub proof fn lemma_frame_blocks(gen: u64, first: nat, mark: u64, p: Seq<u8>)
    ensures
        all_blocks(frame(gen, first, mark, p)),
        frame(gen, first, mark, p).len() == nblocks(p.len()),
        frame(gen, first, mark, p).len() >= 1,
{
    let k = nblocks(p.len());
    assert forall|i: int| 0 <= i < frame(gen, first, mark, p).len() implies (#[trigger] frame(
        gen,
        first,
        mark,
        p,
    )[i]).len() == BLOCK_SIZE by {
        lemma_chunk_len(p, i as nat);
        lemma_block_len(gen, (first + i) as u64, mark, frame_flags(i as nat, k), chunk_of(p, i as nat));
    }
    if p.len() > 0 {
        assert(((p.len() + PAYLOAD_MAX - 1) as int / (PAYLOAD_MAX as int)) >= 1);
    }
}

pub proof fn lemma_flatten_len(s: Seq<Seq<u8>>)
    requires
        all_blocks(s),
    ensures
        flatten(s).len() == BLOCK_SIZE * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(all_blocks(s.drop_last()));
        lemma_flatten_len(s.drop_last());
        assert(s.last() == s[s.len() - 1]);
        assert(BLOCK_SIZE * (s.len() - 1) + BLOCK_SIZE == BLOCK_SIZE * s.len()) by (nonlinear_arith);
    }
}

pub proof fn lemma_pl_blocks(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>)
    ensures
        all_blocks(pl_blocks(gen, ps, ms)),
        flatten(pl_blocks(gen, ps, ms)).len() == BLOCK_SIZE * pl_blocks(gen, ps, ms).len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_pl_blocks(gen, ps.drop_last(), ms);
        let prev = pl_blocks(gen, ps.drop_last(), ms);
        let mk = mark_of(ms, ps.len() - 1);
        let fr = frame(gen, prev.len(), mk, ps.last());
        lemma_frame_blocks(gen, prev.len(), mk, ps.last());
        assert forall|i: int| 0 <= i < (prev + fr).len() implies (#[trigger] (prev + fr)[i]).len()
            == BLOCK_SIZE by {
            if i < prev.len() {
                assert((prev + fr)[i] == prev[i]);
            } else {
                assert((prev + fr)[i] == fr[i - prev.len()]);
            }
        }
    }
    lemma_flatten_len(pl_blocks(gen, ps, ms));
}

/// The blocks of a prefix of the payloads are a prefix of the blocks.
pub proof fn lemma_pl_prefix(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>, k: int)
    requires
        0 <= k <= ps.len(),
    ensures
        pl_blocks(gen, ps.take(k), ms).len() <= pl_blocks(gen, ps, ms).len(),
        pl_blocks(gen, ps, ms) == pl_blocks(gen, ps.take(k), ms) + pl_blocks(gen, ps, ms).skip(
            pl_blocks(gen, ps.take(k), ms).len() as int,
        ),
    decreases ps.len() - k,
{
    if k == ps.len() {
        assert(ps.take(k) =~= ps);
        assert(pl_blocks(gen, ps, ms).skip(pl_blocks(gen, ps, ms).len() as int) =~= Seq::<Seq<u8>>::empty());
        assert(pl_blocks(gen, ps, ms) + Seq::<Seq<u8>>::empty() =~= pl_blocks(gen, ps, ms));
    } else {
        lemma_pl_prefix(gen, ps.drop_last(), ms, k);
        assert(ps.drop_last().take(k) =~= ps.take(k));
        let a = pl_blocks(gen, ps.take(k), ms);
        let b = pl_blocks(gen, ps.drop_last(), ms);
        let c = pl_blocks(gen, ps, ms);
        assert(c == b + frame(gen, b.len(), mark_of(ms, ps.len() - 1), ps.last()));
        assert(c =~= a + c.skip(a.len() as int)) by {
            assert(b =~= a + b.skip(a.len() as int));
        }
    }
}

// ------------------------------------------------------------- writes

pub proof fn lemma_write_append(d: Seq<u8>, b: Seq<u8>)
    ensures
        write_into(d, d.len() as int, b) == d + b,
{
    assert(write_into(d, d.len() as int, b) =~= d + b);
}

pub proof fn lemma_write_inside(d: Seq<u8>, off: int, b: Seq<u8>)
    requires
        0 <= off,
        off + b.len() <= d.len(),
    ensures
        write_into(d, off, b).len() == d.len(),
        write_into(d, off, b).subrange(off, off + b.len()) == b,
        forall|i: int|
            0 <= i < d.len() && !(off <= i < off + b.len()) ==> #[trigger] write_into(d, off, b)[i] == d[i],
{
    assert(write_into(d, off, b).subrange(off, off + b.len()) =~= b);
}

/// Bytes outside the written range keep their old values.
pub proof fn lemma_write_outside(d: Seq<u8>, off: int, b: Seq<u8>, a: int, n: int)
    requires
        0 <= a,
        0 <= n,
        0 <= off,
        a + n <= d.len(),
        a + n <= off || off + b.len() <= a,
    ensures
        write_into(d, off, b).len() >= d.len(),
        write_into(d, off, b).subrange(a, a + n) == d.subrange(a, a + n),
{
    assert(write_into(d, off, b).subrange(a, a + n) =~= d.subrange(a, a + n));
}

/// Bytes inside the written range are the written ones.
pub proof fn lemma_write_within(d: Seq<u8>, off: int, b: Seq<u8>, a: int, n: int)
    requires
        0 <= off <= a,
        0 <= n,
        a + n <= off + b.len(),
    ensures
        write_into(d, off, b).len() >= off + b.len(),
        write_into(d, off, b).subrange(a, a + n) == b.subrange(a - off, a - off + n),
{
    assert(write_into(d, off, b).subrange(a, a + n) =~= b.subrange(a - off, a - off + n));
}

// ------------------------------------------------------------- superblocks

/// The 4 KiB manifest slot image of `s`.
pub open spec fn slot_bytes(s: Superblock) -> Seq<u8> {
    enc_superblock(s) + Seq::new((SB_SLOT - SB_SIZE) as nat, |i: int| 0u8)
}

/// Slot `k` of manifest image `m` holds a valid superblock `s`, in the slot
/// its sequence number selects.
pub open spec fn slot_sb(m: Seq<u8>, k: int, s: Superblock) -> bool {
    &&& 0 <= k < 2
    &&& m.len() >= (k + 1) * SB_SLOT
    &&& s.seq % 2 == k
    &&& m.subrange(k * SB_SLOT, k * SB_SLOT + SB_SIZE) == enc_superblock(s)
}

/// Manifest image `m` names `s`: recovery picks `s` from it (both slots
/// are whole, `s` is valid in its slot and the other slot holds nothing
/// newer).
pub open spec fn names_sb(m: Seq<u8>, s: Superblock) -> bool {
    &&& m.len() >= 2 * SB_SLOT
    &&& slot_sb(m, (s.seq % 2) as int, s)
    &&& forall|o: Superblock| #[trigger] slot_sb(m, 1 - (s.seq % 2) as int, o) ==> o.seq < s.seq
}

/// Files that superblock `s` needs: the manifest, its checkpoint, and every
/// log generation from `log_gen` on.
pub open spec fn named(s: Superblock, f: FileId) -> bool {
    match f {
        FileId::Manifest => true,
        FileId::Ckpt(i) => i == s.ckpt_id,
        FileId::Log(g) => g >= s.log_gen,
        FileId::Pages => true,
    }
}

pub proof fn lemma_sb_layout(s: Superblock)
    ensures
        enc_superblock(s).len() == SB_SIZE,
        enc_superblock(s).subrange(8, 16) == spec_u64_to_le_bytes(s.seq),
        enc_superblock(s).subrange(16, 24) == spec_u64_to_le_bytes(s.ckpt_epoch),
        enc_superblock(s).subrange(24, 32) == spec_u64_to_le_bytes(s.ckpt_id),
        enc_superblock(s).subrange(32, 40) == spec_u64_to_le_bytes(s.ckpt_blocks),
        enc_superblock(s).subrange(40, 48) == spec_u64_to_le_bytes(s.log_gen),
{
    let e = enc_superblock(s);
    assert(sb_body(s).len() == 48);
    assert(e.subrange(8, 16) =~= spec_u64_to_le_bytes(s.seq));
    assert(e.subrange(16, 24) =~= spec_u64_to_le_bytes(s.ckpt_epoch));
    assert(e.subrange(24, 32) =~= spec_u64_to_le_bytes(s.ckpt_id));
    assert(e.subrange(32, 40) =~= spec_u64_to_le_bytes(s.ckpt_blocks));
    assert(e.subrange(40, 48) =~= spec_u64_to_le_bytes(s.log_gen));
}

pub proof fn lemma_sb_inj(a: Superblock, b: Superblock)
    requires
        enc_superblock(a) == enc_superblock(b),
    ensures
        a == b,
{
    lemma_sb_layout(a);
    lemma_sb_layout(b);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(a.seq)) == a.seq);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(b.seq)) == b.seq);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(a.ckpt_epoch)) == a.ckpt_epoch);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(b.ckpt_epoch)) == b.ckpt_epoch);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(a.ckpt_id)) == a.ckpt_id);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(b.ckpt_id)) == b.ckpt_id);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(a.ckpt_blocks)) == a.ckpt_blocks);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(b.ckpt_blocks)) == b.ckpt_blocks);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(a.log_gen)) == a.log_gen);
    assert(spec_u64_from_le_bytes(spec_u64_to_le_bytes(b.log_gen)) == b.log_gen);
}

/// A superblock whose encoding has zero bytes 8..16 has sequence number 0.
pub proof fn lemma_sb_zero_seq(s: Superblock)
    requires
        enc_superblock(s).subrange(8, 16) == Seq::new(8, |i: int| 0u8),
    ensures
        s.seq == 0,
{
    lemma_sb_layout(s);
    spec_u64_to_le_bytes_to_open(s.seq);
    let x = s.seq;
    let o = spec_u64_to_le_bytes_open(x);
    assert(o[0] == 0u8 && o[1] == 0u8 && o[2] == 0u8 && o[3] == 0u8);
    assert(o[4] == 0u8 && o[5] == 0u8 && o[6] == 0u8 && o[7] == 0u8);
    assert(x == 0) by (bit_vector)
        requires
            (x & 0xff) as u8 == 0u8,
            ((x >> 8) & 0xff) as u8 == 0u8,
            ((x >> 16) & 0xff) as u8 == 0u8,
            ((x >> 24) & 0xff) as u8 == 0u8,
            ((x >> 32) & 0xff) as u8 == 0u8,
            ((x >> 40) & 0xff) as u8 == 0u8,
            ((x >> 48) & 0xff) as u8 == 0u8,
            ((x >> 56) & 0xff) as u8 == 0u8,
    ;
}

/// Exec: the slot image of `s`.
pub fn slot_image(s: &Superblock) -> (v: Vec<u8>)
    ensures
        v@ == slot_bytes(*s),
{
    let mut v = encode_superblock(s);
    proof {
        lemma_sb_layout(*s);
    }
    v.resize(SB_SLOT, 0u8);
    assert(v@ =~= slot_bytes(*s));
    v
}

// ------------------------------------------------------------- crash images

/// Page `i` of byte image `s` (`BLOCK_SIZE` bytes, zero past its end).
pub open spec fn pg(s: Seq<u8>, i: int) -> Seq<u8> {
    Seq::new(
        BLOCK_SIZE as nat,
        |j: int|
            if 0 <= i * BLOCK_SIZE + j < s.len() {
                s[i * BLOCK_SIZE + j]
            } else {
                0u8
            },
    )
}

/// `d` after the writes of `ws` whose indices are in `keep`, in order.
pub open spec fn applied(d: Seq<u8>, ws: Seq<(int, Seq<u8>)>, keep: Set<int>) -> Seq<u8>
    decreases ws.len(),
{
    if ws.len() == 0 {
        d
    } else {
        let v = applied(d, ws.drop_last(), keep);
        if keep.contains(ws.len() - 1) {
            write_into(v, ws.last().0, ws.last().1)
        } else {
            v
        }
    }
}

/// Write `w` overlaps page `i`.
pub open spec fn touches(w: (int, Seq<u8>), i: int) -> bool {
    w.0 < (i + 1) * BLOCK_SIZE && i * BLOCK_SIZE < w.0 + w.1.len()
}

/// The bytes of a page of file `f` that its reader checks: a whole log or
/// checkpoint block, or the superblock at the start of a manifest slot.
pub open spec fn key(f: FileId, p: Seq<u8>) -> Seq<u8> {
    match f {
        FileId::Manifest => p.subrange(0, SB_SIZE as int),
        _ => p,
    }
}

/// The reader of file `f` rejects `p` as its page `i`.
pub open spec fn rejects(f: FileId, i: int, p: Seq<u8>) -> bool {
    match f {
        FileId::Log(g) => !block_valid(g, i as u64, p),
        FileId::Ckpt(j) => !block_valid(j, i as u64, p),
        FileId::Manifest => forall|s: Superblock| p.subrange(0, SB_SIZE as int) != #[trigger] enc_superblock(s),
        // A torn or unwritten page may hold anything: the page checkpointer
        // keeps every page a superblock reaches clear of both.
        FileId::Pages => true,
    }
}

/// CRASH MODEL, per page. After a crash, page `i` of file `f` (state `m`)
/// is what its durable contents and some subset of its pending writes
/// leave there, as far as its reader looks; or the page is past the
/// durable contents or under a pending write (torn, stale or garbage) and
/// its reader rejects it.
pub open spec fn crash_page(f: FileId, m: FileM, i: int, p: Seq<u8>) -> bool {
    ||| exists|keep: Set<int>|
        #![trigger applied(m.durable, m.pending, keep)]
        key(f, p) == key(f, pg(applied(m.durable, m.pending, keep), i))
    ||| {
        &&& ((i + 1) * BLOCK_SIZE > m.durable.len() || exists|k: int|
            0 <= k < m.pending.len() && #[trigger] touches(m.pending[k], i))
        &&& rejects(f, i, p)
    }
}

/// `c` is a crash image of file `f` in state `m`: no shorter than its
/// durable contents, no longer than them or the end of one of its pending
/// writes, and every whole page a crash page.
pub open spec fn crash_file(f: FileId, m: FileM, c: Seq<u8>) -> bool {
    &&& c.len() >= m.durable.len()
    &&& c.len() <= m.durable.len() || exists|k: int|
        #![trigger m.pending[k]]
        0 <= k < m.pending.len() && c.len() <= m.pending[k].0 + m.pending[k].1.len()
    &&& forall|i: int|
        0 <= i && (i + 1) * BLOCK_SIZE <= c.len() ==> #[trigger] crash_page(
            f,
            m,
            i,
            c.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE),
        )
}

/// CRASH MODEL. `c` is the disk after power is lost on `d` and restored
/// (as `SimVfs::crash_image`): everything on it is durable; a file with a
/// durable name survives as a crash image of itself; a file without one
/// may survive so too; a removed file whose name is still durable may come
/// back with its durable contents.
pub open spec fn crash_disk(d: DiskM, c: DiskM) -> bool {
    &&& c.dnames == c.files.dom()
    &&& c.grave == Map::<FileId, Seq<u8>>::empty()
    &&& forall|f: FileId| #[trigger]
        c.files.contains_key(f) ==> c.files[f].durable == c.files[f].data && c.files[f].pending.len() == 0
    &&& forall|f: FileId| d.files.contains_key(f) && #[trigger] d.dnames.contains(f) ==> c.files.contains_key(f)
    &&& forall|f: FileId| #[trigger]
        c.files.contains_key(f) ==> (d.files.contains_key(f) && crash_file(f, d.files[f], c.files[f].data)) || (
        d.grave.contains_key(f) && !(d.files.contains_key(f) && d.dnames.contains(f)) && c.files[f].data
            == d.grave[f])
}

/// Write `w` puts whole blocks of `full`, at or past byte `lo`.
pub open spec fn placed(full: Seq<u8>, lo: int, w: (int, Seq<u8>)) -> bool {
    &&& 0 <= lo <= w.0
    &&& w.0 % (BLOCK_SIZE as int) == 0
    &&& w.1.len() % (BLOCK_SIZE as nat) == 0
    &&& w.0 + w.1.len() <= full.len()
    &&& w.1 == full.subrange(w.0, w.0 + w.1.len())
}

/// `v` is `d` followed by whole pages, each the page of `full` or zeros.
pub open spec fn grown(d: Seq<u8>, full: Seq<u8>, v: Seq<u8>) -> bool {
    &&& d.len() <= v.len() <= full.len()
    &&& v.len() % (BLOCK_SIZE as nat) == 0
    &&& forall|j: int| 0 <= j < d.len() ==> #[trigger] v[j] == d[j]
    &&& forall|q: int|
        #![trigger pg(v, q)]
        d.len() <= q * BLOCK_SIZE && (q + 1) * BLOCK_SIZE <= v.len() ==> pg(v, q) == pg(full, q) || pg(v, q)
            == zeros(BLOCK_SIZE as nat)
}

/// wal's crash model (`crash_ok`) for the log of opaque payloads `p` with
/// marks `ms`, of which the first `s` are durable.
pub open spec fn pl_crash_ok(gen: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, s: nat, disk: Seq<Seq<u8>>) -> bool {
    let intended = pl_blocks(gen, p, ms);
    let sb = pl_blocks(gen, p.take(s as int), ms).len();
    &&& s <= p.len()
    &&& forall|k: int| 0 <= k < p.len() ==> #[trigger] mark_of(ms, k) <= sb
    &&& sb <= disk.len()
    &&& forall|i: int| 0 <= i < sb ==> #[trigger] disk[i] == intended[i]
    &&& forall|i: int|
        sb <= i < disk.len() ==> (i < intended.len() && #[trigger] disk[i] == intended[i]) || !block_valid(
            gen,
            i as u64,
            disk[i],
        )
}

/// With encoded records as payloads, `pl_crash_ok` is wal's `crash_ok`.
pub proof fn lemma_pl_crash_ok(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>, s: nat, disk: Seq<Seq<u8>>)
    requires
        pl_crash_ok(gen, enc_records(recs), ms, s, disk),
        forall|i: int| 0 <= i < recs.len() ==> record_encodable(#[trigger] recs[i]),
        log_blocks(gen, recs, ms).len() <= u64::MAX,
    ensures
        crash_ok(gen, recs, ms, s, disk),
{
    lemma_log_blocks_pl(gen, recs, ms);
    lemma_log_blocks_pl(gen, recs.take(s as int), ms);
    assert(enc_records(recs.take(s as int)) =~= enc_records(recs).take(s as int));
    assert(enc_records(recs).len() == recs.len());
}

/// A zero page is no valid block: its length field would be the magic.
pub proof fn lemma_zero_invalid(gen: u64, no: u64)
    ensures
        !block_valid(gen, no, zeros(BLOCK_SIZE as nat)),
{
    let b = zeros(BLOCK_SIZE as nat);
    if block_valid(gen, no, b) {
        let plen = spec_u32_from_le_bytes(b.subrange(20, 24));
        let chunk = b.subrange(40, 40 + plen);
        let mk = blk_mark(b);
        let pre = header_prefix(gen, no, chunk.len() as u32, b[24], mk);
        let body = chunk + zeros((PAYLOAD_MAX - chunk.len()) as nat);
        let bb = block_bytes(gen, no, mk, b[24], chunk);
        assert(bb == pre + spec_u32_to_le_bytes(spec_crc32c(pre + zeros(4) + body)) + body);
        assert(pre.subrange(0, 4) =~= spec_u32_to_le_bytes(MAGIC));
        assert(b.subrange(0, 4) =~= pre.subrange(0, 4));
        assert(b.subrange(20, 24) =~= b.subrange(0, 4));
        assert(plen == MAGIC);
    }
}

/// Page `i` of the concatenation of blocks `s` is block `i`.
pub proof fn lemma_flatten_page(s: Seq<Seq<u8>>, i: int)
    requires
        all_blocks(s),
        0 <= i < s.len(),
    ensures
        pg(flatten(s), i) == s[i],
    decreases s.len(),
{
    let n = s.len() - 1;
    let a = flatten(s.drop_last());
    assert(all_blocks(s.drop_last()));
    lemma_flatten_len(s.drop_last());
    assert(flatten(s) == a + s.last());
    assert(s.last() == s[n]);
    if i < n {
        lemma_flatten_page(s.drop_last(), i);
        assert(s.drop_last()[i] == s[i]);
        assert(pg(flatten(s), i) =~= pg(a, i));
    } else {
        assert(pg(flatten(s), i) =~= s.last());
    }
}

/// A placed write keeps an image grown.
pub proof fn lemma_grow(d: Seq<u8>, full: Seq<u8>, v: Seq<u8>, w: (int, Seq<u8>))
    requires
        grown(d, full, v),
        placed(full, d.len() as int, w),
    ensures
        grown(d, full, write_into(v, w.0, w.1)),
{
    let v2 = write_into(v, w.0, w.1);
    let (off, b) = w;
    assert forall|q: int|
        #![trigger pg(v2, q)]
        d.len() <= q * BLOCK_SIZE && (q + 1) * BLOCK_SIZE <= v2.len() implies pg(v2, q) == pg(full, q) || pg(
            v2,
            q,
        ) == zeros(BLOCK_SIZE as nat) by {
        if off <= q * BLOCK_SIZE && (q + 1) * BLOCK_SIZE <= off + b.len() {
            assert(pg(v2, q) =~= pg(full, q));
        } else if (q + 1) * BLOCK_SIZE <= v.len() {
            assert(pg(v2, q) == pg(v, q)) by {
                assert(pg(v2, q) =~= pg(v, q));
            }
        } else {
            assert(pg(v2, q) =~= zeros(BLOCK_SIZE as nat));
        }
    }
}

/// Any subset of placed writes leaves a grown image.
pub proof fn lemma_applied(d: Seq<u8>, full: Seq<u8>, ws: Seq<(int, Seq<u8>)>, keep: Set<int>)
    requires
        grown(d, full, d),
        forall|k: int| 0 <= k < ws.len() ==> placed(full, d.len() as int, #[trigger] ws[k]),
    ensures
        grown(d, full, applied(d, ws, keep)),
    decreases ws.len(),
{
    if ws.len() > 0 {
        assert forall|k: int| 0 <= k < ws.drop_last().len() implies placed(
            full,
            d.len() as int,
            #[trigger] ws.drop_last()[k],
        ) by {
            assert(ws.drop_last()[k] == ws[k]);
        }
        lemma_applied(d, full, ws.drop_last(), keep);
        if keep.contains(ws.len() - 1) {
            assert(placed(full, d.len() as int, ws[ws.len() - 1]));
            lemma_grow(d, full, applied(d, ws.drop_last(), keep), ws.last());
        }
    }
}

pub proof fn lemma_placed_ext(full: Seq<u8>, more: Seq<u8>, lo: int, w: (int, Seq<u8>))
    requires
        placed(full, lo, w),
    ensures
        placed(full + more, lo, w),
{
    assert((full + more).subrange(w.0, w.0 + w.1.len()) =~= full.subrange(w.0, w.0 + w.1.len()));
}

/// A proper prefix of the payloads has fewer blocks.
pub proof fn lemma_pl_mono(gen: u64, ps: Seq<Seq<u8>>, ms: Seq<u64>, k: int)
    requires
        0 <= k < ps.len(),
    ensures
        pl_blocks(gen, ps.take(k), ms).len() < pl_blocks(gen, ps, ms).len(),
{
    lemma_pl_prefix(gen, ps.drop_last(), ms, k);
    assert(ps.drop_last().take(k) =~= ps.take(k));
    lemma_frame_blocks(gen, pl_blocks(gen, ps.drop_last(), ms).len(), mark_of(ms, ps.len() - 1), ps.last());
}

/// A log or checkpoint file with nothing pending crashes to its own blocks.
pub proof fn lemma_crash_clean(f: FileId, m: FileM, c: Seq<u8>)
    requires
        f is Log || f is Ckpt,
        m.pending.len() == 0,
        crash_file(f, m, c),
    ensures
        disk_blocks(c) == disk_blocks(m.durable),
{
    let d = m.durable;
    assert(c.len() == d.len());
    assert forall|i: int| 0 <= i < disk_blocks(c).len() implies #[trigger] disk_blocks(c)[i] == disk_blocks(
        d,
    )[i] by {
        let page = c.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE);
        assert((i + 1) * BLOCK_SIZE <= c.len()) by (nonlinear_arith)
            requires
                0 <= i < c.len() / (BLOCK_SIZE as nat),
        ;
        assert(crash_page(f, m, i, page));
        let keep = choose|keep: Set<int>|
            #![trigger applied(m.durable, m.pending, keep)]
            key(f, page) == key(f, pg(applied(m.durable, m.pending, keep), i));
        assert(applied(d, m.pending, keep) == d);
        assert(page =~= pg(d, i));
        assert(pg(d, i) =~= d.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE));
    }
    assert(disk_blocks(c) =~= disk_blocks(d));
}

/// THE LOG CRASH LEMMA. A log file whose durable contents are the frames
/// of the first `s` payloads of `p` (with marks `ms`, none past them), and
/// whose pending writes each put whole blocks of the frames of `p` past
/// them, crashes only to images that wal's crash model admits, with those
/// `s` payloads durable.
pub proof fn lemma_crash_log(h: u64, p: Seq<Seq<u8>>, ms: Seq<u64>, s: nat, m: FileM, c: Seq<u8>)
    requires
        s <= p.len(),
        m.durable == flatten(pl_blocks(h, p.take(s as int), ms)),
        forall|k: int| 0 <= k < p.len() ==> #[trigger] mark_of(ms, k) <= pl_blocks(h, p.take(s as int), ms).len(),
        forall|k: int|
            0 <= k < m.pending.len() ==> placed(
                flatten(pl_blocks(h, p, ms)),
                m.durable.len() as int,
                #[trigger] m.pending[k],
            ),
        crash_file(FileId::Log(h), m, c),
    ensures
        pl_crash_ok(h, p, ms, s, disk_blocks(c)),
{
    let f = FileId::Log(h);
    let ps = pl_blocks(h, p.take(s as int), ms);
    let pf = pl_blocks(h, p, ms);
    let full = flatten(pf);
    let d = m.durable;
    let sb = ps.len();
    let disk = disk_blocks(c);
    lemma_pl_prefix(h, p, ms, s as int);
    lemma_pl_blocks(h, p.take(s as int), ms);
    lemma_pl_blocks(h, p, ms);
    assert(grown(d, full, d)) by {
        assert(sb * BLOCK_SIZE <= pf.len() * BLOCK_SIZE) by (nonlinear_arith)
            requires
                sb <= pf.len(),
        ;
    }
    assert forall|i: int| 0 <= i < sb implies #[trigger] disk[i] == pf[i] by {
        let page = c.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE);
        assert(disk[i] == page);
        assert(crash_page(f, m, i, page));
        assert(pf[i] == ps[i]) by {
            assert(pf == ps + pf.skip(sb as int));
        }
        lemma_flatten_page(ps, i);
        if exists|keep: Set<int>|
            #![trigger applied(m.durable, m.pending, keep)]
            key(f, page) == key(f, pg(applied(m.durable, m.pending, keep), i)) {
            let keep = choose|keep: Set<int>|
                #![trigger applied(m.durable, m.pending, keep)]
                key(f, page) == key(f, pg(applied(m.durable, m.pending, keep), i));
            let v = applied(d, m.pending, keep);
            lemma_applied(d, full, m.pending, keep);
            assert(pg(v, i) =~= pg(d, i));
        } else {
            let k = choose|k: int| 0 <= k < m.pending.len() && #[trigger] touches(m.pending[k], i);
            assert(placed(full, d.len() as int, m.pending[k]));
        }
    }
    assert forall|i: int| sb <= i < disk.len() implies (i < pf.len() && #[trigger] disk[i] == pf[i])
        || !block_valid(h, i as u64, disk[i]) by {
        let page = c.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE);
        assert(disk[i] == page);
        assert(crash_page(f, m, i, page));
        lemma_zero_invalid(h, i as u64);
        if exists|keep: Set<int>|
            #![trigger applied(m.durable, m.pending, keep)]
            key(f, page) == key(f, pg(applied(m.durable, m.pending, keep), i)) {
            let keep = choose|keep: Set<int>|
                #![trigger applied(m.durable, m.pending, keep)]
                key(f, page) == key(f, pg(applied(m.durable, m.pending, keep), i));
            let v = applied(d, m.pending, keep);
            lemma_applied(d, full, m.pending, keep);
            if (i + 1) * BLOCK_SIZE <= v.len() {
                assert(pg(v, i) == pg(full, i) || pg(v, i) == zeros(BLOCK_SIZE as nat));
                if pg(v, i) == pg(full, i) {
                    lemma_flatten_page(pf, i);
                }
            } else {
                assert(pg(v, i) =~= zeros(BLOCK_SIZE as nat));
            }
        }
    }
}

} // verus!
