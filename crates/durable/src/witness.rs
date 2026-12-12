//! The hypotheses of Theorem 1 (`rebuild::theorem_durable_tables`) can
//! all hold at once: `witness_durable` runs recovery on an empty
//! directory, commits one epoch through the engine until it is
//! acknowledged, takes a crash image, recovers from it, and applies the
//! theorem to that run. The machines are sans-I/O, so the run drives them
//! against `MemDisk`, an in-memory disk whose every completion is the
//! model's (`io_effect`) and truthful.
use crate::engine::*;
use crate::model::*;
use crate::recovery::*;
use clank_wal::*;
// Used only by proofs, which rustc builds erase: import them only when
// Verus keeps the ghost code.
#[cfg(verus_keep_ghost)]
use crate::{compose::*, pager::*, rebuild::*, restart::*, writer::*};
use vstd::prelude::*;

verus! {

/// One file: its id, what reads return, and what survives a crash.
struct Ent {
    id: FileId,
    data: Vec<u8>,
    durable: Vec<u8>,
}

/// A directory in memory: its files, its durable names, and the model disk
/// they stand for.
struct MemDisk {
    ents: Vec<Ent>,
    names: Vec<FileId>,
    d: Ghost<DiskM>,
}

spec fn listed(es: Seq<Ent>, f: FileId) -> bool {
    exists|j: int| 0 <= j < es.len() && #[trigger] es[j].id == f
}

spec fn ent_ok(d: DiskM, e: Ent) -> bool {
    &&& d.files.contains_key(e.id)
    &&& e.data@ == d.files[e.id].data
    &&& e.durable@ == d.files[e.id].durable
}

/// The entries are the files of `d`, once each, and the names its durable
/// names.
spec fn ok(es: Seq<Ent>, ns: Seq<FileId>, d: DiskM) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < es.len() && 0 <= j < es.len() && i != j ==> #[trigger] es[i].id != #[trigger] es[j].id
    &&& forall|i: int| 0 <= i < es.len() ==> ent_ok(d, #[trigger] es[i])
    &&& forall|f: FileId| #[trigger] d.files.contains_key(f) ==> listed(es, f)
    &&& forall|f: FileId|
        #![trigger ns.contains(f)]
        #![trigger d.dnames.contains(f)]
        ns.contains(f) <==> d.dnames.contains(f)
}

proof fn lemma_upd(es: Seq<Ent>, ns: Seq<FileId>, d: DiskM, i: int, e: Ent, m: FileM)
    requires
        ok(es, ns, d),
        0 <= i < es.len(),
        e.id == es[i].id,
        e.data@ == m.data,
        e.durable@ == m.durable,
    ensures
        ok(es.update(i, e), ns, DiskM { files: d.files.insert(e.id, m), ..d }),
{
    let es2 = es.update(i, e);
    let d2 = DiskM { files: d.files.insert(e.id, m), ..d };
    assert forall|a: int, b: int|
        0 <= a < es2.len() && 0 <= b < es2.len() && a != b implies #[trigger] es2[a].id != #[trigger] es2[b].id by {
        assert(es2[a].id == es[a].id);
        assert(es2[b].id == es[b].id);
    }
    assert forall|k: int| 0 <= k < es2.len() implies ent_ok(d2, #[trigger] es2[k]) by {
        if k != i {
            assert(es2[k] == es[k]);
            assert(ent_ok(d, es[k]));
            assert(es[k].id != es[i].id);
        }
    }
    assert forall|f: FileId| #[trigger] d2.files.contains_key(f) implies listed(es2, f) by {
        if f == e.id {
            assert(es2[i].id == f);
        } else {
            assert(d.files.contains_key(f));
            let j = choose|j: int| 0 <= j < es.len() && #[trigger] es[j].id == f;
            assert(es2[j].id == f);
        }
    }
}

proof fn lemma_push(es: Seq<Ent>, ns: Seq<FileId>, d: DiskM, e: Ent, m: FileM)
    requires
        ok(es, ns, d),
        !d.files.contains_key(e.id),
        e.data@ == m.data,
        e.durable@ == m.durable,
    ensures
        ok(es.push(e), ns, DiskM { files: d.files.insert(e.id, m), ..d }),
{
    let es2 = es.push(e);
    let d2 = DiskM { files: d.files.insert(e.id, m), ..d };
    let n = es.len() as int;
    assert forall|a: int, b: int|
        0 <= a < es2.len() && 0 <= b < es2.len() && a != b implies #[trigger] es2[a].id != #[trigger] es2[b].id by {
        if a < n {
            assert(ent_ok(d, es[a]));
        }
        if b < n {
            assert(ent_ok(d, es[b]));
        }
    }
    assert forall|k: int| 0 <= k < es2.len() implies ent_ok(d2, #[trigger] es2[k]) by {
        if k < n {
            assert(es2[k] == es[k]);
            assert(ent_ok(d, es[k]));
        }
    }
    assert forall|f: FileId| #[trigger] d2.files.contains_key(f) implies listed(es2, f) by {
        if f == e.id {
            assert(es2[n].id == f);
        } else {
            assert(d.files.contains_key(f));
            let j = choose|j: int| 0 <= j < es.len() && #[trigger] es[j].id == f;
            assert(es2[j].id == f);
        }
    }
}

proof fn lemma_remove(es: Seq<Ent>, ns: Seq<FileId>, d: DiskM, i: int, d2: DiskM)
    requires
        ok(es, ns, d),
        0 <= i < es.len(),
        d2.files == d.files.remove(es[i].id),
        d2.dnames == d.dnames,
    ensures
        ok(es.remove(i), ns, d2),
{
    let es2 = es.remove(i);
    assert forall|k: int| 0 <= k < es2.len() implies #[trigger] es2[k] == if k < i {
        es[k]
    } else {
        es[k + 1]
    } by {}
    assert forall|a: int, b: int|
        0 <= a < es2.len() && 0 <= b < es2.len() && a != b implies #[trigger] es2[a].id != #[trigger] es2[b].id by {
        let a1 = if a < i {
            a
        } else {
            a + 1
        };
        let b1 = if b < i {
            b
        } else {
            b + 1
        };
        assert(es2[a] == es[a1]);
        assert(es2[b] == es[b1]);
        assert(es[a1].id != es[b1].id);
    }
    assert forall|k: int| 0 <= k < es2.len() implies ent_ok(d2, #[trigger] es2[k]) by {
        let k1 = if k < i {
            k
        } else {
            k + 1
        };
        assert(es2[k] == es[k1]);
        assert(ent_ok(d, es[k1]));
        assert(es[k1].id != es[i].id);
    }
    assert forall|f: FileId| #[trigger] d2.files.contains_key(f) implies listed(es2, f) by {
        assert(d.files.contains_key(f));
        let j = choose|j: int| 0 <= j < es.len() && #[trigger] es[j].id == f;
        assert(j != i);
        if j < i {
            assert(es2[j].id == f);
        } else {
            assert(es2[j - 1].id == f);
        }
    }
}

/// Exec equality of file ids.
fn same(a: FileId, b: FileId) -> (r: bool)
    ensures
        r == (a == b),
{
    match a {
        FileId::Manifest => matches!(b, FileId::Manifest),
        FileId::Log(x) => match b {
            FileId::Log(y) => x == y,
            _ => false,
        },
        FileId::Ckpt(x) => match b {
            FileId::Ckpt(y) => x == y,
            _ => false,
        },
        FileId::Pages => matches!(b, FileId::Pages),
    }
}

fn copy(v: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == v@,
{
    let mut r = Vec::new();
    r.extend_from_slice(v);
    assert(r@ =~= v@);
    r
}

/// `data` with `b` written at `off`, unless the end is past `usize`.
fn write_at(data: &[u8], off: u64, b: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(v) ==> v@ == write_into(data@, off as int, b@),
{
    if off > usize::MAX as u64 {
        return None;
    }
    let o = off as usize;
    if b.len() > usize::MAX - o {
        return None;
    }
    let end = o + b.len();
    let mut v = copy(data);
    if v.len() < end {
        v.resize(end, 0u8);
    }
    let ghost n = v@.len();
    assert forall|k: int| 0 <= k < n implies #[trigger] v@[k] == if k < data@.len() {
        data@[k]
    } else {
        0u8
    } by {
        if k < data@.len() && n > data@.len() {
            assert(v@.subrange(0, data@.len() as int)[k] == v@[k]);
        }
    }
    let mut j: usize = 0;
    while j < b.len()
        invariant
            0 <= j <= b@.len(),
            o as int == off as int,
            end == o + b@.len(),
            v@.len() == n,
            n == if end > data@.len() {
                end as int
            } else {
                data@.len() as int
            },
            forall|k: int|
                0 <= k < n ==> #[trigger] v@[k] == if o <= k < o + j {
                    b@[k - o]
                } else if k < data@.len() {
                    data@[k]
                } else {
                    0u8
                },
        decreases b@.len() - j,
    {
        v.set(o + j, b[j]);
        j += 1;
    }
    assert(v@ =~= write_into(data@, off as int, b@));
    Some(v)
}

/// The files a crash keeps: those whose name is durable.
spec fn kept(d: DiskM) -> Set<FileId> {
    d.files.dom().filter(|f: FileId| d.dnames.contains(f))
}

/// The crash image that keeps each file with a durable name, with its
/// durable contents.
spec fn crash_of(d: DiskM) -> DiskM {
    DiskM {
        files: Map::new(
            kept(d),
            |f: FileId| FileM { data: d.files[f].durable, durable: d.files[f].durable, pending: Seq::empty() },
        ),
        dnames: kept(d),
        grave: Map::empty(),
    }
}

proof fn lemma_applied_none(d: Seq<u8>, ws: Seq<(int, Seq<u8>)>)
    ensures
        applied(d, ws, Set::<int>::empty()) == d,
    decreases ws.len(),
{
    if ws.len() > 0 {
        lemma_applied_none(d, ws.drop_last());
    }
}

/// The durable contents are a crash image of a file.
proof fn lemma_crash_self(f: FileId, m: FileM)
    ensures
        crash_file(f, m, m.durable),
{
    let keep = Set::<int>::empty();
    lemma_applied_none(m.durable, m.pending);
    assert forall|i: int| 0 <= i && (i + 1) * BLOCK_SIZE <= m.durable.len() implies #[trigger] crash_page(
        f,
        m,
        i,
        m.durable.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE),
    ) by {
        assert(m.durable.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE) =~= pg(applied(m.durable, m.pending, keep), i));
    }
}

proof fn lemma_crash_of(d: DiskM)
    ensures
        crash_disk(d, crash_of(d)),
{
    let c = crash_of(d);
    assert(c.dnames =~= c.files.dom());
    assert forall|f: FileId| #[trigger] c.files.contains_key(f) implies (d.files.contains_key(f) && crash_file(
        f,
        d.files[f],
        c.files[f].data,
    )) || (d.grave.contains_key(f) && !(d.files.contains_key(f) && d.dnames.contains(f)) && c.files[f].data
        == d.grave[f]) by {
        lemma_crash_self(f, d.files[f]);
    }
}

/// The hypotheses of `pager::lemma_pages_survive` hold together: a start
/// disk whose manifest names superblock 1 over superblock 0, with an empty
/// page file and page image, and its crash image.
proof fn witness_pages() {
    let s0 = Superblock { seq: 0, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 0 };
    let s1 = Superblock { seq: 1, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 0 };
    let m = slot_bytes(s0) + slot_bytes(s1);
    let fm = FileM { data: m, durable: m, pending: Seq::empty() };
    let d = DiskM {
        files: Map::empty().insert(FileId::Manifest, fm).insert(FileId::Pages, empty_file()),
        dnames: Set::empty().insert(FileId::Manifest).insert(FileId::Pages),
        grave: Map::empty(),
    };
    let img = IMap::<int, Seq<u8>>::empty();
    lemma_sb_layout(s0);
    lemma_sb_layout(s1);
    assert(m.subrange(0, SB_SIZE as int) =~= enc_superblock(s0));
    assert(m.subrange(SB_SLOT as int, SB_SLOT + SB_SIZE) =~= enc_superblock(s1));
    assert forall|o: Superblock| #[trigger] slot_sb(m, 0, o) implies o.seq < s1.seq by {
        lemma_sb_inj(o, s0);
    }
    assert(names_sb(m, s1));
    assert(d.files[FileId::Manifest] == fm);
    assert(pages_clean(d, img));
    assert(pg_start(d, s1, img));
    lemma_crash_of(d);
    lemma_pages_survive(s1, d, 0, img, Seq::empty(), crash_of(d));
}

impl MemDisk {
    spec fn inv(&self) -> bool {
        ok(self.ents@, self.names@, self.d@)
    }

    fn new() -> (r: Self)
        ensures
            r.inv(),
    {
        let r = MemDisk {
            ents: Vec::new(),
            names: Vec::new(),
            d: Ghost(DiskM { files: Map::empty(), dnames: Set::empty(), grave: Map::empty() }),
        };
        assert(r.inv());
        r
    }

    fn find(&self, f: FileId) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.ents@.len() && self.ents@[i as int].id == f,
            r is None ==> !listed(self.ents@, f),
    {
        let mut k: usize = 0;
        while k < self.ents.len()
            invariant
                0 <= k <= self.ents@.len(),
                forall|j: int| 0 <= j < k ==> #[trigger] self.ents@[j].id != f,
            decreases self.ents@.len() - k,
        {
            if same(self.ents[k].id, f) {
                return Some(k);
            }
            k += 1;
        }
        None
    }

    fn in_names(&self, f: FileId) -> (r: bool)
        requires
            self.inv(),
        ensures
            r == self.d@.dnames.contains(f),
    {
        let mut k: usize = 0;
        while k < self.names.len()
            invariant
                self.inv(),
                0 <= k <= self.names@.len(),
                forall|j: int| 0 <= j < k ==> #[trigger] self.names@[j] != f,
            decreases self.names@.len() - k,
        {
            if same(self.names[k], f) {
                assert(self.names@[k as int] == f);
                return true;
            }
            k += 1;
        }
        assert(!self.names@.contains(f));
        false
    }

    /// The files present.
    fn ids(&self) -> (r: Vec<FileId>)
        requires
            self.inv(),
        ensures
            forall|f: FileId|
                #![trigger r@.contains(f)]
                #![trigger self.d@.files.contains_key(f)]
                r@.contains(f) <==> self.d@.files.contains_key(f),
    {
        let mut n: Vec<FileId> = Vec::new();
        let mut k: usize = 0;
        while k < self.ents.len()
            invariant
                self.inv(),
                0 <= k <= self.ents@.len(),
                n@.len() == k,
                forall|j: int| 0 <= j < k ==> #[trigger] n@[j] == self.ents@[j].id,
            decreases self.ents@.len() - k,
        {
            n.push(self.ents[k].id);
            k += 1;
        }
        assert forall|f: FileId|
            #![trigger n@.contains(f)]
            #![trigger self.d@.files.contains_key(f)]
            n@.contains(f) <==> self.d@.files.contains_key(f) by {
            if n@.contains(f) {
                let j = choose|j: int| 0 <= j < n@.len() && n@[j] == f;
                assert(n@[j] == self.ents@[j].id);
                assert(ent_ok(self.d@, self.ents@[j]));
            }
            if self.d@.files.contains_key(f) {
                assert(listed(self.ents@, f));
                let j = choose|j: int| 0 <= j < self.ents@.len() && #[trigger] self.ents@[j].id == f;
                assert(n@[j] == f);
            }
        }
        n
    }

    /// Run `io`: the model's effect, with a truthful result.
    fn apply(&mut self, io: &Io) -> (r: Res)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).d@ == io_effect(old(self).d@, io@, r@),
            truthful(old(self).d@, Fact::Done(io@, r@)),
            !(io@ is List || io@ is Read) ==> r is Ok || r is Err,
    {
        let ghost d = self.d@;
        let ghost es = self.ents@;
        let ghost ns = self.names@;
        match io {
            Io::List => {
                let n = self.ids();
                Res::Names(n, false)
            },
            Io::Read(f) => match self.find(*f) {
                Some(i) => {
                    let b = copy(self.ents[i].data.as_slice());
                    proof {
                        let m = d.files[*f];
                        lemma_upd(es, ns, d, i as int, es[i as int], FileM { data: b@, ..m });
                        assert(es.update(i as int, es[i as int]) =~= es);
                    }
                    self.d = Ghost(io_effect(d, io@, ResV::Data(b@)));
                    Res::Data(b)
                },
                None => Res::Err,
            },
            Io::Open(f) => match self.find(*f) {
                Some(_) => Res::Ok,
                None => {
                    self.ents.push(Ent { id: *f, data: Vec::new(), durable: Vec::new() });
                    proof {
                        lemma_push(es, ns, d, self.ents@.last(), empty_file());
                        assert(self.ents@ == es.push(self.ents@.last()));
                    }
                    self.d = Ghost(io_effect(d, io@, ResV::Ok));
                    Res::Ok
                },
            },
            Io::CreateNew(f) | Io::Create(f) => {
                if matches!(io, Io::CreateNew(_)) && self.find(*f).is_some() {
                    return Res::Err;
                }
                let ghost m = FileM { data: Seq::empty(), durable: Seq::empty(), pending: Seq::empty() };
                match self.find(*f) {
                    Some(i) => {
                        let keep = self.in_names(*f);
                        let dur = if keep {
                            copy(self.ents[i].durable.as_slice())
                        } else {
                            Vec::new()
                        };
                        self.ents.set(i, Ent { id: *f, data: Vec::new(), durable: dur });
                        proof {
                            let m2 = FileM {
                                durable: if keep {
                                    d.files[*f].durable
                                } else {
                                    Seq::empty()
                                },
                                ..m
                            };
                            lemma_upd(es, ns, d, i as int, self.ents@[i as int], m2);
                        }
                    },
                    None => {
                        self.ents.push(Ent { id: *f, data: Vec::new(), durable: Vec::new() });
                        proof {
                            lemma_push(es, ns, d, self.ents@.last(), m);
                            assert(self.ents@ == es.push(self.ents@.last()));
                        }
                    },
                }
                self.d = Ghost(io_effect(d, io@, ResV::Ok));
                Res::Ok
            },
            Io::WriteAt(f, off, b) => match self.find(*f) {
                Some(i) => match write_at(self.ents[i].data.as_slice(), *off, b.as_slice()) {
                    Some(v) => {
                        let dur = copy(self.ents[i].durable.as_slice());
                        self.ents.set(i, Ent { id: *f, data: v, durable: dur });
                        proof {
                            let m = d.files[*f];
                            let m2 = FileM {
                                data: write_into(m.data, *off as int, b@),
                                pending: m.pending.push((*off as int, b@)),
                                ..m
                            };
                            lemma_upd(es, ns, d, i as int, self.ents@[i as int], m2);
                        }
                        self.d = Ghost(io_effect(d, io@, ResV::Ok));
                        Res::Ok
                    },
                    None => Res::Err,
                },
                None => Res::Err,
            },
            Io::Sync(f) => match self.find(*f) {
                Some(i) => {
                    let dat = copy(self.ents[i].data.as_slice());
                    let dur = copy(self.ents[i].data.as_slice());
                    self.ents.set(i, Ent { id: *f, data: dat, durable: dur });
                    proof {
                        let m = d.files[*f];
                        lemma_upd(es, ns, d, i as int, self.ents@[i as int], FileM { durable: m.data, pending: Seq::empty(), ..m });
                    }
                    self.d = Ghost(io_effect(d, io@, ResV::Ok));
                    Res::Ok
                },
                None => Res::Err,
            },
            Io::SyncDir => {
                let n = self.ids();
                self.names = n;
                self.d = Ghost(io_effect(d, io@, ResV::Ok));
                Res::Ok
            },
            Io::Remove(f) => match self.find(*f) {
                Some(i) => {
                    let _gone = self.ents.remove(i);
                    proof {
                        lemma_remove(es, ns, d, i as int, io_effect(d, io@, ResV::Ok));
                    }
                    self.d = Ghost(io_effect(d, io@, ResV::Ok));
                    Res::Ok
                },
                None => Res::Err,
            },
        }
    }

    /// The disk after a power loss that keeps each file with a durable name
    /// at its durable contents.
    fn crash(&self) -> (r: Self)
        requires
            self.inv(),
        ensures
            r.inv(),
            crash_disk(self.d@, r.d@),
    {
        let ghost d = self.d@;
        let ghost c = crash_of(d);
        let ghost es = self.ents@;
        let mut ents: Vec<Ent> = Vec::new();
        let mut names: Vec<FileId> = Vec::new();
        let ghost mut src: Seq<int> = Seq::empty();
        let mut i: usize = 0;
        while i < self.ents.len()
            invariant
                self.inv(),
                d == self.d@,
                es == self.ents@,
                c == crash_of(d),
                0 <= i <= es.len(),
                ents@.len() == src.len(),
                names@.len() == src.len(),
                forall|k: int| 0 <= k < src.len() ==> 0 <= #[trigger] src[k] < i,
                forall|a: int, b: int| 0 <= a < b < src.len() ==> #[trigger] src[a] < #[trigger] src[b],
                forall|k: int|
                    0 <= k < src.len() ==> {
                        &&& #[trigger] ents@[k].id == es[src[k]].id
                        &&& names@[k] == ents@[k].id
                        &&& ent_ok(c, ents@[k])
                    },
                forall|j: int|
                    0 <= j < i && d.dnames.contains(#[trigger] es[j].id) ==> exists|k: int|
                        0 <= k < src.len() && #[trigger] src[k] == j,
            decreases es.len() - i,
        {
            let ghost src0 = src;
            let id = self.ents[i].id;
            if self.in_names(id) {
                let dat = copy(self.ents[i].durable.as_slice());
                let dur = copy(self.ents[i].durable.as_slice());
                ents.push(Ent { id, data: dat, durable: dur });
                names.push(id);
                proof {
                    let k = src.len() as int;
                    src = src.push(i as int);
                    assert(ent_ok(d, es[i as int]));
                    assert(src[k] == i);
                    assert(ents@[k].id == es[src[k]].id);
                }
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 && d.dnames.contains(#[trigger] es[j].id) implies exists|k: int|
                    0 <= k < src.len() && #[trigger] src[k] == j by {
                    if j == i {
                        assert(src[src.len() - 1] == j);
                    } else {
                        let k = choose|k: int| 0 <= k < src0.len() && #[trigger] src0[k] == j;
                        assert(src[k] == src0[k]);
                    }
                }
            }
            i += 1;
        }
        let r = MemDisk { ents, names, d: Ghost(c) };
        proof {
            let es2 = r.ents@;
            let ns2 = r.names@;
            assert forall|a: int, b: int|
                0 <= a < es2.len() && 0 <= b < es2.len() && a != b implies #[trigger] es2[a].id
                != #[trigger] es2[b].id by {
                if a < b {
                    assert(src[a] < src[b]);
                } else {
                    assert(src[b] < src[a]);
                }
                assert(es2[a].id == es[src[a]].id);
                assert(es2[b].id == es[src[b]].id);
            }
            assert forall|k: int| 0 <= k < es2.len() implies ent_ok(c, #[trigger] es2[k]) by {
                assert(ent_ok(c, ents@[k]));
            }
            assert forall|f: FileId| #[trigger] c.files.contains_key(f) implies listed(es2, f) by {
                assert(d.files.contains_key(f));
                let j = choose|j: int| 0 <= j < es.len() && #[trigger] es[j].id == f;
                assert(d.dnames.contains(es[j].id));
                let k = choose|k: int| 0 <= k < src.len() && #[trigger] src[k] == j;
                assert(es2[k].id == f);
            }
            assert forall|f: FileId|
                #![trigger ns2.contains(f)]
                #![trigger c.dnames.contains(f)]
                ns2.contains(f) <==> c.dnames.contains(f) by {
                if ns2.contains(f) {
                    let k = choose|k: int| 0 <= k < ns2.len() && ns2[k] == f;
                    assert(ent_ok(c, ents@[k]));
                }
                if c.dnames.contains(f) {
                    assert(c.files.contains_key(f));
                    assert(listed(es2, f));
                    let k = choose|k: int| 0 <= k < es2.len() && #[trigger] es2[k].id == f;
                    assert(ns2[k] == f);
                }
            }
            lemma_crash_of(d);
        }
        r
    }
}

/// Recovery on `disk`, to its end.
fn recover(disk: &mut MemDisk) -> (r: Option<(Recovery, u64)>)
    requires
        old(disk).inv(),
    ensures
        final(disk).inv(),
        r matches Some(x) ==> {
            let rec = x.0;
            &&& rec.inv()
            &&& rec.d0() == old(disk).d@
            &&& final(disk).d@ == disk_of(rec.d0(), rec.trace())
            &&& every(rec.trace(), tq(rec.d0()))
            &&& rec.trace().len() > 0
            &&& rec.trace().last() is Recovered
            &&& rec.trace().last()->Recovered_2 == x.1
        },
{
    let ghost d0 = disk.d@;
    let mut rec = Recovery::start_from(Ghost(disk.d@));
    let mut c = rec.step();
    proof {
        let e = Seq::<Fact>::empty();
        assert(dones(e) + e =~= dones(e));
        lemma_dones_ext(d0, e, rec.trace(), e);
    }
    let mut fuel: u64 = 100_000;
    while fuel > 0
        invariant
            rec.inv(),
            rec.d0() == d0,
            d0 == old(disk).d@,
            disk.inv(),
            disk.d@ == disk_of(d0, rec.trace()),
            every(rec.trace(), tq(d0)),
            r_cmd_ok(d0, rec.trace(), c),
            c is Io ==> rec.owed() == Some(c->Io_0@),
        decreases fuel,
    {
        fuel -= 1;
        let ghost t = rec.trace();
        match c {
            RCmd::Io(io) => {
                let r = disk.apply(&io);
                let ghost x = Fact::Done(io@, r@);
                c = rec.io_done(r);
                proof {
                    lemma_dones_ext(d0, t, rec.trace(), seq![x]);
                }
            },
            RCmd::Replay(_, _) => {
                c = rec.step();
                proof {
                    let e = Seq::<Fact>::empty();
                    assert(dones(t) + e =~= dones(t));
                    lemma_dones_ext(d0, t, rec.trace(), e);
                }
            },
            RCmd::Done(_, _, e) => {
                return Some((rec, e));
            },
            RCmd::Fail(_) => {
                return None;
            },
        }
    }
    None
}

/// The log lane, from `en`'s submitted epochs, until an acknowledgement.
fn run_log(en: &mut Engine, disk: &mut MemDisk) -> (r: Option<u64>)
    requires
        old(en).inv(),
        old(disk).inv(),
        old(disk).d@ == old(en).wdisk(),
    ensures
        final(en).inv(),
        final(en).writer().d0() == old(en).writer().d0(),
        final(en).writer().g0() == old(en).writer().g0(),
        final(en).writer().e0() == old(en).writer().e0(),
        final(en).checkpointer().d0() == old(en).checkpointer().d0(),
        final(en).checkpointer().sb0() == old(en).checkpointer().sb0(),
        final(disk).inv(),
        final(disk).d@ == final(en).wdisk(),
        r matches Some(a) ==> final(en).writer().trace().len() > 0 && final(en).writer().trace().last()
            == Fact::Ack(a),
{
    let mut c = en.log_next();
    let mut fuel: u64 = 100_000;
    while fuel > 0
        invariant
            en.inv(),
            en.writer().d0() == old(en).writer().d0(),
            en.writer().g0() == old(en).writer().g0(),
            en.writer().e0() == old(en).writer().e0(),
            en.checkpointer().d0() == old(en).checkpointer().d0(),
            en.checkpointer().sb0() == old(en).checkpointer().sb0(),
            disk.inv(),
            disk.d@ == en.wdisk(),
            c is Io ==> en.log_owed() == Some(c->Io_0@),
            c matches LCmd::Ack(a) ==> en.writer().trace().len() > 0 && en.writer().trace().last() == Fact::Ack(
                a,
            ),
        decreases fuel,
    {
        fuel -= 1;
        match c {
            LCmd::Io(io) => {
                match io {
                    Io::List => return None,
                    Io::Read(_) => return None,
                    _ => {},
                }
                let r = disk.apply(&io);
                c = en.log_done(r);
            },
            LCmd::Ack(a) => {
                return Some(a);
            },
            LCmd::Fail(_) => {
                return None;
            },
            _ => {
                c = en.log_next();
            },
        }
    }
    None
}

/// Every fact of `t`, tagged as the log writer's.
spec fn tag(t: Seq<Fact>) -> Seq<(bool, Fact)>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        tag(t.drop_last()).push((true, t.last()))
    }
}

proof fn lemma_tag(t: Seq<Fact>)
    ensures
        side(tag(t), true) == t,
        side(tag(t), false) == Seq::<Fact>::empty(),
        crate::compose::real(tag(t)) == t,
    decreases t.len(),
{
    if t.len() > 0 {
        let s = t.drop_last();
        lemma_tag(s);
        assert(tag(t).drop_last() =~= tag(s));
        assert(s.push(t.last()) =~= t);
    } else {
        assert(t =~= Seq::<Fact>::empty());
    }
}

proof fn lemma_owed_pre(t: Seq<Fact>, o: Option<IoV>, r: ResV)
    ensures
        t.is_prefix_of(with_owed(t, o, r)),
        Seq::<Fact>::empty().is_prefix_of(with_owed(t, o, r)),
{
    match o {
        Some(io) => lemma_pre_push(t, Fact::Done(io, r)),
        None => lemma_pre_refl(t),
    }
    assert(Seq::<Fact>::empty() =~= with_owed(t, o, r).subrange(0, 0));
}

/// A run that meets every hypothesis of Theorem 1: recovery on an empty
/// directory, one epoch committed and acknowledged, a crash, recovery
/// again. The theorem then says the second recovery reaches the
/// acknowledged epoch.
pub fn witness_durable() -> (r: Option<(u64, u64)>)
    ensures
        r matches Some((a, e)) ==> a <= e,
{
    let mut disk = MemDisk::new();
    let ghost a0 = disk.d@;
    let (rec, _) = recover(&mut disk)?;
    let ghost t1 = rec.trace();
    proof {
        rec.lemma_safe();
    }
    let (w, ck) = rec.finish()?;
    let mut en = Engine::new(w, ck, u64::MAX);
    let last = en.submitted();
    if last == u64::MAX {
        return None;
    }
    let parts: Vec<RecordPart> = Vec::new();
    if !en.submit(Payload::encode(last + 1, parts.as_slice(), 0)) {
        return None;
    }
    let a = run_log(&mut en, &mut disk)?;
    let mut img = disk.crash();
    let ghost c = img.d@;
    // Only the proof reads the second recovery: rustc sees no use.
    let (_rec2, e) = recover(&mut img)?;
    proof {
        let wt = en.writer().trace();
        let it = tag(wt);
        lemma_tag(wt);
        lemma_owed_pre(wt, en.writer().owed(), ResV::Ok);
        lemma_owed_pre(en.checkpointer().trace(), en.checkpointer().owed(), ResV::Ok);
        _rec2.lemma_safe();
        theorem_durable_tables(a0, t1, en, it, ResV::Ok, ResV::Ok, c, _rec2.trace());
        assert(ack_le(side(it, true)[wt.len() - 1], e as int));
    }
    Some((a, e))
}

} // verus!
