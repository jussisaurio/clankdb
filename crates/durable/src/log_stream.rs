//! Incremental WAL recovery. Every extension of the input must agree on
//! the completed records. After a gap, keep checking sync marks to EOF.
use crate::recovery::*;
use clank_wal::codec::cursor::RecordBuffer;
use clank_wal::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

/// Only Commit seals a record. Stop and EOF discard everything staged
/// since the last Commit, including any errors applying those operations.
pub enum LogEvent {
    Stage(Vec<LogOp>),
    Commit(u64, Vec<LogOp>),
    Stop,
}

pub struct LogStream {
    gen: u64,
    start: u64,
    last: u64,
    gap: Option<(u64, u64)>,
    no: u64,
    first: u64,
    rejected: Option<(u64, Vec<u8>)>,
    witness: Option<(u64, u64)>,
    payload: RecordBuffer,
    scratch: Vec<u8>,
    blocks: Ghost<Seq<Seq<u8>>>,
    recs: Ghost<Seq<RecordV>>,
}

// A partial group is not known to be a torn tail until EOF. Quantify
// over every continuation so that each completed group can be forgotten.
spec fn progress(g: u64, d: Seq<Seq<u8>>, j: int, i: int, rs: Seq<RecordV>,
    p: Seq<u8>, stopped: bool) -> bool {
    if stopped {
        scan(g, d, 0, Seq::empty()) == (rs, i)
    } else {
        &&& scan(g, d, 0, Seq::empty()) == scan(g, d, i, rs)
        &&& run_ok(g, d, i, j)
        &&& p == group_payload(d, i, (j - i) as nat)
    }
}

proof fn step(g: u64, d: Seq<Seq<u8>>, j: int, i: int, rs: Seq<RecordV>, p: Seq<u8>)
    requires
        0 <= i <= j < d.len(),
        progress(g, d, j, i, rs, p, false),
    ensures
        ({
            let b = d[j];
            let q = p + blk_chunk(b);
            if !blk_ok_at(g, d, i, j) {
                progress(g, d, j + 1, i, rs, p, true)
            } else if !has_last(blk_flags(b)) {
                progress(g, d, j + 1, i, rs, q, false)
            } else {
                match dec(q) {
                    None => progress(g, d, j + 1, i, rs, q, true),
                    Some(r) => progress(g, d, j + 1, j + 1, rs.push(r), Seq::empty(), false),
                }
            }
        }),
{
    if !blk_ok_at(g, d, i, j) {
        assert forall|k: int| !grp(g, d, i, k) by {
            if grp(g, d, i, k) {
                if k - 1 < j {
                    assert(blk_ok_at(g, d, i, k - 1));
                } else if j < k - 1 {
                    assert(blk_ok_at(g, d, i, j));
                }
            }
        }
    } else {
        assert(group_payload(d, i, (j + 1 - i) as nat) == p + blk_chunk(d[j]));
        if has_last(blk_flags(d[j])) {
            assert(grp(g, d, i, j + 1));
            let k = choose|k: int| grp(g, d, i, k);
            if k - 1 < j { assert(blk_ok_at(g, d, i, k - 1)); }
            if k - 1 > j { assert(blk_ok_at(g, d, i, j)); }
            assert(k == j + 1);
        } else {
            assert forall|t: int| i <= t < j + 1 implies #[trigger] blk_ok_at(g, d, i, t)
                && !has_last(blk_flags(d[t])) by {
                if t < j { assert(blk_ok_at(g, d, i, t)); }
            }
        }
    }
}

spec fn frontier(gen: u64, d: Seq<Seq<u8>>, no: u64, first: u64, rs: Seq<RecordV>, payload: Seq<u8>, stopped: bool) -> bool {
    forall|a: Seq<Seq<u8>>| #[trigger] d.is_prefix_of(a) ==>
        progress(gen, a, no as int, first as int, rs, payload, stopped)
}

spec fn marks(gen: u64, d: Seq<Seq<u8>>, first: u64, witness: Option<(u64, u64)>) -> bool {
    match witness {
        None => tail_ok(gen, d, first as int),
        Some((j, m)) => first <= j < d.len() && block_valid(gen, j, d[j as int])
            && m == blk_mark(d[j as int]) && m > first,
    }
}

spec fn epochs(start: u64, last: u64, rs: Seq<RecordV>, gap: Option<(u64, u64)>) -> bool {
    match gap {
        None => last == start + rs.len() && (forall|j: int|
            0 <= j < rs.len() ==> (#[trigger] rs[j]).0 == start + 1 + j),
        Some(_) => exists|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]).0 != start + 1 + j,
    }
}

impl LogStream {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        let d = self.blocks@;
        let rs = self.recs@;
        &&& crate::model::all_blocks(d)
        &&& self.first <= self.no == d.len()
        &&& frontier(self.gen, d, self.no, self.first, rs, self.payload.bytes(), self.rejected is Some)
        &&& self.rejected matches Some((j, b)) ==> j < d.len() && b@ == d[j as int]
        &&& marks(self.gen, d, self.first, self.witness)
        &&& epochs(self.start, self.last, rs, self.gap)
    }

    pub closed spec fn target(&self) -> (u64, u64) { (self.gen, self.start) }
    pub closed spec fn position(&self) -> u64 { self.no }
    pub closed spec fn bytes(&self) -> Seq<u8> { flatten(self.blocks@) }
    pub closed spec fn records(&self) -> Seq<RecordV> { self.recs@ }

    pub closed spec fn pending(&self) -> Seq<LogOpV> { self.payload.ops() }

    pub closed spec fn cut(&self) -> Option<(u64, Seq<u8>)> {
        match self.rejected { None => None, Some((j, bytes)) => Some((j, bytes@)) }
    }

    /// The first rejected block, with its byte offset in the scanned file.
    pub fn confirmation(&self) -> (r: Result<Option<(u64, &[u8])>, RFail>)
        ensures
            match r {
                Ok(None) => self.cut() is None,
                Ok(Some((at, b))) => exists|i: u64| self.cut() == Some((i, b@))
                    && at == i * BLOCK_SIZE && b@ == #[trigger] crate::model::pg(self.bytes(), i as int),
                Err(e) => e == RFail::Overflow && self.bytes().len() > u64::MAX,
            },
    {
        proof { use_type_invariant(self); }
        match &self.rejected {
            None => Ok(None),
            Some((i, b)) => {
                proof {
                    crate::model::lemma_flatten_page(self.blocks@, *i as int);
                    crate::model::lemma_flatten_len(self.blocks@);
                }
                match i.checked_mul(BLOCK_SIZE as u64) {
                    None => Err(RFail::Overflow),
                    Some(at) => {
                        let bytes = b.as_slice();
                        assert(self.cut() == Some((*i, bytes@)));
                        Ok(Some((at, bytes)))
                    },
                }
            },
        }
    }

    pub fn matches(&self, gen: u64, start: u64) -> (ok: bool)
        ensures ok == (self.target() == (gen, start)),
    {
        self.gen == gen && self.start == start
    }

    pub fn new(gen: u64, start: u64) -> (s: Self)
        ensures s.target() == (gen, start), s.position() == 0, s.cut() is None,
            s.bytes().len() == 0, s.records().len() == 0, s.pending().len() == 0,
    {
        let payload = RecordBuffer::new();
        assert(payload.bytes() =~= Seq::<u8>::empty());
        Self { gen, start, last: start, gap: None, no: 0, first: 0, rejected: None, witness: None,
            payload, scratch: Vec::new(), blocks: Ghost(Seq::empty()), recs: Ghost(Seq::empty()) }
    }

    pub fn feed(self, b: &[u8]) -> (r: Option<(Self, LogEvent)>)
        ensures
            r is Some <==> b.len() == BLOCK_SIZE && self.position() < u64::MAX,
            r matches Some((s, rec)) ==> {
                &&& s.target() == self.target()
                &&& s.cut() == (if self.cut() is None && rec is Stop {
                    Some((self.position(), b@))
                } else { self.cut() })
                &&& s.position() == self.position() + 1
                &&& !block_valid(self.target().0, self.position(), b@) ==> rec is Stop
                &&& s.bytes() == self.bytes() + b@
                &&& match rec {
                    LogEvent::Stage(ops) => {
                        &&& s.records() == self.records()
                        &&& s.pending() == self.pending() + ops.deep_view()
                        &&& forall|db: Option<DbV>| #[trigger] apply_log(db, s.pending())
                            == apply_log(apply_log(db, self.pending()), ops.deep_view())
                    },
                    LogEvent::Commit(e, ops) => {
                        &&& s.records() == self.records().push((e, self.pending() + ops.deep_view()))
                        &&& s.pending().len() == 0
                        &&& forall|db: Option<DbV>| #[trigger] replay(db, s.records())
                            == apply_log(apply_log(replay(db, self.records()), self.pending()), ops.deep_view())
                    },
                    LogEvent::Stop => s.records() == self.records() && s.pending().len() == 0,
                }
            },
    {
        proof { use_type_invariant(&self); }
        let ghost d = self.blocks@;
        let ghost ds = d.push(b@);
        let ghost rs = self.recs@;
        let ghost p = self.payload.bytes();
        let gen = self.gen;
        let start = self.start;
        let mut last = self.last;
        let mut gap = self.gap;
        let mut witness = self.witness;
        let mut stopped = self.rejected.is_some();
        let no = self.no;
        let mut first = self.first;
        let mut payload = self.payload;
        let mut scratch = self.scratch;
        let _d = self.blocks;
        let _r = self.recs;
        if b.len() != BLOCK_SIZE || no == u64::MAX { return None; }
        let next = no + 1;
        let checked = check_block(gen, no, b, &mut scratch);
        proof {
            assert(ds.drop_last() =~= d);
            assert(ds.last() == b@);
            assert(ds[no as int] == b@);
            assert(flatten(ds) == flatten(d) + b@);
            assert(crate::model::all_blocks(ds));
        }
        if let Some((_, _, m)) = checked {
            if m > first && witness.is_none() { witness = Some((no, m)); }
        }
        proof {
            if witness is None {
                assert forall|k: int| first <= k < ds.len() && block_valid(gen, k as u64,
                    #[trigger] ds[k]) implies blk_mark(ds[k]) <= first by {
                    if k < no { assert(ds[k] == d[k]); }
                }
            }
        }
        let mut event = LogEvent::Stop;
        let ghost mut more = rs;
        if !stopped {
            match checked {
                Some((f, n, _)) if (f == 1 || f == 3) == (no == first) => {
                    let chunk = slice_subrange(b, HEADER_SIZE, HEADER_SIZE + n);
                    assert(chunk@ == blk_chunk(b@));
                    let (buf, ops, commit) = payload.push(chunk, f >= 2);
                    payload = buf;
                    if f >= 2 { assert(payload.bytes() =~= Seq::<u8>::empty()); }
                    if let Some(epoch) = commit {
                        proof {
                            let v = (epoch, self.pending() + ops.deep_view());
                            more = rs.push(v);
                            assert(dec(p + chunk@) == Some(v));
                            assert(more.drop_last() =~= rs);
                            assert forall|db: Option<DbV>| #[trigger] replay(db, more)
                                == apply_log(apply_log(replay(db, rs), self.pending()), ops.deep_view()) by {
                                lemma_apply_log_cat(replay(db, rs), self.pending(), ops.deep_view());
                            }
                        }
                        if gap.is_none() {
                            if last == u64::MAX {
                                gap = Some((epoch, 0));
                            } else if epoch != last + 1 {
                                gap = Some((epoch, last + 1));
                            } else {
                                last += 1;
                            }
                        }
                        first = next;
                        witness = None;
                        event = LogEvent::Commit(epoch, ops);
                    } else if f >= 2 {
                        stopped = true;
                    } else {
                        proof {
                            assert forall|db: Option<DbV>| #[trigger] apply_log(db, payload.ops())
                                == apply_log(apply_log(db, self.pending()), ops.deep_view()) by {
                                lemma_apply_log_cat(db, self.pending(), ops.deep_view());
                            }
                        }
                        event = LogEvent::Stage(ops);
                    }
                },
                _ => { stopped = true; },
            }
        }
        if stopped { payload = RecordBuffer::new(); }
        proof {
            if more.len() > rs.len() {
                assert(more[rs.len() as int] == more.last());
                if gap is None {
                    assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]).0 == start + 1 + j by {
                        if j < rs.len() { assert(more[j] == rs[j]); }
                    }
                } else if self.gap is Some {
                    let k = choose|k: int| 0 <= k < rs.len() && (#[trigger] rs[k]).0 != start + 1 + k;
                    assert(more[k] == rs[k]);
                }
            }
            if let Some((j, m)) = witness {
                if j < no { assert(ds[j as int] == d[j as int]); }
                assert(first <= j < ds.len() && block_valid(gen, j, ds[j as int])
                    && m == blk_mark(ds[j as int]) && m > first);
            } else {
                assert(tail_ok(gen, ds, first as int));
            }
            if gap is None {
                assert(last == start + more.len());
                assert(forall|j: int| 0 <= j < more.len() ==> (#[trigger] more[j]).0 == start + 1 + j);
            } else {
                assert(exists|j: int| 0 <= j < more.len() && (#[trigger] more[j]).0 != start + 1 + j);
            }
            assert forall|a: Seq<Seq<u8>>| #[trigger] ds.is_prefix_of(a) implies
                progress(gen, a, next as int, first as int, more, payload.bytes(), stopped) by {
                assert(d.is_prefix_of(a));
                assert(a[no as int] == b@);
                if self.rejected is None { step(gen, a, no as int, self.first as int, rs, p); }
            }
        }
        assert(first <= next == ds.len());
        assert(frontier(gen, ds, next, first, more, payload.bytes(), stopped));
        assert(marks(gen, ds, first, witness));
        assert(epochs(start, last, more, gap));
        let rejected = if stopped && self.rejected.is_none() {
            Some((no, slice_to_vec(b)))
        } else {
            proof {
                if let Some((j, _)) = self.rejected {
                    assert(ds[j as int] == d[j as int]);
                }
            }
            self.rejected
        };
        Some((Self { gen, start, last, gap, no: next, first, rejected, witness, payload, scratch,
            blocks: Ghost(ds), recs: Ghost(more) }, event))
    }

    /// EOF ignores a partial physical block. A complete block in an
    /// unfinished group still counts as a possible witness of data loss.
    pub fn finish(&self, tail: &[u8]) -> (r: Result<(u64, u64), RFail>)
        ensures
            tail.len() < BLOCK_SIZE ==> {
                let g = self.target().0;
                let start = self.target().1;
                let bytes = self.bytes() + tail@;
                let d = disk_blocks(bytes);
                let rs = self.records();
                &&& rs == scan(g, d, 0, Seq::empty()).0
                &&& match r {
                    Ok((n, e)) => {
                        &&& recovered_from(g, bytes, rs, n)
                        &&& tail_ok(g, d, n as int)
                        &&& e == start + rs.len()
                        &&& forall|j: int| 0 <= j < rs.len() ==> (#[trigger] rs[j]).0 == start + 1 + j
                    },
                    Err(RFail::LogCut(_, _, _, _)) => !tail_ok(g, d, scan(g, d, 0, Seq::empty()).1),
                    Err(RFail::EpochGap(_, _)) | Err(RFail::Overflow) => {
                        &&& tail_ok(g, d, scan(g, d, 0, Seq::empty()).1)
                        &&& exists|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]).0 != start + 1 + j
                    },
                    _ => false,
                }
            },
    {
        if tail.len() >= BLOCK_SIZE { return Err(RFail::Protocol); }
        proof {
            use_type_invariant(self);
            let d = self.blocks@;
            let g = self.gen;
            let rs = self.recs@;
            let i = self.first as int;
            let b = flatten(d) + tail@;
            crate::model::lemma_flatten_len(d);
            assert(b.len() / 4096 == d.len()) by {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                    b.len() as int, 4096, d.len() as int, tail.len() as int);
            }
            assert forall|k: int| 0 <= k < d.len() implies #[trigger] disk_blocks(b)[k] == d[k] by {
                crate::model::lemma_flatten_page(d, k);
                assert(crate::model::pg(flatten(d), k) =~= b.subrange(k * 4096, (k + 1) * 4096));
            }
            assert(disk_blocks(b) =~= d);
            assert(d.is_prefix_of(d));
            if self.rejected is None {
                assert forall|k: int| !grp(g, d, i, k) by {
                    if grp(g, d, i, k) { assert(blk_ok_at(g, d, i, k - 1)); }
                }
            }
            assert(scan(g, d, 0, Seq::empty()) == (rs, i));
            assert forall|w: Seq<RecordV>, ms: Seq<u64>, k: nat| #[trigger]
                crash_ok(g, w, ms, k, d) implies exists|m: nat| #![trigger w.take(m as int)]
                    k <= m <= w.len() && rs == w.take(m as int)
                    && i == log_blocks(g, w.take(m as int), ms).len() by {
                lemma_scan_crash(g, w, ms, k, d);
                let j = choose|j: int| #![trigger w.take(j)] k <= j <= w.len()
                    && rs == w.take(j) && i == log_blocks(g, w.take(j), ms).len();
                assert(w.take((j as nat) as int) == rs);
            }
        }
        if let Some((j, m)) = self.witness {
            assert(block_valid(self.gen, j, self.blocks@[j as int]));
            return Err(RFail::LogCut(self.gen, self.first, j, m));
        }
        if let Some((got, want)) = self.gap {
            if want == 0 { return Err(RFail::Overflow); }
            return Err(RFail::EpochGap(got, want));
        }
        Ok((self.first, self.last))
    }
}

}
