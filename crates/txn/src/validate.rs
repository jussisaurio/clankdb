use clank_spec::*;
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

/// Join overlapping or adjacent ranges without allocating. The caller
/// discards `next` only on success. Its upper bound may have moved into
/// `prev`. On failure both ranges are unchanged, even out of order.
#[inline]
pub fn try_extend_range(prev: &mut KeyRange, next: &mut KeyRange) -> (merged: bool)
    ensures
        merged == (old(prev)@.table == old(next)@.table
            && !bytes_lt(old(next)@.lo, old(prev)@.lo)
            && match old(prev)@.hi { Some(h) => !bytes_lt(h, old(next)@.lo), None => true }),
        !merged ==> *final(prev) == *old(prev) && *final(next) == *old(next),
        merged ==> final(prev)@.lo == old(prev)@.lo && final(prev)@.table == old(prev)@.table,
        merged ==> forall|k: GKeyV| #[trigger] range_contains(final(prev)@, k)
            == (range_contains(old(prev)@, k) || range_contains(old(next)@, k)),
{
    if prev.table != next.table || key_less(&next.lo, &prev.lo) {
        return false;
    }
    if let Some(hi) = &prev.hi {
        if key_less(hi, &next.lo) {
            return false;
        }
        let extend = match &next.hi {
            Some(end) => key_less(hi, end),
            None => true,
        };
        if extend {
            core::mem::swap(&mut prev.hi, &mut next.hi);
        }
    }
    true
}

/// What a transaction submits for commit: the epoch its snapshot reflects,
/// the key ranges it read, and the keys it writes (strictly sorted).
pub struct CommitRequest {
    pub snapshot: u64,
    pub reads: Vec<KeyRange>,
    pub writes: Vec<GKey>,
}

pub type ReqV = (u64, Seq<KeyRangeV>, Seq<GKeyV>);

impl View for CommitRequest {
    type V = ReqV;

    open spec fn view(&self) -> ReqV {
        (self.snapshot, ranges_view(self.reads@), gkeys_view(self.writes@))
    }
}

pub open spec fn reqs_view(s: Seq<CommitRequest>) -> Seq<ReqV> {
    s.map_values(|r: CommitRequest| r@)
}

/// Ghost view of the commit history: the write sets of epochs
/// `base+1 ..= base+sets.len()`.
pub ghost struct HistV {
    pub base: u64,
    pub sets: Seq<Seq<GKeyV>>,
}

impl HistV {
    pub open spec fn latest(self) -> int {
        self.base + self.sets.len()
    }

    /// Write set of epoch `e` (requires `base < e <= latest`).
    pub open spec fn writes_of(self, e: int) -> Seq<GKeyV> {
        self.sets[e - self.base - 1]
    }
}

/// Recent commit history (write sets per epoch). A ring buffer, so pruning
/// old epochs costs O(#pruned) and pushing a new epoch is amortised O(1).
pub struct History {
    base: u64,
    sets: VecDeque<Vec<GKey>>,
}

impl View for History {
    type V = HistV;

    closed spec fn view(&self) -> HistV {
        HistV { base: self.base, sets: self.sets@.map_values(|s: Vec<GKey>| gkeys_view(s@)) }
    }
}

/// A strictly sorted set of written keys: the union of a batch's committed
/// write sets, as `validate_batch` returns it and `History::push` takes it.
/// Only this module builds one, and its type invariant carries the order,
/// so `push` has no precondition on it.
pub struct WriteSet {
    keys: Vec<GKey>,
}

impl View for WriteSet {
    type V = Seq<GKeyV>;

    closed spec fn view(&self) -> Seq<GKeyV> {
        gkeys_view(self.keys@)
    }
}

impl WriteSet {
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        gkeys_sorted(gkeys_view(self.keys@))
    }

    /// The number of keys.
    pub fn len(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        self.keys.len()
    }

    /// No keys.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self@.len() == 0),
    {
        self.keys.len() == 0
    }
}

/// `r` may commit with respect to history `h`: its write set is well formed,
/// its snapshot is covered by the retained history, and nothing committed
/// after its snapshot wrote into any range it read.
pub open spec fn req_ok(h: HistV, r: ReqV) -> bool {
    &&& gkeys_sorted(r.2)
    &&& h.base <= r.0 <= h.latest()
    &&& !(exists|e: int| r.0 < e <= h.latest() && #[trigger] ranges_hit(r.1, h.writes_of(e)))
}

/// THE commit decision procedure, in serial (batch) order: a request
/// commits iff it is valid against history and no earlier *committed*
/// request of the same batch wrote into a range it read.
pub open spec fn decisions(h: HistV, reqs: Seq<ReqV>) -> Seq<bool>
    decreases reqs.len(),
{
    if reqs.len() == 0 {
        Seq::empty()
    } else {
        let prev = decisions(h, reqs.drop_last());
        let r = reqs.last();
        prev.push(
            req_ok(h, r) && !(exists|j: int|
                0 <= j < prev.len() && #[trigger] prev[j] && ranges_hit(r.1, reqs[j].2)),
        )
    }
}

/// `k` is written by some committed request.
pub open spec fn committed_write(reqs: Seq<ReqV>, dec: Seq<bool>, k: GKeyV) -> bool {
    exists|j: int| 0 <= j < reqs.len() && dec[j] && (#[trigger] reqs[j].2).contains(k)
}

// ---------------------------------------------------------------------------
// Lemmas about `decisions` (also used by the serializability theorem).
// ---------------------------------------------------------------------------

/// Request `i` conflicts with an earlier request committed according to `dec`.
pub open spec fn batch_conflict(reqs: Seq<ReqV>, dec: Seq<bool>, i: int) -> bool {
    exists|j: int| 0 <= j < i && #[trigger] dec[j] && ranges_hit(reqs[i].1, reqs[j].2)
}

pub proof fn lemma_decisions_len(h: HistV, reqs: Seq<ReqV>)
    ensures
        decisions(h, reqs).len() == reqs.len(),
    decreases reqs.len(),
{
    if reqs.len() > 0 {
        lemma_decisions_len(h, reqs.drop_last());
    }
}

/// One step of `decisions` along a prefix.
pub proof fn lemma_decisions_step(h: HistV, reqs: Seq<ReqV>, i: int)
    requires
        0 <= i < reqs.len(),
    ensures
        decisions(h, reqs.take(i + 1)) == decisions(h, reqs.take(i)).push(
            req_ok(h, reqs[i]) && !batch_conflict(reqs, decisions(h, reqs.take(i)), i),
        ),
{
    let s = reqs.take(i + 1);
    assert(s.drop_last() =~= reqs.take(i));
    let prev = decisions(h, reqs.take(i));
    lemma_decisions_len(h, reqs.take(i));
    assert(s.last() == reqs[i]);
    let e1 = exists|j: int| 0 <= j < prev.len() && #[trigger] prev[j] && ranges_hit(s.last().1, s[j].2);
    assert(e1 == batch_conflict(reqs, prev, i)) by {
        if e1 {
            let j = choose|j: int| 0 <= j < prev.len() && #[trigger] prev[j] && ranges_hit(s.last().1, s[j].2);
            assert(s[j] == reqs[j]);
        }
        if batch_conflict(reqs, prev, i) {
            let j = choose|j: int| 0 <= j < i && #[trigger] prev[j] && ranges_hit(reqs[i].1, reqs[j].2);
            assert(s[j] == reqs[j]);
        }
    }
}

/// `decisions` of a prefix is the prefix of `decisions`.
pub proof fn lemma_decisions_prefix(h: HistV, reqs: Seq<ReqV>, n: int)
    requires
        0 <= n <= reqs.len(),
    ensures
        decisions(h, reqs.take(n)) == decisions(h, reqs).take(n),
    decreases reqs.len(),
{
    lemma_decisions_len(h, reqs);
    if n == reqs.len() {
        assert(reqs.take(n) =~= reqs);
        assert(decisions(h, reqs).take(n) =~= decisions(h, reqs));
    } else {
        let d = reqs.drop_last();
        lemma_decisions_prefix(h, d, n);
        assert(d.take(n) =~= reqs.take(n));
        lemma_decisions_len(h, d);
        assert(decisions(h, reqs).take(n) =~= decisions(h, d).take(n));
    }
}

/// The decision of request `i`, stated on the full decision sequence.
pub proof fn lemma_decisions_index(h: HistV, reqs: Seq<ReqV>, i: int)
    requires
        0 <= i < reqs.len(),
    ensures
        decisions(h, reqs).len() == reqs.len(),
        decisions(h, reqs)[i] == (req_ok(h, reqs[i]) && !batch_conflict(
            reqs,
            decisions(h, reqs),
            i,
        )),
{
    let full = decisions(h, reqs);
    lemma_decisions_len(h, reqs);
    lemma_decisions_prefix(h, reqs, i + 1);
    lemma_decisions_prefix(h, reqs, i);
    lemma_decisions_step(h, reqs, i);
    let pre = full.take(i);
    assert(full[i] == full.take(i + 1)[i]);
    assert(batch_conflict(reqs, pre, i) == batch_conflict(reqs, full, i)) by {
        if batch_conflict(reqs, pre, i) {
            let j = choose|j: int| 0 <= j < i && #[trigger] pre[j] && ranges_hit(reqs[i].1, reqs[j].2);
            assert(pre[j] == full[j]);
        }
        if batch_conflict(reqs, full, i) {
            let j = choose|j: int| 0 <= j < i && #[trigger] full[j] && ranges_hit(reqs[i].1, reqs[j].2);
            assert(pre[j] == full[j]);
        }
    }
}

/// `committed_write` along a prefix.
proof fn lemma_committed_step(reqs: Seq<ReqV>, dec: Seq<bool>, i: int, ok: bool, k: GKeyV)
    requires
        0 <= i < reqs.len(),
        dec.len() == i,
    ensures
        committed_write(reqs.take(i + 1), dec.push(ok), k) <==> (committed_write(
            reqs.take(i),
            dec,
            k,
        ) || (ok && reqs[i].2.contains(k))),
{
    let s1 = reqs.take(i + 1);
    let s0 = reqs.take(i);
    let d1 = dec.push(ok);
    if committed_write(s1, d1, k) {
        let j = choose|j: int| 0 <= j < s1.len() && d1[j] && (#[trigger] s1[j].2).contains(k);
        if j < i {
            assert(s0[j] == s1[j]);
            assert(d1[j] == dec[j]);
            assert(committed_write(s0, dec, k));
        }
    }
    if committed_write(s0, dec, k) {
        let j = choose|j: int| 0 <= j < s0.len() && dec[j] && (#[trigger] s0[j].2).contains(k);
        assert(s0[j] == s1[j]);
        assert(d1[j] == dec[j]);
        assert(committed_write(s1, d1, k));
    }
    if ok && reqs[i].2.contains(k) {
        assert(s1[i] == reqs[i]);
        assert(committed_write(s1, d1, k));
    }
}

// ---------------------------------------------------------------------------
// Sorted key sets and binary search.
// ---------------------------------------------------------------------------

/// Index of the first key of the sorted `ws` that is not below the key
/// `key` of tree `table`.
fn lower_bound(ws: &[GKey], table: u32, key: &Key) -> (idx: usize)
    requires
        gkeys_sorted(gkeys_view(ws@)),
    ensures
        idx <= ws@.len(),
        forall|j: int|
            0 <= j < idx ==> gkey_lt(#[trigger] gkeys_view(ws@)[j], GKeyV { table, key: key@ }),
        forall|j: int|
            idx <= j < ws@.len() ==> !gkey_lt(
                #[trigger] gkeys_view(ws@)[j],
                GKeyV { table, key: key@ },
            ),
{
    let ghost wv = gkeys_view(ws@);
    let ghost t = GKeyV { table, key: key@ };
    let mut lo: usize = 0;
    let mut hi: usize = ws.len();
    while lo < hi
        invariant
            0 <= lo <= hi <= ws@.len(),
            wv == gkeys_view(ws@),
            t == (GKeyV { table, key: key@ }),
            gkeys_sorted(wv),
            forall|j: int| 0 <= j < lo ==> gkey_lt(#[trigger] wv[j], t),
            forall|j: int| hi <= j < ws@.len() ==> !gkey_lt(#[trigger] wv[j], t),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let g = &ws[mid];
        proof {
            assert(wv[mid as int] == g@);
        }
        if g.table < table || (g.table == table && key_less(&g.key, key)) {
            proof {
                assert forall|j: int| 0 <= j <= mid implies gkey_lt(#[trigger] wv[j], t) by {
                    if j < mid {
                        assert(gkey_lt(wv[j], wv[mid as int]));
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|j: int| mid <= j < ws@.len() implies !gkey_lt(#[trigger] wv[j], t) by {
                    if j > mid {
                        assert(gkey_lt(wv[mid as int], wv[j]));
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// Range `r` contains some key of the sorted `ws`: one binary search.
fn range_hits(ws: &[GKey], r: &KeyRange) -> (b: bool)
    requires
        gkeys_sorted(gkeys_view(ws@)),
    ensures
        b == (exists|j: int|
            0 <= j < ws@.len() && range_contains(r@, #[trigger] gkeys_view(ws@)[j])),
{
    let ghost wv = gkeys_view(ws@);
    let ghost t = GKeyV { table: r.table, key: r.lo@ };
    let idx = lower_bound(ws, r.table, &r.lo);
    let b = idx < ws.len() && ws[idx].table == r.table && key_below(
        &ws[idx].key,
        match &r.hi {
            Some(h) => Some(h),
            None => None,
        },
    );
    proof {
        if idx < ws.len() {
            assert(wv[idx as int] == ws@[idx as int]@);
        }
        if b {
            assert(!gkey_lt(wv[idx as int], t));
            assert(range_contains(r@, wv[idx as int]));
        } else {
            assert forall|j: int| 0 <= j < ws@.len() implies !range_contains(r@, #[trigger] wv[j]) by {
                if range_contains(r@, wv[j]) {
                    assert(!gkey_lt(wv[j], t));
                    assert(j >= idx);
                    assert(!gkey_lt(wv[idx as int], t));
                    if j > idx {
                        assert(gkey_lt(wv[idx as int], wv[j]));
                    }
                }
            }
        }
    }
    b
}

/// Some range of `reads` contains some key of the sorted `ws`.
/// Cost O(|reads| * log |ws|).
pub fn reads_hit(reads: &[KeyRange], ws: &[GKey]) -> (b: bool)
    requires
        gkeys_sorted(gkeys_view(ws@)),
    ensures
        b == ranges_hit(ranges_view(reads@), gkeys_view(ws@)),
{
    let ghost rv = ranges_view(reads@);
    let ghost wv = gkeys_view(ws@);
    let mut i: usize = 0;
    while i < reads.len()
        invariant
            0 <= i <= reads@.len(),
            rv == ranges_view(reads@),
            wv == gkeys_view(ws@),
            gkeys_sorted(wv),
            forall|a: int, j: int|
                0 <= a < i && 0 <= j < ws@.len() ==> !range_contains(
                    #[trigger] rv[a],
                    #[trigger] wv[j],
                ),
        decreases reads.len() - i,
    {
        proof {
            assert(rv[i as int] == reads@[i as int]@);
        }
        if range_hits(ws, &reads[i]) {
            proof {
                let j = choose|j: int|
                    0 <= j < ws@.len() && range_contains(reads@[i as int]@, #[trigger] wv[j]);
                assert(range_contains(rv[i as int], wv[j]));
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Sorted, duplicate-free union of two sorted key sequences (linear merge).
pub fn merge_union(a: Vec<GKey>, b: Vec<GKey>) -> (m: Vec<GKey>)
    requires
        gkeys_sorted(gkeys_view(a@)),
        gkeys_sorted(gkeys_view(b@)),
    ensures
        gkeys_sorted(gkeys_view(m@)),
        forall|k: GKeyV| #[trigger]
            gkeys_view(m@).contains(k) <==> gkeys_view(a@).contains(k) || gkeys_view(
                b@,
            ).contains(k),
{
    let ghost av = gkeys_view(a@);
    let ghost bv = gkeys_view(b@);
    if a.len() == 0 {
        return b;
    }
    if b.len() == 0 {
        return a;
    }
    let mut a = a;
    let mut b = b;
    let cap = if a.len() <= usize::MAX - b.len() {
        a.len() + b.len()
    } else {
        0
    };
    let mut out: Vec<GKey> = Vec::with_capacity(cap);
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() || j < b.len()
        invariant
            av.len() == a@.len(),
            bv.len() == b@.len(),
            forall|t: int| i <= t < a@.len() ==> av[t] == #[trigger] a@[t]@,
            forall|t: int| j <= t < b@.len() ==> bv[t] == #[trigger] b@[t]@,
            0 <= i <= a@.len(),
            0 <= j <= b@.len(),
            gkeys_sorted(av),
            gkeys_sorted(bv),
            gkeys_sorted(gkeys_view(out@)),
            forall|k: GKeyV|
                #[trigger] gkeys_view(out@).contains(k) <==> av.take(i as int).contains(k)
                    || bv.take(j as int).contains(k),
            i < a@.len() ==> forall|t: int|
                0 <= t < out@.len() ==> gkey_lt(#[trigger] gkeys_view(out@)[t], av[i as int]),
            j < b@.len() ==> forall|t: int|
                0 <= t < out@.len() ==> gkey_lt(#[trigger] gkeys_view(out@)[t], bv[j as int]),
        decreases a.len() + b.len() - i - j,
    {
        let ghost o0 = gkeys_view(out@);
        let ghost i0 = i as int;
        let ghost j0 = j as int;
        proof {
            if i < a.len() {
                assert(av[i as int] == a@[i as int]@);
            }
            if j < b.len() {
                assert(bv[j as int] == b@[j as int]@);
            }
        }
        // Only the unread suffix is live. Swap the chosen key out without allocating.
        let mut x = GKey { table: 0, key: Key::W(0) };
        if j == b.len() || (i < a.len() && gkey_lt_exec(&a[i], &b[j])) {
            a.set_and_swap(i, &mut x);
            i += 1;
        } else if i == a.len() || gkey_lt_exec(&b[j], &a[i]) {
            b.set_and_swap(j, &mut x);
            j += 1;
        } else {
            proof {
                assert(av[i as int] == bv[j as int]);
            }
            a.set_and_swap(i, &mut x);
            i += 1;
            j += 1;
        }
        let ghost xv = x@;
        proof {
            if i > i0 {
                assert(xv == av[i0]);
            } else {
                assert(xv == bv[j0]);
            }
            if i > i0 && j > j0 {
                assert(xv == bv[j0]);
            }
        }
        out.push(x);
        proof {
            let ov = gkeys_view(out@);
            assert(ov =~= o0.push(xv));
            assert forall|k: GKeyV| #[trigger] ov.contains(k) <==> av.take(i as int).contains(k)
                || bv.take(j as int).contains(k) by {
                if ov.contains(k) {
                    let t = choose|t: int| 0 <= t < ov.len() && ov[t] == k;
                    if t < o0.len() {
                        assert(o0[t] == k);
                        assert(o0.contains(k));
                        if av.take(i0).contains(k) {
                            let u = choose|u: int| 0 <= u < i0 && av.take(i0)[u] == k;
                            assert(av.take(i as int)[u] == k);
                        } else {
                            assert(bv.take(j0).contains(k));
                            let u = choose|u: int| 0 <= u < j0 && bv.take(j0)[u] == k;
                            assert(bv.take(j as int)[u] == k);
                        }
                    } else {
                        if i > i0 {
                            assert(av.take(i as int)[i0] == k);
                        } else {
                            assert(bv.take(j as int)[j0] == k);
                        }
                    }
                }
                if av.take(i as int).contains(k) {
                    let u = choose|u: int| 0 <= u < i && av.take(i as int)[u] == k;
                    if u < i0 {
                        assert(av.take(i0)[u] == k);
                        assert(o0.contains(k));
                        let t = choose|t: int| 0 <= t < o0.len() && o0[t] == k;
                        assert(ov[t] == k);
                    } else {
                        assert(ov[o0.len() as int] == k);
                    }
                }
                if bv.take(j as int).contains(k) {
                    let u = choose|u: int| 0 <= u < j && bv.take(j as int)[u] == k;
                    if u < j0 {
                        assert(bv.take(j0)[u] == k);
                        assert(o0.contains(k));
                        let t = choose|t: int| 0 <= t < o0.len() && o0[t] == k;
                        assert(ov[t] == k);
                    } else {
                        assert(ov[o0.len() as int] == k);
                    }
                }
            }
            assert forall|s: int, t: int| 0 <= s < t < ov.len() implies gkey_lt(
                #[trigger] ov[s],
                #[trigger] ov[t],
            ) by {
                if t < o0.len() {
                    assert(ov[s] == o0[s] && ov[t] == o0[t]);
                } else {
                    assert(ov[s] == o0[s]);
                }
            }
            if i < a@.len() {
                assert(gkey_lt(xv, av[i as int])) by {
                    if i > i0 {
                        assert(gkey_lt(av[i0], av[i as int]));
                    }
                }
                assert forall|t: int| 0 <= t < out@.len() implies gkey_lt(
                    #[trigger] ov[t],
                    av[i as int],
                ) by {
                    if t < o0.len() {
                        assert(ov[t] == o0[t]);
                        if i > i0 {
                            assert(gkey_lt(av[i0], av[i as int]));
                        }
                    }
                }
            }
            if j < b@.len() {
                assert(gkey_lt(xv, bv[j as int])) by {
                    if j > j0 {
                        assert(gkey_lt(bv[j0], bv[j as int]));
                    }
                }
                assert forall|t: int| 0 <= t < out@.len() implies gkey_lt(
                    #[trigger] ov[t],
                    bv[j as int],
                ) by {
                    if t < o0.len() {
                        assert(ov[t] == o0[t]);
                        if j > j0 {
                            assert(gkey_lt(bv[j0], bv[j as int]));
                        }
                    }
                }
            }
        }
    }
    proof {
        assert(av.take(av.len() as int) =~= av);
        assert(bv.take(bv.len() as int) =~= bv);
    }
    out
}

// ---------------------------------------------------------------------------
// Runs: the committed write sets of the current batch, kept as a short stack
// of sorted runs with geometrically decreasing lengths (a logarithmic-method
// "LSM"), so that in-batch conflict checks are O(|reads| log^2 W) and
// maintaining the union costs O(W log W) for W committed keys.
// ---------------------------------------------------------------------------

spec fn runs_sorted(runs: Seq<Vec<GKey>>) -> bool {
    forall|r: int| 0 <= r < runs.len() ==> gkeys_sorted(gkeys_view((#[trigger] runs[r])@))
}

spec fn runs_contain(runs: Seq<Vec<GKey>>, k: GKeyV) -> bool {
    exists|r: int| 0 <= r < runs.len() && gkeys_view((#[trigger] runs[r])@).contains(k)
}

spec fn runs_hit_spec(runs: Seq<Vec<GKey>>, reads: Seq<KeyRangeV>) -> bool {
    exists|r: int| 0 <= r < runs.len() && ranges_hit(reads, gkeys_view((#[trigger] runs[r])@))
}

proof fn lemma_runs_push(runs: Seq<Vec<GKey>>, v: Vec<GKey>, k: GKeyV)
    ensures
        runs_contain(runs.push(v), k) <==> runs_contain(runs, k) || gkeys_view(v@).contains(k),
{
    let rs = runs.push(v);
    if runs_contain(rs, k) {
        let r = choose|r: int| 0 <= r < rs.len() && gkeys_view((#[trigger] rs[r])@).contains(k);
        if r < runs.len() {
            assert(rs[r] == runs[r]);
        }
    }
    if runs_contain(runs, k) {
        let r = choose|r: int| 0 <= r < runs.len() && gkeys_view((#[trigger] runs[r])@).contains(k);
        assert(rs[r] == runs[r]);
    }
    if gkeys_view(v@).contains(k) {
        assert(rs[runs.len() as int] == v);
    }
}

proof fn lemma_runs_pop(runs: Seq<Vec<GKey>>, k: GKeyV)
    requires
        runs.len() > 0,
    ensures
        runs_contain(runs, k) <==> runs_contain(runs.drop_last(), k) || gkeys_view(
            runs.last()@,
        ).contains(k),
{
    assert(runs.drop_last().push(runs.last()) =~= runs);
    lemma_runs_push(runs.drop_last(), runs.last(), k);
}

/// A read set hits some run iff it hits the write set of some committed
/// request, provided the runs hold exactly the committed keys.
proof fn lemma_runs_hit_committed(
    runs: Seq<Vec<GKey>>,
    reqs: Seq<ReqV>,
    dec: Seq<bool>,
    reads: Seq<KeyRangeV>,
)
    requires
        dec.len() == reqs.len(),
        forall|k: GKeyV| runs_contain(runs, k) <==> committed_write(reqs, dec, k),
    ensures
        runs_hit_spec(runs, reads) <==> batch_conflict(reqs.push((0, reads, Seq::empty())), dec, reqs.len() as int),
{
    let ext = reqs.push((0, reads, Seq::empty()));
    let n = reqs.len() as int;
    assert(ext[n].1 == reads);
    if runs_hit_spec(runs, reads) {
        let r = choose|r: int|
            0 <= r < runs.len() && ranges_hit(reads, gkeys_view((#[trigger] runs[r])@));
        let w = gkeys_view(runs[r]@);
        let (a, b) = choose|a: int, b: int|
            0 <= a < reads.len() && 0 <= b < w.len() && range_contains(
                #[trigger] reads[a],
                #[trigger] w[b],
            );
        let k = w[b];
        assert(w.contains(k));
        assert(runs_contain(runs, k));
        assert(committed_write(reqs, dec, k));
        let j = choose|j: int| 0 <= j < reqs.len() && dec[j] && (#[trigger] reqs[j].2).contains(k);
        let m = choose|m: int| 0 <= m < reqs[j].2.len() && reqs[j].2[m] == k;
        assert(ext[j] == reqs[j]);
        assert(range_contains(reads[a], reqs[j].2[m]));
        assert(ranges_hit(ext[n].1, ext[j].2));
        assert(batch_conflict(ext, dec, n));
    }
    if batch_conflict(ext, dec, n) {
        let j = choose|j: int| 0 <= j < n && #[trigger] dec[j] && ranges_hit(ext[n].1, ext[j].2);
        assert(ext[j] == reqs[j]);
        let w = reqs[j].2;
        let (a, b) = choose|a: int, b: int|
            0 <= a < reads.len() && 0 <= b < w.len() && range_contains(
                #[trigger] reads[a],
                #[trigger] w[b],
            );
        let k = w[b];
        assert(w.contains(k));
        assert(committed_write(reqs, dec, k));
        assert(runs_contain(runs, k));
        let r = choose|r: int| 0 <= r < runs.len() && gkeys_view((#[trigger] runs[r])@).contains(k);
        let rw = gkeys_view(runs[r]@);
        let m = choose|m: int| 0 <= m < rw.len() && rw[m] == k;
        assert(range_contains(reads[a], rw[m]));
        assert(ranges_hit(reads, rw));
        assert(runs_hit_spec(runs, reads));
    }
}

fn runs_hit(runs: &Vec<Vec<GKey>>, reads: &[KeyRange]) -> (b: bool)
    requires
        runs_sorted(runs@),
    ensures
        b == runs_hit_spec(runs@, ranges_view(reads@)),
{
    let mut r: usize = 0;
    while r < runs.len()
        invariant
            0 <= r <= runs@.len(),
            runs_sorted(runs@),
            forall|q: int|
                0 <= q < r ==> !ranges_hit(ranges_view(reads@), gkeys_view((#[trigger] runs@[q])@)),
        decreases runs.len() - r,
    {
        if reads_hit(reads, runs[r].as_slice()) {
            proof {
                assert(ranges_hit(ranges_view(reads@), gkeys_view(runs@[r as int]@)));
            }
            return true;
        }
        r += 1;
    }
    false
}

/// Push a non-empty sorted run and restore the geometric shape of the stack
/// by merging the top two runs while the lower one is not more than about
/// twice as long as the upper one.
fn runs_push(runs: &mut Vec<Vec<GKey>>, v: Vec<GKey>)
    requires
        runs_sorted(old(runs)@),
        gkeys_sorted(gkeys_view(v@)),
    ensures
        runs_sorted(final(runs)@),
        forall|k: GKeyV|
            runs_contain(final(runs)@, k) <==> runs_contain(old(runs)@, k) || gkeys_view(
                v@,
            ).contains(k),
{
    let ghost r0 = runs@;
    let ghost vv = gkeys_view(v@);
    runs.push(v);
    proof {
        assert forall|k: GKeyV| #[trigger] runs_contain(runs@, k) <==> runs_contain(r0, k) || vv.contains(k) by {
            lemma_runs_push(r0, v, k);
        }
        assert forall|r: int| 0 <= r < runs@.len() implies gkeys_sorted(
            gkeys_view((#[trigger] runs@[r])@),
        ) by {
            if r < r0.len() {
                assert(runs@[r] == r0[r]);
            }
        }
    }
    while runs.len() >= 2 && runs[runs.len() - 2].len() / 2 <= runs[runs.len() - 1].len()
        invariant
            runs_sorted(runs@),
            forall|k: GKeyV| #[trigger] runs_contain(runs@, k) <==> runs_contain(r0, k) || vv.contains(k),
        decreases runs@.len(),
    {
        let ghost s0 = runs@;
        let top = runs.pop();
        let below = runs.pop();
        match (below, top) {
            (Some(x), Some(y)) => {
                let ghost s1 = s0.drop_last();
                let ghost s2 = s1.drop_last();
                proof {
                    assert(s0[s0.len() - 1] == y);
                    assert(s1[s1.len() - 1] == x);
                    assert(runs@ == s2);
                    assert(gkeys_sorted(gkeys_view(x@)) && gkeys_sorted(gkeys_view(y@))) by {
                        assert(s0[s0.len() - 2] == x);
                    }
                }
                let m = merge_union(x, y);
                runs.push(m);
                proof {
                    assert forall|k: GKeyV| #[trigger] runs_contain(runs@, k) <==> runs_contain(r0, k) || vv.contains(k) by {
                        lemma_runs_pop(s0, k);
                        lemma_runs_pop(s1, k);
                        lemma_runs_push(s2, m, k);
                    }
                    assert forall|r: int| 0 <= r < runs@.len() implies gkeys_sorted(
                        gkeys_view((#[trigger] runs@[r])@),
                    ) by {
                        if r < s2.len() {
                            assert(runs@[r] == s2[r]);
                            assert(s2[r] == s0[r]);
                        }
                    }
                }
            },
            _ => {
                proof {
                    assert(false);
                }
            },
        }
    }
}

/// Merge all runs into one sorted, duplicate-free sequence (smallest first).
fn runs_union(runs: Vec<Vec<GKey>>) -> (u: Vec<GKey>)
    requires
        runs_sorted(runs@),
    ensures
        gkeys_sorted(gkeys_view(u@)),
        forall|k: GKeyV| #[trigger] gkeys_view(u@).contains(k) <==> runs_contain(runs@, k),
{
    let ghost r0 = runs@;
    let mut runs = runs;
    let mut acc: Vec<GKey> = Vec::new();
    proof {
        assert(gkeys_view(acc@) =~= Seq::<GKeyV>::empty());
    }
    while runs.len() > 0
        invariant
            runs_sorted(runs@),
            gkeys_sorted(gkeys_view(acc@)),
            forall|k: GKeyV|
                gkeys_view(acc@).contains(k) || runs_contain(runs@, k) <==> runs_contain(r0, k),
        decreases runs@.len(),
    {
        let ghost s0 = runs@;
        match runs.pop() {
            Some(x) => {
                proof {
                    assert(s0[s0.len() - 1] == x);
                    assert(runs@ == s0.drop_last());
                    assert forall|r: int| 0 <= r < runs@.len() implies gkeys_sorted(
                        gkeys_view((#[trigger] runs@[r])@),
                    ) by {
                        assert(runs@[r] == s0[r]);
                    }
                }
                if runs.len() == 0 && acc.len() == 0 {
                    // A lone run can still own the request's pre-deduplication
                    // allocation. Bound history storage by its live keys, as
                    // a two-way merge does. Only move the key headers.
                    let mut lone = x;
                    acc = Vec::with_capacity(lone.len());
                    acc.append(&mut lone);
                    proof {
                        assert(acc@ =~= x@);
                    }
                } else {
                    acc = merge_union(x, acc);
                }
                proof {
                    assert forall|k: GKeyV|
                        gkeys_view(acc@).contains(k) || runs_contain(runs@, k) <==> runs_contain(
                            r0,
                            k,
                        ) by {
                        lemma_runs_pop(s0, k);
                    }
                }
            },
            None => {
                proof {
                    assert(false);
                }
            },
        }
    }
    proof {
        assert forall|k: GKeyV| #[trigger] gkeys_view(acc@).contains(k) <==> runs_contain(r0, k) by {
            assert(!runs_contain(runs@, k));
        }
    }
    acc
}

// ---------------------------------------------------------------------------
// History
// ---------------------------------------------------------------------------

impl History {
    pub closed spec fn wf(&self) -> bool {
        &&& self.base + self.sets@.len() <= u64::MAX
        &&& forall|i: int| 0 <= i < self.sets@.len() ==> gkeys_sorted(gkeys_view(#[trigger] self.sets@[i]@))
    }

    pub fn new(epoch: u64) -> (h: History)
        ensures
            h.wf(),
            h@.base == epoch,
            h@.sets == Seq::<Seq<GKeyV>>::empty(),
    {
        let h = History { base: epoch, sets: VecDeque::new() };
        proof {
            assert(h@.sets =~= Seq::<Seq<GKeyV>>::empty());
        }
        h
    }

    pub fn base(&self) -> (b: u64)
        ensures
            b == self@.base,
    {
        self.base
    }

    pub fn latest(&self) -> (l: u64)
        requires
            self.wf(),
        ensures
            l == self@.latest(),
    {
        self.base + self.sets.len() as u64
    }

    /// Record the write set of epoch `latest + 1`. When the latest epoch is
    /// `u64::MAX` there is no next epoch: the set is refused and nothing
    /// changes.
    pub fn push(&mut self, writes: WriteSet) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok == (old(self)@.latest() < u64::MAX),
            final(self)@.base == old(self)@.base,
            ok ==> final(self)@.sets == old(self)@.sets.push(writes@),
            !ok ==> final(self)@ == old(self)@,
    {
        proof {
            use_type_invariant(&writes);
        }
        if self.base + self.sets.len() as u64 == u64::MAX {
            return false;
        }
        let ghost w = writes@;
        self.sets.push_back(writes.keys);
        proof {
            assert(self@.sets =~= old(self)@.sets.push(w));
            assert forall|i: int| 0 <= i < self.sets@.len() implies gkeys_sorted(gkeys_view(#[trigger] self.sets@[i]@)) by {
                if i < old(self).sets@.len() {
                    assert(self.sets@[i] == old(self).sets@[i]);
                }
            }
        }
        true
    }

    /// Forget epochs `<= upto` (requests with older snapshots will abort).
    pub fn prune(&mut self, upto: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            upto <= old(self)@.base ==> final(self)@ == old(self)@,
            old(self)@.base < upto <= old(self)@.latest() ==> final(self)@.base == upto && final(self)@.sets
                == old(self)@.sets.subrange(upto - old(self)@.base, old(self)@.sets.len() as int),
            upto > old(self)@.latest() ==> final(self)@.base == old(self)@.latest() && final(self)@.sets
                == Seq::<Seq<GKeyV>>::empty(),
    {
        if upto <= self.base {
            return;
        }
        let latest = self.base + self.sets.len() as u64;
        let nb = if upto < latest {
            upto
        } else {
            latest
        };
        let k: usize = (nb - self.base) as usize;
        let ghost s0 = self.sets@;
        let ghost b0 = self.base;
        let mut c: usize = 0;
        while c < k
            invariant
                0 <= c <= k,
                k <= s0.len(),
                self.sets@ == s0.subrange(c as int, s0.len() as int),
                self.base == b0,
            decreases k - c,
        {
            let _ = self.sets.pop_front();
            c += 1;
            proof {
                assert(self.sets@ =~= s0.subrange(c as int, s0.len() as int));
            }
        }
        self.base = nb;
        proof {
            let f = |s: Vec<GKey>| gkeys_view(s@);
            assert(self@.sets =~= s0.map_values(f).subrange(k as int, s0.len() as int));
            assert(old(self)@.sets == s0.map_values(f));
            if upto > old(self)@.latest() {
                assert(k == s0.len());
                assert(self@.sets =~= Seq::<Seq<GKeyV>>::empty());
            }
            assert forall|i: int| 0 <= i < self.sets@.len() implies gkeys_sorted(gkeys_view(#[trigger] self.sets@[i]@)) by {
                assert(self.sets@[i] == s0[i + k]);
            }
        }
    }
}

/// `req_ok` against the history: O(|writes|) for the sortedness check plus
/// O(|reads| log |W_e|) for each epoch `e` after the snapshot.
pub fn hist_ok(h: &History, r: &CommitRequest) -> (b: bool)
    requires
        h.wf(),
    ensures
        b == req_ok(h@, r@),
{
    if !gkeys_sorted_exec(r.writes.as_slice()) {
        return false;
    }
    let latest = h.base + h.sets.len() as u64;
    if r.snapshot < h.base || r.snapshot > latest {
        return false;
    }
    let start: usize = (r.snapshot - h.base) as usize;
    let mut idx: usize = start;
    while idx < h.sets.len()
        invariant
            start <= idx <= h.sets@.len(),
            start == r.snapshot - h.base,
            h.wf(),
            h.base <= r.snapshot <= h@.latest(),
            gkeys_sorted(gkeys_view(r.writes@)),
            forall|e: int|
                r.snapshot < e <= h.base + idx ==> !#[trigger] ranges_hit(ranges_view(r.reads@), h@.writes_of(e)),
        decreases h.sets@.len() - idx,
    {
        let ghost e = h.base + idx + 1;
        proof {
            assert(h@.writes_of(e) == gkeys_view(h.sets@[idx as int]@));
        }
        if reads_hit(r.reads.as_slice(), h.sets[idx].as_slice()) {
            proof {
                assert(r@.1 == ranges_view(r.reads@));
                assert(r@.0 < e <= h@.latest() && ranges_hit(r@.1, h@.writes_of(e)));
                assert(!req_ok(h@, r@));
            }
            return false;
        }
        idx += 1;
    }
    true
}

/// Decide a batch. Returns the decisions and the sorted, duplicate-free
/// union of the committed write sets (to be pushed into the history).
///
/// Cost: for each request, O(|writes|) to check sortedness, O(|reads| log W)
/// per history epoch after its snapshot, and O(|reads| log^2 W) against the
/// runs of earlier committed writes; maintaining the runs and the final union
/// costs O(W log W) for W committed keys.
pub fn validate_batch(h: &History, reqs: Vec<CommitRequest>) -> (r: (Vec<bool>, WriteSet))
    requires
        h.wf(),
    ensures
        r.0@ == decisions(h@, reqs_view(reqs@)),
        gkeys_sorted(r.1@),
        forall|k: GKeyV| #![trigger r.1@.contains(k)] #![trigger committed_write(reqs_view(reqs@), r.0@, k)] r.1@.contains(k) <==> committed_write(reqs_view(reqs@), r.0@, k),
{
    let ghost rv = reqs_view(reqs@);
    let mut dec: Vec<bool> = Vec::with_capacity(reqs.len());
    let mut runs: Vec<Vec<GKey>> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(rv.take(0) =~= Seq::<ReqV>::empty());
        assert(dec@ =~= decisions(h@, rv.take(0)));
    }
    let mut reqs = reqs;
    while i < reqs.len()
        invariant
            h.wf(),
            rv.len() == reqs@.len(),
            forall|t: int| i <= t < reqs@.len() ==> rv[t] == #[trigger] reqs@[t]@,
            0 <= i <= reqs@.len(),
            dec@ == decisions(h@, rv.take(i as int)),
            dec@.len() == i,
            runs_sorted(runs@),
            forall|k: GKeyV| runs_contain(runs@, k) <==> committed_write(rv.take(i as int), dec@, k),
        decreases reqs.len() - i,
    {
        let mut r = CommitRequest { snapshot: 0, reads: Vec::new(), writes: Vec::new() };
        reqs.set_and_swap(i, &mut r);
        proof {
            assert(rv[i as int] == r@);
            lemma_decisions_step(h@, rv, i as int);
            lemma_runs_hit_committed(runs@, rv.take(i as int), dec@, r@.1);
            let ext = rv.take(i as int).push((0u64, r@.1, Seq::<GKeyV>::empty()));
            assert(batch_conflict(ext, dec@, i as int) == batch_conflict(rv, dec@, i as int)) by {
                if batch_conflict(ext, dec@, i as int) {
                    let j = choose|j: int| 0 <= j < i && #[trigger] dec@[j] && ranges_hit(ext[i as int].1, ext[j].2);
                    assert(ext[j] == rv[j]);
                }
                if batch_conflict(rv, dec@, i as int) {
                    let j = choose|j: int| 0 <= j < i && #[trigger] dec@[j] && ranges_hit(rv[i as int].1, rv[j].2);
                    assert(ext[j] == rv[j]);
                }
            }
        }
        let ok = hist_ok(h, &r) && !runs_hit(&runs, r.reads.as_slice());
        let ghost runs0 = runs@;
        if ok && r.writes.len() > 0 {
            runs_push(&mut runs, r.writes);
        }
        proof {
            assert forall|k: GKeyV| runs_contain(runs@, k) <==> committed_write(rv.take(i + 1), dec@.push(ok), k) by {
                lemma_committed_step(rv, dec@, i as int, ok, k);
                if !(ok && r.writes.len() > 0) {
                    assert(runs@ == runs0);
                    if ok {
                        assert(!gkeys_view(r.writes@).contains(k));
                    }
                }
            }
        }
        dec.push(ok);
        i += 1;
    }
    let all = WriteSet { keys: runs_union(runs) };
    proof {
        assert(rv.take(reqs@.len() as int) =~= rv);
    }
    (dec, all)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn k(table: u32, key: i64) -> GKey {
        GKey { table, key: Key::int(key) }
    }

    /// The integer keys `lo..=hi` of tree `table`, as the half-open range
    /// from `lo` to the key after `hi`.
    fn rg(table: u32, lo: i64, hi: i64) -> KeyRange {
        KeyRange { table, lo: Key::int(lo), hi: Key::int(hi).point_hi() }
    }

    fn by_key(a: &GKey, b: &GKey) -> std::cmp::Ordering {
        (a.table, &a.key).cmp(&(b.table, &b.key))
    }

    fn req(snapshot: u64, reads: Vec<KeyRange>, writes: Vec<GKey>) -> CommitRequest {
        CommitRequest { snapshot, reads, writes }
    }

    fn ws(keys: Vec<GKey>) -> WriteSet {
        WriteSet { keys }
    }

    /// History at base 10 with epochs 11 (writes t1:5) and 12 (writes t2:7).
    fn hist() -> History {
        let mut h = History::new(10);
        assert!(h.push(ws(vec![k(1, 5)])));
        assert!(h.push(ws(vec![k(2, 7)])));
        h
    }

    #[test]
    fn history_basics() {
        let h = hist();
        assert_eq!(h.base(), 10);
        assert_eq!(h.latest(), 12);
    }

    #[test]
    fn prune_below_base_is_noop() {
        let mut h = hist();
        h.prune(3);
        assert_eq!((h.base(), h.latest()), (10, 12));
        h.prune(10);
        assert_eq!((h.base(), h.latest()), (10, 12));
    }

    #[test]
    fn prune_inside_history() {
        let mut h = hist();
        h.prune(11);
        assert_eq!((h.base(), h.latest()), (11, 12));
        assert_eq!(h.sets.len(), 1);
        assert_eq!(h.sets[0], vec![k(2, 7)]);
        h.prune(12);
        assert_eq!((h.base(), h.latest()), (12, 12));
        assert!(h.sets.is_empty());
    }

    #[test]
    fn prune_past_latest() {
        let mut h = hist();
        h.prune(100);
        assert_eq!((h.base(), h.latest()), (12, 12));
        assert!(h.sets.is_empty());
        assert!(h.push(ws(vec![k(3, 1)])));
        assert_eq!(h.latest(), 13);
    }

    #[test]
    fn history_conflicts() {
        let h = hist();
        let reqs = vec![
            // Snapshot 10 read t1:[0,9]; epoch 11 wrote t1:5 -> abort.
            req(10, vec![rg(1, 0, 9)], vec![k(9, 1)]),
            // Snapshot 11 read t1:[0,9]; only epoch 12 (t2:7) is later -> commit.
            req(11, vec![rg(1, 0, 9)], vec![k(9, 2)]),
            // Snapshot 11 read t2:[7,7]; epoch 12 wrote t2:7 -> abort.
            req(11, vec![rg(2, 7, 7)], vec![k(9, 3)]),
            // Snapshot 10 read ranges that miss t1:5 and t2:7 -> commit.
            req(10, vec![rg(1, 6, 100), rg(2, 0, 6), rg(2, 8, 8), rg(3, 0, 9)], vec![]),
        ];
        let (dec, all) = validate_batch(&h, reqs);
        assert_eq!(dec, vec![false, true, false, true]);
        assert_eq!(all.keys, vec![k(9, 2)]);
    }

    #[test]
    fn snapshot_out_of_range_and_unsorted_writes() {
        let mut h = hist();
        h.prune(11);
        let reqs = vec![
            // Snapshot older than the retained history -> abort.
            req(10, vec![], vec![k(1, 1)]),
            // Snapshot in the future -> abort.
            req(13, vec![], vec![k(1, 2)]),
            // Unsorted writes -> abort.
            req(12, vec![], vec![k(1, 4), k(1, 3)]),
            // Duplicate writes -> abort.
            req(12, vec![], vec![k(1, 4), k(1, 4)]),
            // Fine.
            req(12, vec![], vec![k(1, 4)]),
        ];
        let (dec, all) = validate_batch(&h, reqs);
        assert_eq!(dec, vec![false, false, false, false, true]);
        assert_eq!(all.keys, vec![k(1, 4)]);
    }

    #[test]
    fn in_batch_conflicts() {
        let h = History::new(0);
        let reqs = vec![
            req(0, vec![], vec![k(1, 5), k(1, 6)]),
            // Reads t1:[0,5], hits the committed t1:5 -> abort.
            req(0, vec![rg(1, 0, 5)], vec![k(2, 1)]),
            // Reads t2:[1,1]: only the aborted request wrote it -> commit.
            req(0, vec![rg(2, 1, 1)], vec![k(1, 6), k(3, 0)]),
            // Reads t3:[-5,-1]: misses t3:0 -> commit.
            req(0, vec![rg(3, -5, -1)], vec![k(0, 0)]),
            // Reads t3:[0,0] -> abort.
            req(0, vec![rg(3, 0, 0)], vec![]),
        ];
        let (dec, all) = validate_batch(&h, reqs);
        assert_eq!(dec, vec![true, false, true, true, false]);
        assert_eq!(all.keys, vec![k(0, 0), k(1, 5), k(1, 6), k(3, 0)]);
    }

    #[test]
    fn many_requests_union_and_conflicts() {
        // Exercise run compaction: 200 blind writers with overlapping keys,
        // then readers of a hit key and of a missed key.
        let h = History::new(0);
        let mut reqs = Vec::new();
        for i in 0..200i64 {
            let mut w: Vec<GKey> = (0..(i % 7 + 1)).map(|d| k(1, (i * 3 + d * 5) % 500)).collect();
            w.sort_by(by_key);
            w.dedup();
            reqs.push(req(0, vec![], w));
        }
        let mut expected: Vec<GKey> = reqs.iter().flat_map(|r| r.writes.iter().cloned()).collect();
        expected.sort_by(by_key);
        expected.dedup();
        let hit = expected[expected.len() / 2].clone();
        let miss = (0..500).map(|x| k(1, x)).find(|g| !expected.contains(g));
        reqs.push(req(0, vec![KeyRange::point(1, &hit.key)], vec![]));
        if let Some(m) = &miss {
            reqs.push(req(0, vec![KeyRange::point(1, &m.key)], vec![]));
        }
        let (dec, all) = validate_batch(&h, reqs);
        assert!(dec[..200].iter().all(|&d| d));
        assert!(!dec[200]);
        if miss.is_some() {
            assert!(dec[201]);
        }
        assert_eq!(all.keys, expected);
    }

    #[test]
    fn history_does_not_retain_a_sparse_request_allocation() {
        let mut h = History::new(0);
        let mut writes = Vec::with_capacity(1_000_000);
        writes.extend([k(1, 1), k(1, 2), k(1, 3)]);
        let (dec, all) = validate_batch(&h, vec![req(0, vec![], writes)]);
        assert_eq!(dec, [true]);
        assert!(h.push(all));
        assert_eq!(h.sets[0], [k(1, 1), k(1, 2), k(1, 3)]);
        assert!(h.sets[0].capacity() <= 2 * h.sets[0].len());
    }

    #[test]
    fn validation_moves_byte_keys_through_run_compaction() {
        let h = History::new(0);
        let mut reqs = Vec::new();
        let mut buffers = Vec::new();
        for i in 0..65u8 {
            let bytes = vec![i; 4096];
            buffers.push(bytes.as_ptr());
            reqs.push(req(0, vec![], vec![GKey { table: 1, key: Key::B(bytes) }]));
        }
        let (dec, all) = validate_batch(&h, reqs);
        assert_eq!(dec, vec![true; buffers.len()]);
        assert_eq!(all.len(), buffers.len());
        for (g, original) in all.keys.iter().zip(buffers) {
            let Key::B(bytes) = &g.key else { panic!("expected byte key") };
            assert_eq!(bytes.as_ptr(), original);
        }
    }

    #[test]
    fn merge_union_dedups() {
        let a = vec![k(1, 1), k(1, 3), k(2, 0)];
        let b = vec![k(1, 2), k(1, 3), k(3, 0)];
        assert_eq!(merge_union(a, b), vec![k(1, 1), k(1, 2), k(1, 3), k(2, 0), k(3, 0)]);
    }

    #[test]
    fn read_union_preserves_mixed_key_coverage() {
        let keys = [Key::empty(), Key::B(vec![0]), Key::W(0), Key::B(vec![0; 8]), Key::B(vec![0; 9]), Key::W(1)];
        let mut ranges = Vec::new();
        for lo in &keys {
            for hi in keys.iter().map(|k| Some(k.clone_key())).chain([None]) {
                ranges.push(KeyRange { table: 1, lo: lo.clone_key(), hi });
            }
        }
        ranges.push(KeyRange { table: 2, lo: Key::W(0), hi: None });
        for a in &ranges {
            for b in &ranges {
                let (mut prev, mut next) = (a.clone(), b.clone());
                let ok = try_extend_range(&mut prev, &mut next);
                let touch = a.hi.as_ref().is_none_or(|hi| hi.to_bytes() >= b.lo.to_bytes());
                assert_eq!(ok, a.table == b.table && a.lo.to_bytes() <= b.lo.to_bytes() && touch);
                if ok {
                    for key in &keys {
                        let same = |r: &KeyRange| range_contains_exec(r, &GKey { table: 1, key: key.clone_key() });
                        assert_eq!(same(&prev), same(a) || same(b));
                    }
                } else {
                    assert_eq!((&prev, &next), (a, b));
                }
            }
        }
    }

    #[test]
    fn reads_hit_binary_search() {
        let ws = [k(1, 2), k(1, 8), k(2, -3)];
        assert!(reads_hit(&[rg(1, 3, 8)], &ws));
        assert!(!reads_hit(&[rg(1, 3, 7)], &ws));
        assert!(reads_hit(&[rg(2, -3, -3)], &ws));
        assert!(!reads_hit(&[rg(2, -2, 100), rg(0, -100, 100), rg(3, 0, 0)], &ws));
        assert!(!reads_hit(&[rg(1, 5, 3)], &ws));
        assert!(!reads_hit(&[rg(1, 0, 9)], &[]));
    }

    #[test]
    fn reads_hit_byte_keys() {
        let bk = |s: &[u8]| GKey { table: 1, key: Key::B(s.to_vec()) };
        let br = |lo: &[u8], hi: Option<&[u8]>| KeyRange {
            table: 1,
            lo: Key::B(lo.to_vec()),
            hi: hi.map(|h| Key::B(h.to_vec())),
        };
        let ws = [bk(b"ab"), bk(b"abc"), bk(b"b")];
        assert!(reads_hit(&[br(b"abb", Some(b"abd"))], &ws));
        // Half-open: the upper bound `b` itself is outside.
        assert!(!reads_hit(&[br(b"abd", Some(b"b"))], &ws));
        assert!(reads_hit(&[br(b"abd", None)], &ws));
        assert!(!reads_hit(&[br(b"a", Some(b"ab"))], &ws));
        assert!(reads_hit(&[KeyRange::point(1, &Key::B(b"ab".to_vec()))], &ws));
        assert!(!reads_hit(&[KeyRange::point(1, &Key::B(b"abb".to_vec()))], &ws));
    }
}
