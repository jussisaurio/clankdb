//! A transaction's pending writes, kept as a short log of sorted runs.
//!
//! Each statement of a transaction produces one sorted batch. `OpRuns`
//! collects them for the commit: a batch whose keys all follow the newest
//! run is appended to it (a move, no copy), and otherwise it starts a new
//! run; neighbouring runs of similar size are merged, so there are at most
//! about `log2(n)` runs. Pushing batches `b1, ..., bn` onto `new()` gives
//! the map view `runs_map(seq![b1, ..., bn])`, the right-biased union, and
//! `into_ops` folds the runs into one sorted batch with that map view. So
//! by `lemma_apply_runs`, applying it to the snapshot equals applying the
//! statements' batches in order.
use crate::coalesce::*;
use clank_spec::*;
use vstd::prelude::*;

verus! {

broadcast use group_bytes_lt;

/// Map view of a sequence of batches: later batches win.
pub open spec fn runs_map(rs: Seq<Seq<OpV>>) -> Map<Seq<u8>, Option<Seq<Val>>>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Map::empty()
    } else {
        runs_map(rs.drop_last()).union_prefer_right(ops_map(rs.last()))
    }
}

/// Apply a sequence of batches in order.
pub open spec fn apply_runs(base: Seq<Entry>, rs: Seq<Seq<OpV>>) -> Seq<Entry>
    decreases rs.len(),
{
    if rs.len() == 0 {
        base
    } else {
        apply_ops(apply_runs(base, rs.drop_last()), rs.last())
    }
}

/// Every batch is strictly sorted.
pub open spec fn batches_sorted(rs: Seq<Seq<OpV>>) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> ops_sorted(#[trigger] rs[i])
}

/// The views of a sequence of runs.
pub open spec fn runs_view(rs: Seq<Vec<KeyOp>>) -> Seq<Seq<OpV>> {
    rs.map_values(|r: Vec<KeyOp>| ops_view(r@))
}

proof fn lemma_union_assoc(
    a: Map<Seq<u8>, Option<Seq<Val>>>,
    b: Map<Seq<u8>, Option<Seq<Val>>>,
    c: Map<Seq<u8>, Option<Seq<Val>>>,
)
    ensures
        a.union_prefer_right(b).union_prefer_right(c) == a.union_prefer_right(
            b.union_prefer_right(c),
        ),
{
    assert(a.union_prefer_right(b).union_prefer_right(c) =~= a.union_prefer_right(
        b.union_prefer_right(c),
    ));
}

proof fn lemma_union_empty(a: Map<Seq<u8>, Option<Seq<Val>>>)
    ensures
        a.union_prefer_right(Map::empty()) == a,
        Map::empty().union_prefer_right(a) == a,
{
    assert(a.union_prefer_right(Map::empty()) =~= a);
    assert(Map::empty().union_prefer_right(a) =~= a);
}

/// The map view of a concatenation is the right-biased union.
pub proof fn lemma_ops_map_cat(x: Seq<OpV>, y: Seq<OpV>)
    ensures
        ops_map(x + y) == ops_map(x).union_prefer_right(ops_map(y)),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
        lemma_union_empty(ops_map(x));
    } else {
        let y1 = y.drop_last();
        lemma_ops_map_cat(x, y1);
        assert((x + y).drop_last() =~= x + y1);
        assert((x + y).last() == y.last());
        assert(ops_map(x).union_prefer_right(ops_map(y1)).insert(y.last().0, y.last().1)
            =~= ops_map(x).union_prefer_right(ops_map(y1).insert(y.last().0, y.last().1)));
    }
}

/// Two sorted batches, the first wholly below the second, concatenate to a
/// sorted batch.
proof fn lemma_sorted_cat(x: Seq<OpV>, y: Seq<OpV>)
    requires
        ops_sorted(x),
        ops_sorted(y),
        x.len() > 0,
        y.len() > 0,
        bytes_lt(x.last().0, y[0].0),
    ensures
        ops_sorted(x + y),
{
    let z = x + y;
    assert forall|i: int, j: int| 0 <= i < j < z.len() implies bytes_lt((#[trigger] z[i]).0, (#[trigger] z[j]).0) by {
        if j < x.len() {
            assert(z[i] == x[i] && z[j] == x[j]);
        } else if i >= x.len() {
            assert(z[i] == y[i - x.len()] && z[j] == y[j - x.len()]);
        } else {
            assert(z[i] == x[i] && z[j] == y[j - x.len()]);
            if i < x.len() - 1 {
                assert(bytes_lt(x[i].0, x[x.len() - 1].0));
            }
            if j > x.len() {
                assert(bytes_lt(y[0].0, y[j - x.len()].0));
            }
        }
    }
}

/// `apply_runs` on map views.
proof fn lemma_apply_runs_map(base: Seq<Entry>, rs: Seq<Seq<OpV>>)
    requires
        keys_sorted(base),
        batches_sorted(rs),
    ensures
        keys_sorted(apply_runs(base, rs)),
        entries_map(apply_runs(base, rs)) == apply_ops_map(entries_map(base), runs_map(rs)),
    decreases rs.len(),
{
    if rs.len() == 0 {
        lemma_aom_empty(entries_map(base));
    } else {
        let p = rs.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies ops_sorted(#[trigger] p[i]) by {
            assert(p[i] == rs[i]);
        }
        lemma_apply_runs_map(base, p);
        assert(ops_sorted(rs[rs.len() - 1]));
        lemma_apply_ops_map(apply_runs(base, p), rs.last());
        lemma_aom_compose(entries_map(base), runs_map(p), ops_map(rs.last()));
    }
}

/// Applying a batch whose map view is `runs_map(rs)` equals applying the
/// batches of `rs` in order: a transaction's statements may be committed as
/// one storage update per table.
pub proof fn lemma_apply_runs(base: Seq<Entry>, rs: Seq<Seq<OpV>>, c: Seq<OpV>)
    requires
        keys_sorted(base),
        batches_sorted(rs),
        ops_sorted(c),
        ops_map(c) == runs_map(rs),
    ensures
        apply_ops(base, c) == apply_runs(base, rs),
{
    lemma_apply_runs_map(base, rs);
    lemma_apply_ops_map(base, c);
    let l = apply_ops(base, c);
    let r = apply_runs(base, rs);
    lemma_entries_map_is_kv(l);
    lemma_entries_map_is_kv(r);
    assert(kv_sorted(l));
    assert(kv_sorted(r));
    lemma_kv_map_injective(l, r);
}

/// Every run is strictly sorted and not empty.
pub open spec fn runs_ok(rs: Seq<Vec<KeyOp>>) -> bool {
    forall|i: int|
        0 <= i < rs.len() ==> ops_sorted(ops_view((#[trigger] rs[i])@)) && rs[i]@.len() > 0
}

proof fn lemma_runs_view_push(rs: Seq<Vec<KeyOp>>, r: Vec<KeyOp>)
    ensures
        runs_view(rs.push(r)) == runs_view(rs).push(ops_view(r@)),
{
    assert(runs_view(rs.push(r)) =~= runs_view(rs).push(ops_view(r@)));
}

/// Pushing a run adds its map view on the right.
proof fn lemma_runs_map_push(rs: Seq<Vec<KeyOp>>, r: Vec<KeyOp>)
    ensures
        runs_map(runs_view(rs.push(r))) == runs_map(runs_view(rs)).union_prefer_right(
            ops_map(ops_view(r@)),
        ),
{
    lemma_runs_view_push(rs, r);
    assert(runs_view(rs).push(ops_view(r@)).drop_last() =~= runs_view(rs));
}

/// The runs of `runs_ok` sequences, viewed, are sorted.
proof fn lemma_runs_ok_sorted(rs: Seq<Vec<KeyOp>>)
    requires
        runs_ok(rs),
    ensures
        batches_sorted(runs_view(rs)),
{
    assert forall|i: int| 0 <= i < runs_view(rs).len() implies ops_sorted(
        #[trigger] runs_view(rs)[i],
    ) by {
        assert(ops_sorted(ops_view(rs[i]@)));
    }
}

/// A sorted batch with a non-empty map view is not empty.
proof fn lemma_nonempty(s: Seq<OpV>, k: Seq<u8>)
    requires
        ops_map(s).contains_key(k),
    ensures
        s.len() > 0,
{
    if s.len() == 0 {
        assert(ops_map(s) == Map::<Seq<u8>, Option<Seq<Val>>>::empty());
    }
}

/// Verified runtime check that a batch is strictly sorted.
pub fn ops_are_sorted(b: &[KeyOp]) -> (r: bool)
    ensures
        r == ops_sorted(ops_view(b@)),
{
    let ghost v = ops_view(b@);
    if b.len() == 0 {
        return true;
    }
    let mut i: usize = 1;
    while i < b.len()
        invariant
            v == ops_view(b@),
            1 <= i <= b.len(),
            forall|s: int, t: int| 0 <= s < t < i ==> bytes_lt((#[trigger] v[s]).0, (#[trigger] v[t]).0),
        decreases b.len() - i,
    {
        if !key_less(&b[i - 1].key, &b[i].key) {
            proof {
                assert(v[i - 1].0 == b@[i - 1].key@ && v[i as int].0 == b@[i as int].key@);
            }
            return false;
        }
        proof {
            assert(bytes_lt(v[i - 1].0, v[i as int].0));
            assert forall|s: int, t: int| 0 <= s < t < i + 1 implies bytes_lt((#[trigger] v[s]).0, (#[trigger] v[t]).0) by {
                if t == i && s < i - 1 {
                    assert(bytes_lt(v[s].0, v[i - 1].0));
                }
            }
        }
        i += 1;
    }
    true
}

/// Merge two sorted batches, the newer winning on equal keys. A newer batch
/// wholly above the older one is appended by moving, without copies.
pub fn merge_owned(a: Vec<KeyOp>, b: Vec<KeyOp>) -> (r: Vec<KeyOp>)
    requires
        ops_sorted(ops_view(a@)),
        ops_sorted(ops_view(b@)),
    ensures
        ops_sorted(ops_view(r@)),
        ops_map(ops_view(r@)) == ops_map(ops_view(a@)).union_prefer_right(ops_map(ops_view(b@))),
{
    let ghost av = ops_view(a@);
    let ghost bv = ops_view(b@);
    if a.len() == 0 {
        proof {
            assert(av =~= Seq::<OpV>::empty());
            lemma_union_empty(ops_map(bv));
        }
        return b;
    }
    if b.len() == 0 {
        proof {
            assert(bv =~= Seq::<OpV>::empty());
            lemma_union_empty(ops_map(av));
        }
        return a;
    }
    if key_less(&a[a.len() - 1].key, &b[0].key) {
        let mut a = a;
        let mut b = b;
        a.append(&mut b);
        proof {
            assert(ops_view(a@) =~= av + bv);
            assert(av.last().0 == av[av.len() - 1].0);
            lemma_sorted_cat(av, bv);
            lemma_ops_map_cat(av, bv);
        }
        a
    } else {
        coalesce(a, b)
    }
}

/// The pending writes of one table in a transaction.
pub struct OpRuns {
    runs: Vec<Vec<KeyOp>>,
}

impl OpRuns {
    /// The pending writes: the right-biased union of the batches pushed.
    pub closed spec fn map(&self) -> Map<Seq<u8>, Option<Seq<Val>>> {
        runs_map(runs_view(self.runs@))
    }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        runs_ok(self.runs@)
    }

    /// No writes.
    pub fn empty() -> (r: Self)
        ensures
            r.map() == Map::<Seq<u8>, Option<Seq<Val>>>::empty(),
    {
        let r = OpRuns { runs: Vec::new() };
        proof {
            assert(runs_view(r.runs@) =~= Seq::<Seq<OpV>>::empty());
        }
        r
    }

    /// Nothing was written: no batch has a key.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r ==> self.map() == Map::<Seq<u8>, Option<Seq<Val>>>::empty(),
    {
        proof {
            use_type_invariant(self);
        }
        let r = self.runs.len() == 0;
        proof {
            if r {
                assert(runs_view(self.runs@) =~= Seq::<Seq<OpV>>::empty());
            }
        }
        r
    }

    /// Add the next statement's batch. A batch that is not strictly sorted
    /// is refused and changes nothing.
    pub fn push(&mut self, batch: Vec<KeyOp>) -> (ok: bool)
        ensures
            ok == ops_sorted(ops_view(batch@)),
            ok ==> final(self).map() == old(self).map().union_prefer_right(
                ops_map(ops_view(batch@)),
            ),
            !ok ==> final(self).map() == old(self).map(),
            puts_only(old(self).map()) && puts_only(ops_map(ops_view(batch@))) ==> puts_only(final(self).map()),
    {
        if !ops_are_sorted(&batch) {
            return false;
        }
        let mut me = OpRuns::empty();
        core::mem::swap(&mut me, self);
        proof {
            use_type_invariant(&me);
        }
        let ghost bv = ops_view(batch@);
        let ghost target = me.map().union_prefer_right(ops_map(bv));
        let mut runs = me.runs;
        if batch.len() == 0 {
            proof {
                assert(bv =~= Seq::<OpV>::empty());
                lemma_union_empty(runs_map(runs_view(runs@)));
            }
            *self = OpRuns { runs };
            return true;
        }
        let n = runs.len();
        let append = n > 0 && {
            let last = &runs[n - 1];
            proof {
                assert(runs@[n - 1]@.len() > 0);
            }
            key_less(&last[last.len() - 1].key, &batch[0].key)
        };
        if append {
            let ghost rs0 = runs@;
            let mut last = runs.pop().unwrap();
            let ghost lv = ops_view(last@);
            proof {
                assert(rs0 =~= runs@.push(last));
                lemma_runs_map_push(runs@, last);
                assert(ops_sorted(ops_view(rs0[rs0.len() - 1]@)));
                assert(lv.last().0 == last@[last@.len() - 1].key@);
                assert(bv[0].0 == batch@[0].key@);
                lemma_sorted_cat(lv, bv);
                lemma_ops_map_cat(lv, bv);
                lemma_union_assoc(runs_map(runs_view(runs@)), ops_map(lv), ops_map(bv));
            }
            let mut b = batch;
            last.append(&mut b);
            proof {
                assert(ops_view(last@) =~= lv + bv);
                lemma_runs_map_push(runs@, last);
                assert forall|i: int| 0 <= i < runs@.push(last).len() implies ops_sorted(
                    ops_view((#[trigger] runs@.push(last)[i])@),
                ) && runs@.push(last)[i]@.len() > 0 by {
                    if i < runs@.len() {
                        assert(runs@.push(last)[i] == rs0[i]);
                    }
                }
            }
            runs.push(last);
        } else {
            proof {
                lemma_runs_map_push(runs@, batch);
                assert forall|i: int| 0 <= i < runs@.push(batch).len() implies ops_sorted(
                    ops_view((#[trigger] runs@.push(batch)[i])@),
                ) && runs@.push(batch)[i]@.len() > 0 by {
                    if i < runs@.len() {
                        assert(runs@.push(batch)[i] == runs@[i]);
                    }
                }
            }
            runs.push(batch);
        }
        while runs.len() >= 2 && runs[runs.len() - 2].len() / 2 <= runs[runs.len() - 1].len()
            invariant
                runs_ok(runs@),
                runs_map(runs_view(runs@)) == target,
            decreases runs.len(),
        {
            let ghost rs0 = runs@;
            let b = runs.pop().unwrap();
            let a = runs.pop().unwrap();
            let ghost av = ops_view(a@);
            let ghost bv2 = ops_view(b@);
            proof {
                assert(rs0 =~= runs@.push(a).push(b));
                assert(rs0[rs0.len() - 2] == a && rs0[rs0.len() - 1] == b);
                lemma_runs_map_push(runs@.push(a), b);
                lemma_runs_map_push(runs@, a);
                lemma_union_assoc(runs_map(runs_view(runs@)), ops_map(av), ops_map(bv2));
            }
            let m = merge_owned(a, b);
            proof {
                let k = bv2.last().0;
                assert(ops_map(bv2) == ops_map(bv2.drop_last()).insert(k, bv2.last().1));
                assert(ops_map(av).union_prefer_right(ops_map(bv2)).contains_key(k));
                lemma_nonempty(ops_view(m@), k);
                lemma_runs_map_push(runs@, m);
                assert forall|i: int| 0 <= i < runs@.push(m).len() implies ops_sorted(
                    ops_view((#[trigger] runs@.push(m)[i])@),
                ) && runs@.push(m)[i]@.len() > 0 by {
                    if i < runs@.len() {
                        assert(runs@.push(m)[i] == rs0[i]);
                    }
                }
            }
            runs.push(m);
        }
        *self = OpRuns { runs };
        true
    }

    /// One sorted batch with the map view of the pending writes.
    pub fn into_ops(self) -> (r: Vec<KeyOp>)
        ensures
            ops_sorted(ops_view(r@)),
            ops_map(ops_view(r@)) == self.map(),
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost target = self.map();
        let mut runs = self.runs;
        proof {
            lemma_runs_ok_sorted(runs@);
        }
        let mut acc: Vec<KeyOp> = Vec::new();
        proof {
            assert(ops_view(acc@) =~= Seq::<OpV>::empty());
            lemma_union_empty(runs_map(runs_view(runs@)));
        }
        while runs.len() > 0
            invariant
                runs_ok(runs@),
                ops_sorted(ops_view(acc@)),
                runs_map(runs_view(runs@)).union_prefer_right(ops_map(ops_view(acc@))) == target,
            decreases runs.len(),
        {
            let ghost rs0 = runs@;
            let r = runs.pop().unwrap();
            proof {
                assert(rs0 =~= runs@.push(r));
                lemma_runs_map_push(runs@, r);
                assert(ops_sorted(ops_view(rs0[rs0.len() - 1]@)));
                assert forall|i: int| 0 <= i < runs@.len() implies ops_sorted(
                    ops_view((#[trigger] runs@[i])@),
                ) && runs@[i]@.len() > 0 by {
                    assert(runs@[i] == rs0[i]);
                }
                lemma_union_assoc(
                    runs_map(runs_view(runs@)),
                    ops_map(ops_view(r@)),
                    ops_map(ops_view(acc@)),
                );
            }
            acc = merge_owned(r, acc);
        }
        proof {
            assert(runs_view(runs@) =~= Seq::<Seq<OpV>>::empty());
            lemma_union_empty(ops_map(ops_view(acc@)));
        }
        acc
    }
}

/// A single run and a half-open query interval, or an exact point.
/// The point variant compares byte views even across key representations.
spec fn matches_probe(k: Seq<u8>, lo: Seq<u8>, hi: Option<Seq<u8>>, point: bool) -> bool {
    if point { k == lo } else { key_in(k, lo, hi) }
}

proof fn lemma_run_domain(s: Seq<OpV>)
    ensures
        forall|k: Seq<u8>| #[trigger] ops_map(s).contains_key(k) <==> kv_has_key(s, k),
{
    lemma_ops_map_is_kv(s);
    lemma_kv_map_dom(s);
}

fn run_hits(ops: &[KeyOp], lo: &Key, hi: &Option<Key>, point: bool) -> (r: bool)
    requires
        ops_sorted(ops_view(ops@)),
    ensures
        r == exists|k: Seq<u8>| #[trigger] ops_map(ops_view(ops@)).contains_key(k)
            && matches_probe(k, lo@, opt_key_view(*hi), point),
{
    let ghost s = ops_view(ops@);
    let mut l = 0usize;
    let mut h = ops.len();
    while l < h
        invariant
            l <= h <= ops@.len(),
            s == ops_view(ops@),
            ops_sorted(s),
            forall|t: int| 0 <= t < l ==> bytes_lt((#[trigger] s[t]).0, lo@),
            forall|t: int| h <= t < s.len() ==> !bytes_lt((#[trigger] s[t]).0, lo@),
        decreases h - l,
    {
        let m = l + (h - l) / 2;
        proof { assert(s[m as int] == ops@[m as int]@); }
        if key_less(&ops[m].key, lo) {
            proof {
                assert forall|i: int| 0 <= i <= m implies bytes_lt((#[trigger] s[i]).0, lo@) by {
                    if i < m { assert(bytes_lt(s[i].0, s[m as int].0)); }
                }
            }
            l = m + 1;
        } else {
            proof {
                assert forall|i: int| m <= i < s.len() implies !bytes_lt((#[trigger] s[i]).0, lo@) by {
                    if m < i { assert(bytes_lt(s[m as int].0, s[i].0)); }
                }
            }
            h = m;
        }
    }
    let found = l < ops.len() && if point {
        key_same(&ops[l].key, lo)
    } else {
        match hi {
            Some(end) => key_less(&ops[l].key, end),
            None => true,
        }
    };
    proof {
        lemma_run_domain(s);
        if l < s.len() {
            assert(s[l as int] == ops@[l as int]@);
        }
        if found {
            assert(kv_has_key(s, s[l as int].0));
            assert(ops_map(s).contains_key(s[l as int].0));
            assert(matches_probe(s[l as int].0, lo@, opt_key_view(*hi), point));
        } else {
            assert forall|k: Seq<u8>| #[trigger] ops_map(s).contains_key(k)
                implies !matches_probe(k, lo@, opt_key_view(*hi), point) by {
                let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k;
                if l < i { assert(bytes_lt(s[l as int].0, s[i].0)); }
            }
        }
    }
    found
}

impl OpRuns {
    fn touches(&self, lo: &Key, hi: &Option<Key>, point: bool) -> (r: bool)
        ensures
            r == exists|k: Seq<u8>| #[trigger] self.map().contains_key(k)
                && matches_probe(k, lo@, opt_key_view(*hi), point),
    {
        proof { use_type_invariant(self); }
        let ghost rs = self.runs@;
        let mut i = 0usize;
        let mut hit = false;
        while i < self.runs.len()
            invariant
                rs == self.runs@,
                runs_ok(rs),
                i <= rs.len(),
                hit == exists|k: Seq<u8>| #[trigger] runs_map(runs_view(rs.take(i as int))).contains_key(k)
                    && matches_probe(k, lo@, opt_key_view(*hi), point),
            decreases self.runs.len() - i,
        {
            proof {
                let p = rs.take(i as int);
                assert(rs.take(i + 1) =~= p.push(rs[i as int]));
                lemma_runs_map_push(p, rs[i as int]);
                assert(ops_sorted(ops_view(rs[i as int]@)));
            }
            let this = !hit && run_hits(&self.runs[i], lo, hi, point);
            proof {
                let a = runs_map(runs_view(rs.take(i as int)));
                let b = ops_map(ops_view(rs[i as int]@));
                let c = runs_map(runs_view(rs.take(i + 1)));
                assert forall|k: Seq<u8>| #[trigger] c.contains_key(k) <==> a.contains_key(k) || b.contains_key(k) by {}
                if hit {
                    let k = choose|k: Seq<u8>| #[trigger] a.contains_key(k) && matches_probe(k, lo@, opt_key_view(*hi), point);
                    assert(c.contains_key(k));
                } else if this {
                    let k = choose|k: Seq<u8>| #[trigger] b.contains_key(k) && matches_probe(k, lo@, opt_key_view(*hi), point);
                    assert(c.contains_key(k));
                }
            }
            hit = hit || this;
            i += 1;
        }
        proof {
            assert(rs.take(i as int) =~= rs);
            let a = runs_map(runs_view(rs.take(i as int)));
            assert(a == self.map());
            if hit {
                let k = choose|k: Seq<u8>| #[trigger] a.contains_key(k) && matches_probe(k, lo@, opt_key_view(*hi), point);
                assert(self.map().contains_key(k));
            } else {
                assert forall|k: Seq<u8>| #[trigger] self.map().contains_key(k)
                    implies !matches_probe(k, lo@, opt_key_view(*hi), point) by {
                    assert(a.contains_key(k));
                }
            }
        }
        hit
    }

    /// The pending operations touch this key, including any tombstone.
    pub fn contains_key(&self, key: &Key) -> (r: bool)
        ensures
            r == self.map().contains_key(key@),
            puts_only(self.map()) ==> forall|base: Map<Seq<u8>, Seq<Val>>|
                #[trigger] apply_ops_map(base, self.map()).contains_key(key@)
                    == (r || base.contains_key(key@)),
    {
        let found = self.touches(key, &None, true);
        proof {
            if puts_only(self.map()) && found {
                assert(self.map()[key@] is Some);
            }
        }
        found
    }

    /// False certifies that a range scan of the base sees every change
    /// inside the range: no pending operation affects any such key.
    pub fn overlaps(&self, lo: &Key, hi: &Option<Key>) -> (r: bool)
        ensures
            r == exists|k: Seq<u8>| #[trigger] self.map().contains_key(k)
                && key_in(k, lo@, opt_key_view(*hi)),
            !r ==> forall|base: Map<Seq<u8>, Seq<Val>>, k: Seq<u8>|
                #![trigger apply_ops_map(base, self.map()).contains_key(k)]
                key_in(k, lo@, opt_key_view(*hi)) ==> {
                    let updated = apply_ops_map(base, self.map());
                    &&& updated.contains_key(k) == base.contains_key(k)
                    &&& base.contains_key(k) ==> updated[k] == base[k]
                },
    {
        self.touches(lo, hi, false)
    }
}

impl OpRuns {
    /// The largest pending key, including any tombstone. For put-only
    /// runs the visible maximum is the greater of this and the base max.
    pub fn largest_key(&self) -> (r: Option<&Key>)
        ensures
            r matches Some(k) ==> self.map().contains_key(k@),
            forall|k: Seq<u8>| #[trigger] self.map().contains_key(k) ==>
                (r matches Some(m) && !bytes_lt(m@, k)),
    {
        proof { use_type_invariant(self); }
        let ghost rs = self.runs@;
        let mut i = 0usize;
        let mut best: Option<&Key> = None;
        while i < self.runs.len()
            invariant
                rs == self.runs@,
                runs_ok(rs),
                i <= rs.len(),
                best matches Some(m) ==> runs_map(runs_view(rs.take(i as int))).contains_key(m@),
                forall|k: Seq<u8>| #[trigger] runs_map(runs_view(rs.take(i as int))).contains_key(k) ==>
                    (best matches Some(m) && !bytes_lt(m@, k)),
            decreases self.runs.len() - i,
        {
            let run = &self.runs[i];
            let ghost s = ops_view(run@);
            proof {
                assert(rs[i as int] == *run);
                assert(s.len() > 0);
                assert(ops_sorted(s));
                let p = rs.take(i as int);
                assert(rs.take(i + 1) =~= p.push(*run));
                lemma_runs_map_push(p, *run);
                lemma_run_domain(s);
                assert(kv_has_key(s, s[s.len()-1].0));
                assert(ops_map(s).contains_key(s.last().0));
                assert forall|k: Seq<u8>| #[trigger] ops_map(s).contains_key(k) implies !bytes_lt(s.last().0, k) by {
                    let j = choose|j:int| 0 <= j < s.len() && (#[trigger] s[j]).0 == k;
                    if j < s.len()-1 {
                        assert(bytes_lt(s[j].0, s[s.len()-1].0));
                    }
                }
            }
            let key = &run[run.len()-1].key;
            proof { assert(s[s.len()-1] == run@[s.len()-1]@); }
            if match best { Some(m) => key_less(m, key), None => true } {
                best = Some(key);
            }
            i += 1;
        }
        proof { assert(rs.take(i as int) =~= rs); }
        best
    }
}

impl OpRuns {
    /// Borrow the coalesced writes without consuming them. The caller
    /// keeps the same pending map even when storage application fails.
    pub fn folded(&mut self) -> (r: &[KeyOp])
        ensures
            final(self).map() == old(self).map(),
            ops_sorted(ops_view(r@)),
            ops_map(ops_view(r@)) == old(self).map(),
    {
        let mut old_runs = OpRuns::empty();
        core::mem::swap(self, &mut old_runs);
        let batch = old_runs.into_ops();
        if batch.len() == 0 {
            proof {
                assert(ops_view(batch@) =~= Seq::<OpV>::empty());
                assert(ops_map(ops_view(batch@)) =~= Map::empty());
            }
            return &[];
        }
        let mut runs = Vec::new();
        runs.push(batch);
        proof {
            let e = Seq::<Vec<KeyOp>>::empty();
            assert(runs@ =~= e.push(batch));
            lemma_runs_map_push(e, batch);
            lemma_union_empty(ops_map(ops_view(batch@)));
            assert(runs_ok(runs@));
        }
        *self = OpRuns { runs };
        self.runs[0].as_slice()
    }
}

/// A put-only map changes values but never removes existing keys.
pub open spec fn puts_only(m: Map<Seq<u8>, Option<Seq<Val>>>) -> bool {
    forall|k: Seq<u8>| #[trigger] m.contains_key(k) ==> m[k] is Some
}

proof fn lemma_put_batch(s: Seq<OpV>)
    requires forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).1 is Some,
    ensures puts_only(ops_map(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).1 is Some by {
            assert(d[i] == s[i]);
        }
        lemma_put_batch(d);
        assert(s[s.len()-1].1 is Some);
        assert(ops_map(s) == ops_map(d).insert(s.last().0, s.last().1));
    }
}

/// Certify the premise under which membership and maximum are additive.
pub fn put_batch(batch: &[KeyOp]) -> (ok: bool)
    ensures ok ==> puts_only(ops_map(ops_view(batch@))),
{
    let ghost s = ops_view(batch@);
    let mut i = 0usize;
    while i < batch.len()
        invariant
            s == ops_view(batch@),
            i <= batch.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] s[j]).1 is Some,
        decreases batch.len() - i,
    {
        if batch[i].row.is_none() {
            return false;
        }
        proof { assert(s[i as int] == batch@[i as int]@); }
        i += 1;
    }
    proof { lemma_put_batch(s); }
    true
}

} // verus!
