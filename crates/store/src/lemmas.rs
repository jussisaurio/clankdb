//! Pure spec-level lemmas about sorted entry sequences, `apply_ops`,
//! `lookup` and `entries_in_range`, plus the generic concatenation `cat`
//! used to give meaning to lists of tree nodes and leaf-building plans.
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use clank_spec::*;
use vstd::prelude::*;

verus! {

/// Concatenation of `f(x)` over a sequence.
pub open spec fn cat<A>(s: Seq<A>, f: spec_fn(A) -> Seq<Entry>) -> Seq<Entry>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        cat(s.drop_last(), f) + f(s.last())
    }
}

/// Every key of `s` lies in `[lo, hi)`.
pub open spec fn keys_in(s: Seq<Entry>, lo: int, hi: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> lo <= (#[trigger] s[i]).0 < hi
}

/// Every key of `o` lies in `[lo, hi)`.
pub open spec fn ops_keys_in(o: Seq<OpV>, lo: int, hi: int) -> bool {
    forall|i: int| 0 <= i < o.len() ==> lo <= (#[trigger] o[i]).0 < hi
}

pub open spec fn kmin() -> int {
    i64::MIN as int
}

pub open spec fn kmax() -> int {
    i64::MAX as int + 1
}

// ---------------------------------------------------------------------------
// cat
// ---------------------------------------------------------------------------
pub proof fn lemma_cat_empty<A>(f: spec_fn(A) -> Seq<Entry>)
    ensures
        cat(Seq::<A>::empty(), f) == Seq::<Entry>::empty(),
{
}

pub proof fn lemma_cat_push<A>(s: Seq<A>, x: A, f: spec_fn(A) -> Seq<Entry>)
    ensures
        cat(s.push(x), f) == cat(s, f) + f(x),
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_cat_one<A>(x: A, f: spec_fn(A) -> Seq<Entry>)
    ensures
        cat(seq![x], f) == f(x),
{
    assert(seq![x].drop_last() =~= Seq::<A>::empty());
    assert(cat(Seq::<A>::empty(), f) == Seq::<Entry>::empty());
    assert(seq![x].last() == x);
    assert(Seq::<Entry>::empty() + f(x) =~= f(x));
}

pub proof fn lemma_cat_add<A>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> Seq<Entry>)
    ensures
        cat(a + b, f) == cat(a, f) + cat(b, f),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(cat(a, f) + Seq::<Entry>::empty() =~= cat(a, f));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_cat_add(a, b.drop_last(), f);
        assert(cat(a + b, f) =~= cat(a, f) + cat(b, f));
    }
}

/// `cat(s[0..i+1]) == cat(s[0..i]) + f(s[i])`.
pub proof fn lemma_cat_prefix_step<A>(s: Seq<A>, i: int, f: spec_fn(A) -> Seq<Entry>)
    requires
        0 <= i < s.len(),
    ensures
        cat(s.subrange(0, i + 1), f) == cat(s.subrange(0, i), f) + f(s[i]),
{
    assert(s.subrange(0, i + 1) =~= s.subrange(0, i).push(s[i]));
    lemma_cat_push(s.subrange(0, i), s[i], f);
}

/// `cat(s[a..b+1]) == cat(s[a..b]) + f(s[b])`.
pub proof fn lemma_cat_range_step<A>(s: Seq<A>, a: int, b: int, f: spec_fn(A) -> Seq<Entry>)
    requires
        0 <= a <= b < s.len(),
    ensures
        cat(s.subrange(a, b + 1), f) == cat(s.subrange(a, b), f) + f(s[b]),
{
    assert(s.subrange(a, b + 1) =~= s.subrange(a, b).push(s[b]));
    lemma_cat_push(s.subrange(a, b), s[b], f);
}

/// `cat(s) == cat(s[0..i]) + cat(s[i..j]) + cat(s[j..])`.
pub proof fn lemma_cat_split3<A>(s: Seq<A>, i: int, j: int, f: spec_fn(A) -> Seq<Entry>)
    requires
        0 <= i <= j <= s.len(),
    ensures
        cat(s, f) == cat(s.subrange(0, i), f) + cat(s.subrange(i, j), f) + cat(
            s.subrange(j, s.len() as int),
            f,
        ),
{
    let p = s.subrange(0, i);
    let m = s.subrange(i, j);
    let q = s.subrange(j, s.len() as int);
    assert(s =~= (p + m) + q);
    lemma_cat_add(p + m, q, f);
    lemma_cat_add(p, m, f);
}

/// `cat(s) == cat(s[0..i]) + cat(s[i..])`.
pub proof fn lemma_cat_split2<A>(s: Seq<A>, i: int, f: spec_fn(A) -> Seq<Entry>)
    requires
        0 <= i <= s.len(),
    ensures
        cat(s, f) == cat(s.subrange(0, i), f) + cat(s.subrange(i, s.len() as int), f),
{
    assert(s =~= s.subrange(0, i) + s.subrange(i, s.len() as int));
    lemma_cat_add(s.subrange(0, i), s.subrange(i, s.len() as int), f);
}

/// `cat(s[a..c]) == cat(s[a..b]) + cat(s[b..c])`.
pub proof fn lemma_cat_range_split<A>(s: Seq<A>, a: int, b: int, c: int, f: spec_fn(A) -> Seq<Entry>)
    requires
        0 <= a <= b <= c <= s.len(),
    ensures
        cat(s.subrange(a, c), f) == cat(s.subrange(a, b), f) + cat(s.subrange(b, c), f),
{
    assert(s.subrange(a, c) =~= s.subrange(a, b) + s.subrange(b, c));
    lemma_cat_add(s.subrange(a, b), s.subrange(b, c), f);
}

/// `keys_in` distributes over `cat` (both directions).
pub proof fn lemma_cat_keys_in<A>(s: Seq<A>, f: spec_fn(A) -> Seq<Entry>, lo: int, hi: int)
    ensures
        keys_in(cat(s, f), lo, hi) <==> (forall|i: int|
            0 <= i < s.len() ==> keys_in(#[trigger] f(s[i]), lo, hi)),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_cat_keys_in(s.drop_last(), f, lo, hi);
        let a = cat(s.drop_last(), f);
        let b = f(s.last());
        lemma_keys_in_add(a, b, lo, hi);
        if keys_in(cat(s, f), lo, hi) {
            assert forall|i: int| 0 <= i < s.len() implies keys_in(#[trigger] f(s[i]), lo, hi) by {
                if i < s.len() - 1 {
                    assert(s.drop_last()[i] == s[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < s.len() ==> keys_in(#[trigger] f(s[i]), lo, hi) {
            assert forall|i: int|
                0 <= i < s.drop_last().len() implies keys_in(
                #[trigger] f(s.drop_last()[i]),
                lo,
                hi,
            ) by {
                assert(s.drop_last()[i] == s[i]);
            }
            assert(keys_in(b, lo, hi));
        }
    }
}

/// `entries_fit` distributes over `cat`.
pub proof fn lemma_cat_fit<A>(s: Seq<A>, f: spec_fn(A) -> Seq<Entry>, sch: Seq<ColType>)
    requires
        forall|i: int| 0 <= i < s.len() ==> entries_fit(#[trigger] f(s[i]), sch),
    ensures
        entries_fit(cat(s, f), sch),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|i: int|
            0 <= i < s.drop_last().len() implies entries_fit(#[trigger] f(s.drop_last()[i]), sch) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_cat_fit(s.drop_last(), f, sch);
        assert(entries_fit(f(s[s.len() - 1]), sch));
        lemma_fit_add(cat(s.drop_last(), f), f(s.last()), sch);
    }
}

// ---------------------------------------------------------------------------
// keys_in / sortedness / fit basics
// ---------------------------------------------------------------------------
pub proof fn lemma_keys_in_add(a: Seq<Entry>, b: Seq<Entry>, lo: int, hi: int)
    ensures
        keys_in(a + b, lo, hi) <==> (keys_in(a, lo, hi) && keys_in(b, lo, hi)),
{
    if keys_in(a + b, lo, hi) {
        assert forall|i: int| 0 <= i < a.len() implies lo <= (#[trigger] a[i]).0 < hi by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies lo <= (#[trigger] b[i]).0 < hi by {
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

pub proof fn lemma_keys_in_sub(s: Seq<Entry>, a: int, b: int, lo: int, hi: int)
    requires
        keys_in(s, lo, hi),
        0 <= a <= b <= s.len(),
    ensures
        keys_in(s.subrange(a, b), lo, hi),
{
    assert forall|i: int| 0 <= i < b - a implies lo <= (#[trigger] s.subrange(a, b)[i]).0 < hi by {
        assert(s.subrange(a, b)[i] == s[a + i]);
    }
}

pub proof fn lemma_keys_in_weaken(s: Seq<Entry>, lo: int, hi: int, lo2: int, hi2: int)
    requires
        keys_in(s, lo, hi),
        lo2 <= lo,
        hi <= hi2,
    ensures
        keys_in(s, lo2, hi2),
{
}

/// A sorted sequence lies between its first and last key.
pub proof fn lemma_sorted_keys_in(s: Seq<Entry>)
    requires
        keys_sorted(s),
        s.len() > 0,
    ensures
        keys_in(s, s[0].0 as int, s.last().0 as int + 1),
{
    assert forall|i: int| 0 <= i < s.len() implies s[0].0 <= (#[trigger] s[i]).0 <= s.last().0 by {
        if i > 0 {
            assert(s[0].0 < s[i].0);
        }
        if i < s.len() - 1 {
            assert(s[i].0 < s[s.len() - 1].0);
        }
    }
}

pub proof fn lemma_sorted_sub(s: Seq<Entry>, a: int, b: int)
    requires
        keys_sorted(s),
        0 <= a <= b <= s.len(),
    ensures
        keys_sorted(s.subrange(a, b)),
{
    assert forall|i: int, j: int|
        0 <= i < j < s.subrange(a, b).len() implies (#[trigger] s.subrange(a, b)[i]).0 < (
    #[trigger] s.subrange(a, b)[j]).0 by {
        assert(s.subrange(a, b)[i] == s[a + i]);
        assert(s.subrange(a, b)[j] == s[a + j]);
    }
}

pub proof fn lemma_sorted_add(a: Seq<Entry>, b: Seq<Entry>, t: int)
    requires
        keys_sorted(a),
        keys_sorted(b),
        keys_in(a, kmin(), t),
        keys_in(b, t, kmax()),
    ensures
        keys_sorted(a + b),
{
    assert forall|i: int, j: int|
        0 <= i < j < (a + b).len() implies (#[trigger] (a + b)[i]).0 < (#[trigger] (a + b)[j]).0 by {
        if j < a.len() {
            assert((a + b)[i] == a[i]);
            assert((a + b)[j] == a[j]);
        } else if i >= a.len() {
            assert((a + b)[i] == b[i - a.len()]);
            assert((a + b)[j] == b[j - a.len()]);
        } else {
            assert((a + b)[i] == a[i]);
            assert((a + b)[j] == b[j - a.len()]);
        }
    }
}

/// The prefix and suffix of a sorted concatenation are separated.
pub proof fn lemma_sorted_add_rev(a: Seq<Entry>, b: Seq<Entry>)
    requires
        keys_sorted(a + b),
    ensures
        keys_sorted(a),
        keys_sorted(b),
        a.len() > 0 ==> keys_in(b, a.last().0 + 1, kmax()),
        b.len() > 0 ==> keys_in(a, kmin(), b[0].0 as int),
{
    assert(a =~= (a + b).subrange(0, a.len() as int));
    assert(b =~= (a + b).subrange(a.len() as int, (a + b).len() as int));
    lemma_sorted_sub(a + b, 0, a.len() as int);
    lemma_sorted_sub(a + b, a.len() as int, (a + b).len() as int);
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < b.len() implies a.last().0 + 1 <= (#[trigger] b[i]).0 < kmax() by {
            assert((a + b)[a.len() - 1] == a.last());
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
    if b.len() > 0 {
        assert forall|i: int| 0 <= i < a.len() implies kmin() <= (#[trigger] a[i]).0 < b[0].0 by {
            assert((a + b)[i] == a[i]);
            assert((a + b)[a.len() as int] == b[0]);
        }
    }
}

pub proof fn lemma_fit_add(a: Seq<Entry>, b: Seq<Entry>, sch: Seq<ColType>)
    requires
        entries_fit(a, sch),
        entries_fit(b, sch),
    ensures
        entries_fit(a + b, sch),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] row_fits((a + b)[i].1, sch) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

pub proof fn lemma_fit_sub(s: Seq<Entry>, a: int, b: int, sch: Seq<ColType>)
    requires
        entries_fit(s, sch),
        0 <= a <= b <= s.len(),
    ensures
        entries_fit(s.subrange(a, b), sch),
{
    assert forall|i: int| 0 <= i < b - a implies #[trigger] row_fits(s.subrange(a, b)[i].1, sch) by {
        assert(s.subrange(a, b)[i] == s[a + i]);
    }
}

pub proof fn lemma_ops_sorted_sub(o: Seq<OpV>, a: int, b: int)
    requires
        ops_sorted(o),
        0 <= a <= b <= o.len(),
    ensures
        ops_sorted(o.subrange(a, b)),
{
    assert forall|i: int, j: int|
        0 <= i < j < o.subrange(a, b).len() implies (#[trigger] o.subrange(a, b)[i]).0 < (
    #[trigger] o.subrange(a, b)[j]).0 by {
        assert(o.subrange(a, b)[i] == o[a + i]);
        assert(o.subrange(a, b)[j] == o[a + j]);
    }
}

pub proof fn lemma_ops_fit_sub(o: Seq<OpV>, a: int, b: int, sch: Seq<ColType>)
    requires
        ops_fit(o, sch),
        0 <= a <= b <= o.len(),
    ensures
        ops_fit(o.subrange(a, b), sch),
{
    assert forall|i: int| 0 <= i < b - a implies match (#[trigger] o.subrange(a, b)[i]).1 {
        Some(r) => row_fits(r, sch),
        None => true,
    } by {
        assert(o.subrange(a, b)[i] == o[a + i]);
    }
}

// ---------------------------------------------------------------------------
// apply_ops
// ---------------------------------------------------------------------------
/// apply_ops keeps keys inside any interval containing all base and op keys.
pub proof fn lemma_apply_keys_in(base: Seq<Entry>, ops: Seq<OpV>, lo: int, hi: int)
    requires
        keys_in(base, lo, hi),
        ops_keys_in(ops, lo, hi),
    ensures
        keys_in(apply_ops(base, ops), lo, hi),
    decreases base.len() + ops.len(),
{
    if ops.len() == 0 {
    } else if base.len() == 0 {
        lemma_apply_keys_in(base, ops.drop_first(), lo, hi);
        lemma_keys_in_add(op_entries(ops[0]), apply_ops(base, ops.drop_first()), lo, hi);
    } else if base[0].0 < ops[0].0 {
        lemma_apply_keys_in(base.drop_first(), ops, lo, hi);
        lemma_keys_in_add(seq![base[0]], apply_ops(base.drop_first(), ops), lo, hi);
    } else if ops[0].0 < base[0].0 {
        lemma_apply_keys_in(base, ops.drop_first(), lo, hi);
        lemma_keys_in_add(op_entries(ops[0]), apply_ops(base, ops.drop_first()), lo, hi);
    } else {
        lemma_apply_keys_in(base.drop_first(), ops.drop_first(), lo, hi);
        lemma_keys_in_add(op_entries(ops[0]), apply_ops(base.drop_first(), ops.drop_first()), lo, hi);
    }
}

proof fn lemma_sorted_cons(x: Seq<Entry>, rest: Seq<Entry>, k: i64)
    requires
        x.len() <= 1,
        x.len() == 1 ==> x[0].0 == k,
        keys_sorted(rest),
        keys_in(rest, k + 1, kmax()),
    ensures
        keys_sorted(x + rest),
{
    if x.len() == 0 {
        assert(x + rest =~= rest);
    } else {
        lemma_sorted_add(x, rest, k + 1);
    }
}

pub proof fn lemma_apply_sorted(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        keys_sorted(base),
        ops_sorted(ops),
    ensures
        keys_sorted(apply_ops(base, ops)),
    decreases base.len() + ops.len(),
{
    if ops.len() == 0 {
    } else if base.len() == 0 {
        let o2 = ops.drop_first();
        let k = ops[0].0;
        lemma_ops_sorted_sub(ops, 1, ops.len() as int);
        lemma_apply_sorted(base, o2);
        assert(ops_keys_in(o2, k + 1, kmax())) by {
            assert forall|i: int| 0 <= i < o2.len() implies k + 1 <= (#[trigger] o2[i]).0 < kmax() by {
                assert(o2[i] == ops[i + 1]);
            }
        }
        lemma_apply_keys_in(base, o2, k + 1, kmax());
        lemma_sorted_cons(op_entries(ops[0]), apply_ops(base, o2), k);
    } else {
        let b2 = base.drop_first();
        let o2 = ops.drop_first();
        lemma_ops_sorted_sub(ops, 1, ops.len() as int);
        lemma_sorted_sub(base, 1, base.len() as int);
        if base[0].0 < ops[0].0 {
            let k = base[0].0;
            lemma_apply_sorted(b2, ops);
            assert(keys_in(b2, k + 1, kmax())) by {
                assert forall|i: int| 0 <= i < b2.len() implies k + 1 <= (#[trigger] b2[i]).0 < kmax() by {
                    assert(b2[i] == base[i + 1]);
                }
            }
            assert(ops_keys_in(ops, k + 1, kmax())) by {
                assert forall|i: int| 0 <= i < ops.len() implies k + 1 <= (#[trigger] ops[i]).0 < kmax() by {
                    if i > 0 {
                        assert(ops[0].0 < ops[i].0);
                    }
                }
            }
            lemma_apply_keys_in(b2, ops, k + 1, kmax());
            lemma_sorted_cons(seq![base[0]], apply_ops(b2, ops), k);
        } else if ops[0].0 < base[0].0 {
            let k = ops[0].0;
            lemma_apply_sorted(base, o2);
            assert(keys_in(base, k + 1, kmax())) by {
                assert forall|i: int| 0 <= i < base.len() implies k + 1 <= (#[trigger] base[i]).0 < kmax() by {
                    if i > 0 {
                        assert(base[0].0 < base[i].0);
                    }
                }
            }
            assert(ops_keys_in(o2, k + 1, kmax())) by {
                assert forall|i: int| 0 <= i < o2.len() implies k + 1 <= (#[trigger] o2[i]).0 < kmax() by {
                    assert(o2[i] == ops[i + 1]);
                }
            }
            lemma_apply_keys_in(base, o2, k + 1, kmax());
            lemma_sorted_cons(op_entries(ops[0]), apply_ops(base, o2), k);
        } else {
            let k = ops[0].0;
            lemma_apply_sorted(b2, o2);
            assert(keys_in(b2, k + 1, kmax())) by {
                assert forall|i: int| 0 <= i < b2.len() implies k + 1 <= (#[trigger] b2[i]).0 < kmax() by {
                    assert(b2[i] == base[i + 1]);
                }
            }
            assert(ops_keys_in(o2, k + 1, kmax())) by {
                assert forall|i: int| 0 <= i < o2.len() implies k + 1 <= (#[trigger] o2[i]).0 < kmax() by {
                    assert(o2[i] == ops[i + 1]);
                }
            }
            lemma_apply_keys_in(b2, o2, k + 1, kmax());
            lemma_sorted_cons(op_entries(ops[0]), apply_ops(b2, o2), k);
        }
    }
}

pub proof fn lemma_apply_fit(base: Seq<Entry>, ops: Seq<OpV>, sch: Seq<ColType>)
    requires
        entries_fit(base, sch),
        ops_fit(ops, sch),
    ensures
        entries_fit(apply_ops(base, ops), sch),
    decreases base.len() + ops.len(),
{
    if ops.len() == 0 {
    } else {
        let b2 = base.drop_first();
        let o2 = ops.drop_first();
        lemma_ops_fit_sub(ops, 1, ops.len() as int, sch);
        assert(o2 =~= ops.subrange(1, ops.len() as int));
        assert(entries_fit(op_entries(ops[0]), sch)) by {
            assert(match ops[0].1 {
                Some(r) => row_fits(r, sch),
                None => true,
            });
        }
        if base.len() == 0 {
            lemma_apply_fit(base, o2, sch);
            lemma_fit_add(op_entries(ops[0]), apply_ops(base, o2), sch);
        } else {
            lemma_fit_sub(base, 1, base.len() as int, sch);
            assert(b2 =~= base.subrange(1, base.len() as int));
            if base[0].0 < ops[0].0 {
                lemma_apply_fit(b2, ops, sch);
                lemma_fit_add(seq![base[0]], apply_ops(b2, ops), sch);
            } else if ops[0].0 < base[0].0 {
                lemma_apply_fit(base, o2, sch);
                lemma_fit_add(op_entries(ops[0]), apply_ops(base, o2), sch);
            } else {
                lemma_apply_fit(b2, o2, sch);
                lemma_fit_add(op_entries(ops[0]), apply_ops(b2, o2), sch);
            }
        }
    }
}

/// One step of `apply_ops` when the first base entry comes first.
pub proof fn lemma_apply_step_base(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        base.len() > 0,
        ops.len() > 0 ==> base[0].0 < ops[0].0,
    ensures
        apply_ops(base, ops) == seq![base[0]] + apply_ops(base.drop_first(), ops),
{
    if ops.len() == 0 {
        assert(seq![base[0]] + base.drop_first() =~= base);
    }
}

/// One step of `apply_ops` when the first op comes first.
pub proof fn lemma_apply_step_op(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        ops.len() > 0,
        base.len() > 0 ==> ops[0].0 < base[0].0,
    ensures
        apply_ops(base, ops) == op_entries(ops[0]) + apply_ops(base, ops.drop_first()),
{
}

/// One step of `apply_ops` when the first op meets the first base key.
pub proof fn lemma_apply_step_eq(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        ops.len() > 0,
        base.len() > 0,
        ops[0].0 == base[0].0,
    ensures
        apply_ops(base, ops) == op_entries(ops[0]) + apply_ops(
            base.drop_first(),
            ops.drop_first(),
        ),
{
}

proof fn lemma_ops_keys_in_tail(o: Seq<OpV>, lo: int, hi: int)
    requires
        o.len() > 0,
        ops_keys_in(o, lo, hi),
    ensures
        ops_keys_in(o.drop_first(), lo, hi),
{
    assert forall|i: int| 0 <= i < o.drop_first().len() implies lo <= (
    #[trigger] o.drop_first()[i]).0 < hi by {
        assert(o.drop_first()[i] == o[i + 1]);
    }
}

proof fn lemma_keys_in_tail(s: Seq<Entry>, lo: int, hi: int)
    requires
        s.len() > 0,
        keys_in(s, lo, hi),
    ensures
        keys_in(s.drop_first(), lo, hi),
{
    assert forall|i: int| 0 <= i < s.drop_first().len() implies lo <= (
    #[trigger] s.drop_first()[i]).0 < hi by {
        assert(s.drop_first()[i] == s[i + 1]);
    }
}

/// `apply_ops` distributes over a key-partitioned concatenation.
pub proof fn lemma_apply_split(a: Seq<Entry>, b: Seq<Entry>, oa: Seq<OpV>, ob: Seq<OpV>, t: int)
    requires
        keys_in(a, kmin(), t),
        ops_keys_in(oa, kmin(), t),
        keys_in(b, t, kmax()),
        ops_keys_in(ob, t, kmax()),
    ensures
        apply_ops(a + b, oa + ob) == apply_ops(a, oa) + apply_ops(b, ob),
    decreases a.len() + oa.len(),
{
    let ab = a + b;
    let oo = oa + ob;
    if a.len() == 0 && oa.len() == 0 {
        assert(ab =~= b);
        assert(oo =~= ob);
        assert(apply_ops(a, oa) == a);
        assert(a + apply_ops(b, ob) =~= apply_ops(b, ob));
    } else if a.len() > 0 && (oa.len() == 0 || a[0].0 < oa[0].0) {
        let a2 = a.drop_first();
        assert(ab[0] == a[0]);
        assert(ab.drop_first() =~= a2 + b);
        assert(oo.len() > 0 ==> a[0].0 < oo[0].0) by {
            if oo.len() > 0 {
                if oa.len() > 0 {
                    assert(oo[0] == oa[0]);
                } else {
                    assert(oo[0] == ob[0]);
                    assert(a[0].0 < t);
                    assert(ob[0].0 >= t);
                }
            }
        }
        lemma_apply_step_base(ab, oo);
        lemma_apply_step_base(a, oa);
        lemma_keys_in_tail(a, kmin(), t);
        lemma_apply_split(a2, b, oa, ob, t);
        assert(seq![a[0]] + (apply_ops(a2, oa) + apply_ops(b, ob)) =~= (seq![a[0]] + apply_ops(
            a2,
            oa,
        )) + apply_ops(b, ob));
    } else if oa.len() > 0 && (a.len() == 0 || oa[0].0 < a[0].0) {
        let o2 = oa.drop_first();
        assert(oo[0] == oa[0]);
        assert(oo.drop_first() =~= o2 + ob);
        assert(ab.len() > 0 ==> oa[0].0 < ab[0].0) by {
            if ab.len() > 0 {
                if a.len() > 0 {
                    assert(ab[0] == a[0]);
                } else {
                    assert(ab[0] == b[0]);
                    assert(oa[0].0 < t);
                    assert(b[0].0 >= t);
                }
            }
        }
        lemma_apply_step_op(ab, oo);
        lemma_apply_step_op(a, oa);
        lemma_ops_keys_in_tail(oa, kmin(), t);
        lemma_apply_split(a, b, o2, ob, t);
        assert(op_entries(oa[0]) + (apply_ops(a, o2) + apply_ops(b, ob)) =~= (op_entries(oa[0])
            + apply_ops(a, o2)) + apply_ops(b, ob));
    } else {
        let a2 = a.drop_first();
        let o2 = oa.drop_first();
        assert(ab[0] == a[0]);
        assert(ab.drop_first() =~= a2 + b);
        assert(oo[0] == oa[0]);
        assert(oo.drop_first() =~= o2 + ob);
        lemma_apply_step_eq(ab, oo);
        lemma_apply_step_eq(a, oa);
        lemma_keys_in_tail(a, kmin(), t);
        lemma_ops_keys_in_tail(oa, kmin(), t);
        lemma_apply_split(a2, b, o2, ob, t);
        assert(op_entries(oa[0]) + (apply_ops(a2, o2) + apply_ops(b, ob)) =~= (op_entries(oa[0])
            + apply_ops(a2, o2)) + apply_ops(b, ob));
    }
}

/// A run of base entries below the next op key passes through unchanged.
pub proof fn lemma_apply_run(base: Seq<Entry>, ops: Seq<OpV>, k: int)
    requires
        0 <= k <= base.len(),
        ops.len() > 0,
        forall|i: int| 0 <= i < k ==> (#[trigger] base[i]).0 < ops[0].0,
    ensures
        apply_ops(base, ops) == base.subrange(0, k) + apply_ops(
            base.subrange(k, base.len() as int),
            ops,
        ),
    decreases k,
{
    if k == 0 {
        assert(base.subrange(0, base.len() as int) =~= base);
        assert(base.subrange(0, 0) + apply_ops(base, ops) =~= apply_ops(base, ops));
    } else {
        let b2 = base.drop_first();
        assert forall|i: int| 0 <= i < k - 1 implies (#[trigger] b2[i]).0 < ops[0].0 by {
            assert(b2[i] == base[i + 1]);
        }
        lemma_apply_run(b2, ops, k - 1);
        assert(b2.subrange(k - 1, b2.len() as int) =~= base.subrange(k, base.len() as int));
        assert(seq![base[0]] + b2.subrange(0, k - 1) =~= base.subrange(0, k));
        assert(apply_ops(base, ops) == seq![base[0]] + apply_ops(b2, ops));
        assert(apply_ops(base, ops) =~= base.subrange(0, k) + apply_ops(
            base.subrange(k, base.len() as int),
            ops,
        ));
    }
}

/// `apply_ops(empty, ops)` = the upserts of `ops`.
pub proof fn lemma_apply_empty_step(ops: Seq<OpV>)
    requires
        ops.len() > 0,
    ensures
        apply_ops(Seq::empty(), ops) == op_entries(ops[0]) + apply_ops(Seq::empty(), ops.drop_first()),
{
}

// ---------------------------------------------------------------------------
// lookup
// ---------------------------------------------------------------------------
pub proof fn lemma_lookup_none(s: Seq<Entry>, k: i64)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 != k,
    ensures
        lookup(s, k) == None::<Seq<Val>>,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s[0].0 != k);
        assert forall|i: int| 0 <= i < s.drop_first().len() implies (#[trigger] s.drop_first()[i]).0 != k by {
            assert(s.drop_first()[i] == s[i + 1]);
        }
        lemma_lookup_none(s.drop_first(), k);
    }
}

pub proof fn lemma_lookup_add(a: Seq<Entry>, b: Seq<Entry>, k: i64)
    ensures
        lookup(a + b, k) == (match lookup(a, k) {
            Some(v) => Some(v),
            None => lookup(b, k),
        }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_lookup_add(a.drop_first(), b, k);
    }
}

pub proof fn lemma_lookup_sorted(s: Seq<Entry>, i: int)
    requires
        keys_sorted(s),
        0 <= i < s.len(),
    ensures
        lookup(s, s[i].0) == Some(s[i].1),
    decreases i,
{
    if i > 0 {
        assert(s[0].0 < s[i].0);
        lemma_sorted_sub(s, 1, s.len() as int);
        assert(s.drop_first()[i - 1] == s[i]);
        lemma_lookup_sorted(s.drop_first(), i - 1);
    }
}

/// Lookup in the middle part of a key-partitioned concatenation.
pub proof fn lemma_lookup_mid(p: Seq<Entry>, c: Seq<Entry>, q: Seq<Entry>, k: i64)
    requires
        keys_in(p, kmin(), k as int),
        keys_in(q, k + 1, kmax()),
    ensures
        lookup(p + c + q, k) == lookup(c, k),
{
    lemma_lookup_none(p, k);
    lemma_lookup_none(q, k);
    lemma_lookup_add(p + c, q, k);
    lemma_lookup_add(p, c, k);
}

// ---------------------------------------------------------------------------
// entries_in_range
// ---------------------------------------------------------------------------
pub proof fn lemma_range_add(a: Seq<Entry>, b: Seq<Entry>, lo: i64, hi: i64)
    ensures
        entries_in_range(a + b, lo, hi) == entries_in_range(a, lo, hi) + entries_in_range(
            b,
            lo,
            hi,
        ),
{
    Seq::filter_distributes_over_add(a, b, |e: Entry| in_range(e, lo, hi));
}

pub proof fn lemma_range_none(s: Seq<Entry>, lo: i64, hi: i64)
    requires
        forall|i: int| 0 <= i < s.len() ==> !in_range(#[trigger] s[i], lo, hi),
    ensures
        entries_in_range(s, lo, hi) == Seq::<Entry>::empty(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !in_range(
            #[trigger] s.drop_last()[i],
            lo,
            hi,
        ) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_range_none(s.drop_last(), lo, hi);
        assert(!in_range(s[s.len() - 1], lo, hi));
    }
}

pub proof fn lemma_range_all(s: Seq<Entry>, lo: i64, hi: i64)
    requires
        forall|i: int| 0 <= i < s.len() ==> in_range(#[trigger] s[i], lo, hi),
    ensures
        entries_in_range(s, lo, hi) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.drop_last().len() implies in_range(
            #[trigger] s.drop_last()[i],
            lo,
            hi,
        ) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_range_all(s.drop_last(), lo, hi);
        assert(in_range(s[s.len() - 1], lo, hi));
        assert(s.drop_last().push(s.last()) =~= s);
    } else {
        assert(s =~= Seq::<Entry>::empty());
    }
}

/// Range restriction of a key-partitioned concatenation whose outer parts
/// are out of range.
pub proof fn lemma_range_mid(p: Seq<Entry>, c: Seq<Entry>, q: Seq<Entry>, lo: i64, hi: i64)
    requires
        keys_in(p, kmin(), lo as int),
        keys_in(q, hi + 1, kmax()),
    ensures
        entries_in_range(p + c + q, lo, hi) == entries_in_range(c, lo, hi),
{
    lemma_range_add(p + c, q, lo, hi);
    lemma_range_add(p, c, lo, hi);
    lemma_range_none(p, lo, hi);
    lemma_range_none(q, lo, hi);
    assert(Seq::<Entry>::empty() + entries_in_range(c, lo, hi) + Seq::<Entry>::empty()
        =~= entries_in_range(c, lo, hi));
}

/// Range restriction of a sorted sequence is a contiguous subrange.
pub proof fn lemma_range_sorted(s: Seq<Entry>, a: int, b: int, lo: i64, hi: i64)
    requires
        0 <= a <= b <= s.len(),
        forall|i: int| 0 <= i < a ==> (#[trigger] s[i]).0 < lo,
        forall|i: int| a <= i < b ==> in_range(#[trigger] s[i], lo, hi),
        forall|i: int| b <= i < s.len() ==> (#[trigger] s[i]).0 > hi,
    ensures
        entries_in_range(s, lo, hi) == s.subrange(a, b),
{
    let p = s.subrange(0, a);
    let c = s.subrange(a, b);
    let q = s.subrange(b, s.len() as int);
    assert(s =~= p + c + q);
    assert(keys_in(p, kmin(), lo as int)) by {
        assert forall|i: int| 0 <= i < p.len() implies kmin() <= (#[trigger] p[i]).0 < lo by {
            assert(p[i] == s[i]);
        }
    }
    assert(keys_in(q, hi + 1, kmax())) by {
        assert forall|i: int| 0 <= i < q.len() implies hi + 1 <= (#[trigger] q[i]).0 < kmax() by {
            assert(q[i] == s[b + i]);
        }
    }
    lemma_range_mid(p, c, q, lo, hi);
    assert forall|i: int| 0 <= i < c.len() implies in_range(#[trigger] c[i], lo, hi) by {
        assert(c[i] == s[a + i]);
    }
    lemma_range_all(c, lo, hi);
}

pub proof fn lemma_range_empty_when_inverted(s: Seq<Entry>, lo: i64, hi: i64)
    requires
        lo > hi,
    ensures
        entries_in_range(s, lo, hi) == Seq::<Entry>::empty(),
{
    lemma_range_none(s, lo, hi);
}

} // verus!
