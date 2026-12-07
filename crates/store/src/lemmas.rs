//! Pure spec-level lemmas about sorted entry sequences, `apply_ops`,
//! `lookup` and `entries_in_range`, plus the generic concatenation `cat`
//! used to give meaning to lists of tree nodes and leaf-building plans.
//!
//! Keys are byte strings ordered by `bytes_lt`. A bound pair `(lo, hi)` is
//! the half-open range `[lo, hi)` (`key_in`); `kmin()`, the empty string,
//! is before every key, and `kmax()`, `None`, is no upper bound. The key
//! just after `k` is `k.push(0)` (`lemma_lt_succ`).
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use clank_spec::*;
use vstd::prelude::*;

/// `k.push(0)` is the successor of `k`, as a broadcast lemma. It lives in
/// its own module because a module-level `broadcast use` must not cover the
/// lemma's own definition.
mod succ {
    // Used only by ghost code, which rustc builds erase.
    #[cfg(verus_keep_ghost)]
    use clank_spec::*;
    use vstd::prelude::*;

    verus! {

    /// A string is before `k.push(0)` exactly when it is not after `k`.
    pub broadcast proof fn lemma_lt_succ(k: Seq<u8>, x: Seq<u8>)
        ensures
            #[trigger] bytes_lt(x, k.push(0)) == !bytes_lt(k, x),
    {
        lemma_bytes_lt_succ(k, x);
    }

    } // verus!
}

#[cfg(verus_keep_ghost)]
pub use succ::lemma_lt_succ;

verus! {

broadcast use {group_bytes_lt, lemma_lt_succ};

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
pub open spec fn keys_in(s: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> key_in((#[trigger] s[i]).0, lo, hi)
}

/// Every key of `o` lies in `[lo, hi)`.
pub open spec fn ops_keys_in(o: Seq<OpV>, lo: Seq<u8>, hi: Option<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < o.len() ==> key_in((#[trigger] o[i]).0, lo, hi)
}

/// Every key of `s` is at or above the exclusive bound `hi` (with `hi`
/// `None`, `s` is empty).
pub open spec fn keys_from(s: Seq<Entry>, hi: Option<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !below((#[trigger] s[i]).0, hi)
}

/// The lower bound before every key.
pub open spec fn kmin() -> Seq<u8> {
    Seq::empty()
}

/// No upper bound.
pub open spec fn kmax() -> Option<Seq<u8>> {
    None
}

/// The exclusive upper bound `a` is at or below `b`: whatever is below `a`
/// is below `b`.
pub open spec fn hi_le(a: Option<Seq<u8>>, b: Option<Seq<u8>>) -> bool {
    match b {
        None => true,
        Some(y) => match a {
            Some(x) => !bytes_lt(y, x),
            None => false,
        },
    }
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
pub proof fn lemma_cat_keys_in<A>(
    s: Seq<A>,
    f: spec_fn(A) -> Seq<Entry>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
)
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
pub proof fn lemma_keys_in_add(a: Seq<Entry>, b: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
    ensures
        keys_in(a + b, lo, hi) <==> (keys_in(a, lo, hi) && keys_in(b, lo, hi)),
{
    if keys_in(a + b, lo, hi) {
        assert forall|i: int| 0 <= i < a.len() implies key_in((#[trigger] a[i]).0, lo, hi) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies key_in((#[trigger] b[i]).0, lo, hi) by {
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
    if keys_in(a, lo, hi) && keys_in(b, lo, hi) {
        assert forall|i: int| 0 <= i < (a + b).len() implies key_in(
            (#[trigger] (a + b)[i]).0,
            lo,
            hi,
        ) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// A key in `[lo, hi)` is in any range around it.
pub proof fn lemma_key_in_weaken(
    k: Seq<u8>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
    lo2: Seq<u8>,
    hi2: Option<Seq<u8>>,
)
    requires
        key_in(k, lo, hi),
        !bytes_lt(lo, lo2),
        hi_le(hi, hi2),
    ensures
        key_in(k, lo2, hi2),
{
    match hi2 {
        Some(y) => {
            let x = hi->Some_0;
            assert(bytes_lt(k, x));
            if x != y {
                assert(bytes_lt(x, y));
            }
        },
        None => {},
    }
}

pub proof fn lemma_keys_in_weaken(
    s: Seq<Entry>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
    lo2: Seq<u8>,
    hi2: Option<Seq<u8>>,
)
    requires
        keys_in(s, lo, hi),
        !bytes_lt(lo, lo2),
        hi_le(hi, hi2),
    ensures
        keys_in(s, lo2, hi2),
{
    assert forall|i: int| 0 <= i < s.len() implies key_in((#[trigger] s[i]).0, lo2, hi2) by {
        lemma_key_in_weaken(s[i].0, lo, hi, lo2, hi2);
    }
}

/// A sorted sequence lies between its first and last key.
pub proof fn lemma_sorted_keys_in(s: Seq<Entry>)
    requires
        keys_sorted(s),
        s.len() > 0,
    ensures
        keys_in(s, s[0].0, Some(s.last().0.push(0))),
{
    assert forall|i: int| 0 <= i < s.len() implies key_in(
        (#[trigger] s[i]).0,
        s[0].0,
        Some(s.last().0.push(0)),
    ) by {
        if i > 0 {
            assert(bytes_lt(s[0].0, s[i].0));
        }
        if i < s.len() - 1 {
            assert(bytes_lt(s[i].0, s[s.len() - 1].0));
        }
        assert(bytes_lt(s[i].0, s.last().0.push(0)) == !bytes_lt(s.last().0, s[i].0));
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
        0 <= i < j < s.subrange(a, b).len() implies bytes_lt(
        (#[trigger] s.subrange(a, b)[i]).0,
        (#[trigger] s.subrange(a, b)[j]).0,
    ) by {
        assert(s.subrange(a, b)[i] == s[a + i]);
        assert(s.subrange(a, b)[j] == s[a + j]);
    }
}

pub proof fn lemma_sorted_add(a: Seq<Entry>, b: Seq<Entry>, t: Seq<u8>)
    requires
        keys_sorted(a),
        keys_sorted(b),
        keys_in(a, kmin(), Some(t)),
        keys_in(b, t, kmax()),
    ensures
        keys_sorted(a + b),
{
    assert forall|i: int, j: int|
        0 <= i < j < (a + b).len() implies bytes_lt(
        (#[trigger] (a + b)[i]).0,
        (#[trigger] (a + b)[j]).0,
    ) by {
        if j < a.len() {
            assert((a + b)[i] == a[i]);
            assert((a + b)[j] == a[j]);
        } else if i >= a.len() {
            assert((a + b)[i] == b[i - a.len()]);
            assert((a + b)[j] == b[j - a.len()]);
        } else {
            assert((a + b)[i] == a[i]);
            assert((a + b)[j] == b[j - a.len()]);
            assert(key_in(a[i].0, kmin(), Some(t)));
            assert(key_in(b[j - a.len()].0, t, kmax()));
            assert(bytes_lt(a[i].0, t));
            assert(!bytes_lt(b[j - a.len()].0, t));
            if b[j - a.len()].0 != t {
                assert(bytes_lt(t, b[j - a.len()].0));
            }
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
        a.len() > 0 ==> keys_in(b, a.last().0.push(0), kmax()),
        b.len() > 0 ==> keys_in(a, kmin(), Some(b[0].0)),
{
    assert(a =~= (a + b).subrange(0, a.len() as int));
    assert(b =~= (a + b).subrange(a.len() as int, (a + b).len() as int));
    lemma_sorted_sub(a + b, 0, a.len() as int);
    lemma_sorted_sub(a + b, a.len() as int, (a + b).len() as int);
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < b.len() implies key_in(
            (#[trigger] b[i]).0,
            a.last().0.push(0),
            kmax(),
        ) by {
            assert((a + b)[a.len() - 1] == a.last());
            assert((a + b)[a.len() + i] == b[i]);
            assert(bytes_lt(a.last().0, b[i].0));
            assert(bytes_lt(b[i].0, a.last().0.push(0)) == !bytes_lt(a.last().0, b[i].0));
        }
    }
    if b.len() > 0 {
        assert forall|i: int| 0 <= i < a.len() implies key_in(
            (#[trigger] a[i]).0,
            kmin(),
            Some(b[0].0),
        ) by {
            assert((a + b)[i] == a[i]);
            assert((a + b)[a.len() as int] == b[0]);
            assert(bytes_lt(a[i].0, b[0].0));
            assert(!bytes_lt(a[i].0, kmin()));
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
        0 <= i < j < o.subrange(a, b).len() implies bytes_lt(
        (#[trigger] o.subrange(a, b)[i]).0,
        (#[trigger] o.subrange(a, b)[j]).0,
    ) by {
        assert(o.subrange(a, b)[i] == o[a + i]);
        assert(o.subrange(a, b)[j] == o[a + j]);
    }
}

// ---------------------------------------------------------------------------
// apply_ops
// ---------------------------------------------------------------------------
/// apply_ops keeps keys inside any range containing all base and op keys.
pub proof fn lemma_apply_keys_in(base: Seq<Entry>, ops: Seq<OpV>, lo: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        keys_in(base, lo, hi),
        ops_keys_in(ops, lo, hi),
    ensures
        keys_in(apply_ops(base, ops), lo, hi),
    decreases base.len() + ops.len(),
{
    if ops.len() == 0 {
    } else if base.len() == 0 {
        lemma_ops_keys_in_tail(ops, lo, hi);
        lemma_apply_keys_in(base, ops.drop_first(), lo, hi);
        lemma_keys_in_add(op_entries(ops[0]), apply_ops(base, ops.drop_first()), lo, hi);
    } else if bytes_lt(base[0].0, ops[0].0) {
        lemma_keys_in_tail(base, lo, hi);
        lemma_apply_keys_in(base.drop_first(), ops, lo, hi);
        lemma_keys_in_add(seq![base[0]], apply_ops(base.drop_first(), ops), lo, hi);
    } else if bytes_lt(ops[0].0, base[0].0) {
        lemma_ops_keys_in_tail(ops, lo, hi);
        lemma_apply_keys_in(base, ops.drop_first(), lo, hi);
        lemma_keys_in_add(op_entries(ops[0]), apply_ops(base, ops.drop_first()), lo, hi);
    } else {
        lemma_keys_in_tail(base, lo, hi);
        lemma_ops_keys_in_tail(ops, lo, hi);
        lemma_apply_keys_in(base.drop_first(), ops.drop_first(), lo, hi);
        lemma_keys_in_add(op_entries(ops[0]), apply_ops(base.drop_first(), ops.drop_first()), lo, hi);
    }
}

proof fn lemma_sorted_cons(x: Seq<Entry>, rest: Seq<Entry>, k: Seq<u8>)
    requires
        x.len() <= 1,
        x.len() == 1 ==> x[0].0 == k,
        keys_sorted(rest),
        keys_in(rest, k.push(0), kmax()),
    ensures
        keys_sorted(x + rest),
{
    if x.len() == 0 {
        assert(x + rest =~= rest);
    } else {
        assert(bytes_lt(k, k.push(0)) == !bytes_lt(k, k));
        assert(key_in(x[0].0, kmin(), Some(k.push(0))));
        lemma_sorted_add(x, rest, k.push(0));
    }
}

/// Every op of a sorted batch after the first is after the first.
proof fn lemma_ops_after_first(ops: Seq<OpV>)
    requires
        ops_sorted(ops),
        ops.len() > 0,
    ensures
        ops_keys_in(ops.drop_first(), ops[0].0.push(0), kmax()),
{
    let o2 = ops.drop_first();
    let k = ops[0].0;
    assert forall|i: int| 0 <= i < o2.len() implies key_in((#[trigger] o2[i]).0, k.push(0), kmax()) by {
        assert(o2[i] == ops[i + 1]);
        assert(bytes_lt(k, ops[i + 1].0));
        assert(bytes_lt(o2[i].0, k.push(0)) == !bytes_lt(k, o2[i].0));
    }
}

/// Every entry of a sorted sequence after the first is after the first.
proof fn lemma_entries_after_first(s: Seq<Entry>)
    requires
        keys_sorted(s),
        s.len() > 0,
    ensures
        keys_in(s.drop_first(), s[0].0.push(0), kmax()),
{
    let s2 = s.drop_first();
    let k = s[0].0;
    assert forall|i: int| 0 <= i < s2.len() implies key_in((#[trigger] s2[i]).0, k.push(0), kmax()) by {
        assert(s2[i] == s[i + 1]);
        assert(bytes_lt(k, s[i + 1].0));
        assert(bytes_lt(s2[i].0, k.push(0)) == !bytes_lt(k, s2[i].0));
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
        assert(ops.subrange(1, ops.len() as int) =~= o2);
        lemma_apply_sorted(base, o2);
        lemma_ops_after_first(ops);
        lemma_apply_keys_in(base, o2, k.push(0), kmax());
        lemma_sorted_cons(op_entries(ops[0]), apply_ops(base, o2), k);
    } else {
        let b2 = base.drop_first();
        let o2 = ops.drop_first();
        lemma_ops_sorted_sub(ops, 1, ops.len() as int);
        lemma_sorted_sub(base, 1, base.len() as int);
        assert(ops.subrange(1, ops.len() as int) =~= o2);
        assert(base.subrange(1, base.len() as int) =~= b2);
        lemma_ops_after_first(ops);
        lemma_entries_after_first(base);
        if bytes_lt(base[0].0, ops[0].0) {
            let k = base[0].0;
            lemma_apply_sorted(b2, ops);
            assert(ops_keys_in(ops, k.push(0), kmax())) by {
                assert forall|i: int| 0 <= i < ops.len() implies key_in(
                    (#[trigger] ops[i]).0,
                    k.push(0),
                    kmax(),
                ) by {
                    if i > 0 {
                        assert(bytes_lt(ops[0].0, ops[i].0));
                    }
                    assert(bytes_lt(ops[i].0, k.push(0)) == !bytes_lt(k, ops[i].0));
                }
            }
            lemma_apply_keys_in(b2, ops, k.push(0), kmax());
            lemma_sorted_cons(seq![base[0]], apply_ops(b2, ops), k);
        } else if bytes_lt(ops[0].0, base[0].0) {
            let k = ops[0].0;
            lemma_apply_sorted(base, o2);
            assert(keys_in(base, k.push(0), kmax())) by {
                assert forall|i: int| 0 <= i < base.len() implies key_in(
                    (#[trigger] base[i]).0,
                    k.push(0),
                    kmax(),
                ) by {
                    if i > 0 {
                        assert(bytes_lt(base[0].0, base[i].0));
                    }
                    assert(bytes_lt(base[i].0, k.push(0)) == !bytes_lt(k, base[i].0));
                }
            }
            lemma_apply_keys_in(base, o2, k.push(0), kmax());
            lemma_sorted_cons(op_entries(ops[0]), apply_ops(base, o2), k);
        } else {
            let k = ops[0].0;
            assert(base[0].0 == k);
            lemma_apply_sorted(b2, o2);
            lemma_apply_keys_in(b2, o2, k.push(0), kmax());
            lemma_sorted_cons(op_entries(ops[0]), apply_ops(b2, o2), k);
        }
    }
}

/// One step of `apply_ops` when the first base entry comes first.
pub proof fn lemma_apply_step_base(base: Seq<Entry>, ops: Seq<OpV>)
    requires
        base.len() > 0,
        ops.len() > 0 ==> bytes_lt(base[0].0, ops[0].0),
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
        base.len() > 0 ==> bytes_lt(ops[0].0, base[0].0),
    ensures
        apply_ops(base, ops) == op_entries(ops[0]) + apply_ops(base, ops.drop_first()),
{
    if base.len() > 0 {
        assert(!bytes_lt(base[0].0, ops[0].0));
    }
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
    assert(!bytes_lt(base[0].0, ops[0].0));
}

proof fn lemma_ops_keys_in_tail(o: Seq<OpV>, lo: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        o.len() > 0,
        ops_keys_in(o, lo, hi),
    ensures
        ops_keys_in(o.drop_first(), lo, hi),
{
    assert forall|i: int| 0 <= i < o.drop_first().len() implies key_in(
        (#[trigger] o.drop_first()[i]).0,
        lo,
        hi,
    ) by {
        assert(o.drop_first()[i] == o[i + 1]);
    }
}

proof fn lemma_keys_in_tail(s: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        s.len() > 0,
        keys_in(s, lo, hi),
    ensures
        keys_in(s.drop_first(), lo, hi),
{
    assert forall|i: int| 0 <= i < s.drop_first().len() implies key_in(
        (#[trigger] s.drop_first()[i]).0,
        lo,
        hi,
    ) by {
        assert(s.drop_first()[i] == s[i + 1]);
    }
}

/// `apply_ops` distributes over a key-partitioned concatenation.
pub proof fn lemma_apply_split(
    a: Seq<Entry>,
    b: Seq<Entry>,
    oa: Seq<OpV>,
    ob: Seq<OpV>,
    t: Seq<u8>,
)
    requires
        keys_in(a, kmin(), Some(t)),
        ops_keys_in(oa, kmin(), Some(t)),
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
    } else if a.len() > 0 && (oa.len() == 0 || bytes_lt(a[0].0, oa[0].0)) {
        let a2 = a.drop_first();
        assert(ab[0] == a[0]);
        assert(ab.drop_first() =~= a2 + b);
        assert(oo.len() > 0 ==> bytes_lt(a[0].0, oo[0].0)) by {
            if oo.len() > 0 {
                if oa.len() > 0 {
                    assert(oo[0] == oa[0]);
                } else {
                    assert(oo[0] == ob[0]);
                    assert(key_in(a[0].0, kmin(), Some(t)));
                    assert(key_in(ob[0].0, t, kmax()));
                    assert(bytes_lt(a[0].0, t));
                    assert(!bytes_lt(ob[0].0, t));
                }
            }
        }
        lemma_apply_step_base(ab, oo);
        lemma_apply_step_base(a, oa);
        lemma_keys_in_tail(a, kmin(), Some(t));
        lemma_apply_split(a2, b, oa, ob, t);
        assert(seq![a[0]] + (apply_ops(a2, oa) + apply_ops(b, ob)) =~= (seq![a[0]] + apply_ops(
            a2,
            oa,
        )) + apply_ops(b, ob));
    } else if oa.len() > 0 && (a.len() == 0 || bytes_lt(oa[0].0, a[0].0)) {
        let o2 = oa.drop_first();
        assert(oo[0] == oa[0]);
        assert(oo.drop_first() =~= o2 + ob);
        assert(ab.len() > 0 ==> bytes_lt(oa[0].0, ab[0].0)) by {
            if ab.len() > 0 {
                if a.len() > 0 {
                    assert(ab[0] == a[0]);
                } else {
                    assert(ab[0] == b[0]);
                    assert(key_in(oa[0].0, kmin(), Some(t)));
                    assert(key_in(b[0].0, t, kmax()));
                    assert(bytes_lt(oa[0].0, t));
                    assert(!bytes_lt(b[0].0, t));
                }
            }
        }
        lemma_apply_step_op(ab, oo);
        lemma_apply_step_op(a, oa);
        lemma_ops_keys_in_tail(oa, kmin(), Some(t));
        lemma_apply_split(a, b, o2, ob, t);
        assert(op_entries(oa[0]) + (apply_ops(a, o2) + apply_ops(b, ob)) =~= (op_entries(oa[0])
            + apply_ops(a, o2)) + apply_ops(b, ob));
    } else {
        let a2 = a.drop_first();
        let o2 = oa.drop_first();
        assert(a[0].0 == oa[0].0);
        assert(ab[0] == a[0]);
        assert(ab.drop_first() =~= a2 + b);
        assert(oo[0] == oa[0]);
        assert(oo.drop_first() =~= o2 + ob);
        lemma_apply_step_eq(ab, oo);
        lemma_apply_step_eq(a, oa);
        lemma_keys_in_tail(a, kmin(), Some(t));
        lemma_ops_keys_in_tail(oa, kmin(), Some(t));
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
        forall|i: int| 0 <= i < k ==> bytes_lt((#[trigger] base[i]).0, ops[0].0),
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
        assert forall|i: int| 0 <= i < k - 1 implies bytes_lt((#[trigger] b2[i]).0, ops[0].0) by {
            assert(b2[i] == base[i + 1]);
        }
        lemma_apply_run(b2, ops, k - 1);
        assert(b2.subrange(k - 1, b2.len() as int) =~= base.subrange(k, base.len() as int));
        assert(seq![base[0]] + b2.subrange(0, k - 1) =~= base.subrange(0, k));
        assert(bytes_lt(base[0].0, ops[0].0));
        assert(apply_ops(base, ops) == seq![base[0]] + apply_ops(b2, ops));
        assert(apply_ops(base, ops) =~= base.subrange(0, k) + apply_ops(
            base.subrange(k, base.len() as int),
            ops,
        ));
    }
}

// ---------------------------------------------------------------------------
// lookup
// ---------------------------------------------------------------------------
pub proof fn lemma_lookup_none(s: Seq<Entry>, k: Seq<u8>)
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

pub proof fn lemma_lookup_add(a: Seq<Entry>, b: Seq<Entry>, k: Seq<u8>)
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
        assert(bytes_lt(s[0].0, s[i].0));
        lemma_sorted_sub(s, 1, s.len() as int);
        assert(s.subrange(1, s.len() as int) =~= s.drop_first());
        assert(s.drop_first()[i - 1] == s[i]);
        lemma_lookup_sorted(s.drop_first(), i - 1);
    }
}

/// Lookup in the middle part of a key-partitioned concatenation.
pub proof fn lemma_lookup_mid(p: Seq<Entry>, c: Seq<Entry>, q: Seq<Entry>, k: Seq<u8>)
    requires
        keys_in(p, kmin(), Some(k)),
        keys_in(q, k.push(0), kmax()),
    ensures
        lookup(p + c + q, k) == lookup(c, k),
{
    assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]).0 != k by {
        assert(key_in(p[i].0, kmin(), Some(k)));
    }
    assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 != k by {
        assert(key_in(q[i].0, k.push(0), kmax()));
        assert(bytes_lt(q[i].0, k.push(0)) == !bytes_lt(k, q[i].0));
    }
    lemma_lookup_none(p, k);
    lemma_lookup_none(q, k);
    lemma_lookup_add(p + c, q, k);
    lemma_lookup_add(p, c, k);
}

// ---------------------------------------------------------------------------
// entries_in_range
// ---------------------------------------------------------------------------
pub proof fn lemma_range_add(a: Seq<Entry>, b: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
    ensures
        entries_in_range(a + b, lo, hi) == entries_in_range(a, lo, hi) + entries_in_range(
            b,
            lo,
            hi,
        ),
{
    Seq::filter_distributes_over_add(a, b, |e: Entry| in_range(e, lo, hi));
}

pub proof fn lemma_range_none(s: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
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

pub proof fn lemma_range_all(s: Seq<Entry>, lo: Seq<u8>, hi: Option<Seq<u8>>)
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
pub proof fn lemma_range_mid(
    p: Seq<Entry>,
    c: Seq<Entry>,
    q: Seq<Entry>,
    lo: Seq<u8>,
    hi: Option<Seq<u8>>,
)
    requires
        keys_in(p, kmin(), Some(lo)),
        keys_from(q, hi),
    ensures
        entries_in_range(p + c + q, lo, hi) == entries_in_range(c, lo, hi),
{
    assert forall|i: int| 0 <= i < p.len() implies !in_range(#[trigger] p[i], lo, hi) by {
        assert(key_in(p[i].0, kmin(), Some(lo)));
    }
    assert forall|i: int| 0 <= i < q.len() implies !in_range(#[trigger] q[i], lo, hi) by {
        assert(!below(q[i].0, hi));
    }
    lemma_range_add(p + c, q, lo, hi);
    lemma_range_add(p, c, lo, hi);
    lemma_range_none(p, lo, hi);
    lemma_range_none(q, lo, hi);
    assert(Seq::<Entry>::empty() + entries_in_range(c, lo, hi) + Seq::<Entry>::empty()
        =~= entries_in_range(c, lo, hi));
}

/// Range restriction of a sorted sequence is a contiguous subrange.
pub proof fn lemma_range_sorted(s: Seq<Entry>, a: int, b: int, lo: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        0 <= a <= b <= s.len(),
        forall|i: int| 0 <= i < a ==> bytes_lt((#[trigger] s[i]).0, lo),
        forall|i: int| a <= i < b ==> in_range(#[trigger] s[i], lo, hi),
        forall|i: int| b <= i < s.len() ==> !below((#[trigger] s[i]).0, hi),
    ensures
        entries_in_range(s, lo, hi) == s.subrange(a, b),
{
    let p = s.subrange(0, a);
    let c = s.subrange(a, b);
    let q = s.subrange(b, s.len() as int);
    assert(s =~= p + c + q);
    assert(keys_in(p, kmin(), Some(lo))) by {
        assert forall|i: int| 0 <= i < p.len() implies key_in((#[trigger] p[i]).0, kmin(), Some(lo)) by {
            assert(p[i] == s[i]);
            assert(!bytes_lt(p[i].0, kmin()));
        }
    }
    assert(keys_from(q, hi)) by {
        assert forall|i: int| 0 <= i < q.len() implies !below((#[trigger] q[i]).0, hi) by {
            assert(q[i] == s[b + i]);
        }
    }
    lemma_range_mid(p, c, q, lo, hi);
    assert forall|i: int| 0 <= i < c.len() implies in_range(#[trigger] c[i], lo, hi) by {
        assert(c[i] == s[a + i]);
    }
    lemma_range_all(c, lo, hi);
}

} // verus!
