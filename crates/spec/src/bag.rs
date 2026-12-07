//! Bags: sequences compared as multisets. The good rows of a relation are
//! a bag (`plan::same`), so a rewrite or an executor may produce them in
//! any order. These lemmas say which sequence operations keep bags equal.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::*;

verus! {

/// The same elements, as many times each.
pub open spec fn bag_eq<A>(a: Seq<A>, b: Seq<A>) -> bool {
    a.to_multiset() == b.to_multiset()
}

pub proof fn lemma_bag_refl<A>(a: Seq<A>)
    ensures
        bag_eq(a, a),
{
}

pub proof fn lemma_bag_sym<A>(a: Seq<A>, b: Seq<A>)
    ensures
        bag_eq(a, b) ==> bag_eq(b, a),
{
}

pub proof fn lemma_bag_trans<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    ensures
        bag_eq(a, b) && bag_eq(b, c) ==> bag_eq(a, c),
{
}

/// An element of a filter is one of the sequence that the predicate keeps.
pub proof fn lemma_filter_contains<A>(s: Seq<A>, f: spec_fn(A) -> bool, x: A)
    ensures
        s.filter(f).contains(x) <==> f(x) && s.contains(x),
{
    broadcast use group_to_multiset_ensures;

    lemma_filter_count(s, f, x);
    to_multiset_contains(s, x);
    to_multiset_contains(s.filter(f), x);
}

/// Equal bags have the same elements and the same length.
pub proof fn lemma_bag_contains<A>(a: Seq<A>, b: Seq<A>)
    requires
        bag_eq(a, b),
    ensures
        forall|x: A| a.contains(x) <==> b.contains(x),
        a.len() == b.len(),
{
    broadcast use group_to_multiset_ensures;

    assert forall|x: A| a.contains(x) <==> b.contains(x) by {
        to_multiset_contains(a, x);
        to_multiset_contains(b, x);
    }
    to_multiset_len(a);
    to_multiset_len(b);
}

/// The bag of a concatenation.
pub proof fn lemma_bag_add<A>(a: Seq<A>, b: Seq<A>)
    ensures
        (a + b).to_multiset() == a.to_multiset().add(b.to_multiset()),
{
    lemma_multiset_commutative(a, b);
}

/// Concatenation of equal bags.
pub proof fn lemma_bag_add_cong<A>(a1: Seq<A>, a2: Seq<A>, b1: Seq<A>, b2: Seq<A>)
    requires
        bag_eq(a1, a2),
        bag_eq(b1, b2),
    ensures
        bag_eq(a1 + b1, a2 + b2),
{
    lemma_multiset_commutative(a1, b1);
    lemma_multiset_commutative(a2, b2);
}

/// Concatenation commutes, as bags.
pub proof fn lemma_bag_add_comm<A>(a: Seq<A>, b: Seq<A>)
    ensures
        bag_eq(a + b, b + a),
{
    lemma_seq_union_to_multiset_commutative(a, b);
}

/// The count of `x` in a filtered sequence.
pub proof fn lemma_filter_count<A>(s: Seq<A>, f: spec_fn(A) -> bool, x: A)
    ensures
        s.filter(f).to_multiset().count(x) == if f(x) {
            s.to_multiset().count(x)
        } else {
            0
        },
    decreases s.len(),
{
    broadcast use group_to_multiset_ensures;

    if s.len() == 0 {
        reveal(Seq::filter);
        assert(s.filter(f).len() == 0);
    } else {
        let t = s.drop_last();
        let y = s.last();
        lemma_filter_count(t, f, x);
        assert(t.push(y) =~= s);
        t.lemma_filter_push(y, f);
    }
}

pub proof fn lemma_bag_filter<A>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> bool)
    requires
        bag_eq(a, b),
    ensures
        bag_eq(a.filter(f), b.filter(f)),
{
    assert forall|x: A| a.filter(f).to_multiset().count(x) == b.filter(f).to_multiset().count(x) by {
        lemma_filter_count(a, f, x);
        lemma_filter_count(b, f, x);
    }
    assert(a.filter(f).to_multiset() =~= b.filter(f).to_multiset());
}

/// Where the last element of `a` is in `b`, for equal bags; the rest are
/// equal bags.
pub proof fn bag_find<A>(a: Seq<A>, b: Seq<A>) -> (j: int)
    requires
        bag_eq(a, b),
        a.len() > 0,
    ensures
        0 <= j < b.len(),
        b[j] == a.last(),
        bag_eq(a.drop_last(), b.remove(j)),
{
    broadcast use group_to_multiset_ensures;

    let x = a.last();
    assert(a.drop_last().push(x) =~= a);
    assert(a.contains(x)) by {
        assert(a[a.len() - 1] == x);
    }
    to_multiset_contains(a, x);
    to_multiset_contains(b, x);
    let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
    to_multiset_remove(b, j);
    assert(a.drop_last().to_multiset() =~= b.remove(j).to_multiset());
    j
}

/// `s` is `s` without its element at `j`, with that element put back.
pub proof fn lemma_remove_insert<A>(s: Seq<A>, j: int)
    requires
        0 <= j < s.len(),
    ensures
        s.remove(j).insert(j, s[j]) == s,
        s =~= s.subrange(0, j) + seq![s[j]] + s.subrange(j + 1, s.len() as int),
        s.remove(j) =~= s.subrange(0, j) + s.subrange(j + 1, s.len() as int),
{
    assert(s.remove(j).insert(j, s[j]) =~= s);
}

pub proof fn lemma_bag_map<A, B>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> B)
    requires
        bag_eq(a, b),
    ensures
        bag_eq(a.map_values(f), b.map_values(f)),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures;

    if a.len() == 0 {
        lemma_bag_contains(a, b);
        assert(a.map_values(f) =~= b.map_values(f));
    } else {
        let j = bag_find(a, b);
        let x = a.last();
        lemma_bag_map(a.drop_last(), b.remove(j), f);
        assert(a.map_values(f) =~= a.drop_last().map_values(f).push(f(x)));
        let bm = b.map_values(f);
        assert(b.remove(j).map_values(f) =~= bm.remove(j));
        lemma_remove_insert(bm, j);
        to_multiset_insert(bm.remove(j), j, bm[j]);
    }
}

/// flat_map over a concatenation.
pub proof fn lemma_flat_map_add<A, B>(s: Seq<A>, t: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures
        (s + t).flat_map(f) == s.flat_map(f) + t.flat_map(f),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
        assert(t.flat_map(f) =~= Seq::<B>::empty());
        assert(s.flat_map(f) + t.flat_map(f) =~= s.flat_map(f));
    } else {
        let t0 = t.drop_last();
        let y = t.last();
        lemma_flat_map_add(s, t0, f);
        assert(t =~= t0.push(y));
        assert(s + t =~= (s + t0).push(y));
        (s + t0).lemma_flat_map_push(f, y);
        t0.lemma_flat_map_push(f, y);
        assert((s + t).flat_map(f) =~= s.flat_map(f) + t.flat_map(f));
    }
}

/// flat_map of a sequence of one.
pub proof fn lemma_flat_map_one<A, B>(x: A, f: spec_fn(A) -> Seq<B>)
    ensures
        seq![x].flat_map(f) == f(x),
{
    seq![x].lemma_flat_map_singleton(f);
}

/// flat_map of a sequence with an element pushed.
pub proof fn lemma_flat_map_push<A, B>(s: Seq<A>, x: A, f: spec_fn(A) -> Seq<B>)
    ensures
        s.push(x).flat_map(f) == s.flat_map(f) + f(x),
{
    s.lemma_flat_map_push(f, x);
}

pub proof fn lemma_flat_map_empty<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>)
    requires
        s.len() == 0,
    ensures
        s.flat_map(f) == Seq::<B>::empty(),
{
    assert(s.flat_map(f) =~= Seq::<B>::empty());
}

pub proof fn lemma_bag_flat_map<A, B>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> Seq<B>)
    requires
        bag_eq(a, b),
    ensures
        bag_eq(a.flat_map(f), b.flat_map(f)),
    decreases a.len(),
{
    if a.len() == 0 {
        lemma_bag_contains(a, b);
        lemma_flat_map_empty(a, f);
        lemma_flat_map_empty(b, f);
    } else {
        let j = bag_find(a, b);
        let x = a.last();
        let n = b.len() as int;
        lemma_bag_flat_map(a.drop_last(), b.remove(j), f);
        assert(a =~= a.drop_last().push(x));
        lemma_flat_map_push(a.drop_last(), x, f);
        lemma_bag_add(a.drop_last().flat_map(f), f(x));
        lemma_remove_insert(b, j);
        let (b0, b1) = (b.subrange(0, j), b.subrange(j + 1, n));
        lemma_flat_map_add(b0 + seq![x], b1, f);
        lemma_flat_map_add(b0, seq![x], f);
        lemma_flat_map_one(x, f);
        lemma_flat_map_add(b0, b1, f);
        lemma_bag_add(b0.flat_map(f) + f(x), b1.flat_map(f));
        lemma_bag_add(b0.flat_map(f), f(x));
        lemma_bag_add(b0.flat_map(f), b1.flat_map(f));
        lemma_bag_add(b0.flat_map(f) + b1.flat_map(f), f(x));
        assert(b.flat_map(f).to_multiset() =~= (b0.flat_map(f) + b1.flat_map(f)
            + f(x)).to_multiset());
    }
}

/// flat_map with functions that give equal bags on each element.
pub proof fn lemma_flat_map_pointwise<A, B>(
    s: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int| 0 <= i < s.len() ==> bag_eq(#[trigger] f(s[i]), g(s[i])),
    ensures
        bag_eq(s.flat_map(f), s.flat_map(g)),
    decreases s.len(),
{
    if s.len() == 0 {
        lemma_flat_map_empty(s, f);
        lemma_flat_map_empty(s, g);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        assert forall|i: int| 0 <= i < t.len() implies bag_eq(#[trigger] f(t[i]), g(t[i])) by {
            assert(t[i] == s[i]);
        }
        lemma_flat_map_pointwise(t, f, g);
        lemma_flat_map_push(t, x, f);
        lemma_flat_map_push(t, x, g);
        assert(f(s[s.len() - 1]) == f(x));
        lemma_bag_add_cong(t.flat_map(f), t.flat_map(g), f(x), g(x));
    }
}

/// flat_map with functions equal on each element.
pub proof fn lemma_flat_map_ext<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>, g: spec_fn(A) -> Seq<B>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] f(s[i]) == g(s[i]),
    ensures
        s.flat_map(f) == s.flat_map(g),
{
    assert(s.map_values(f) =~= s.map_values(g));
}

/// filter with predicates equal on each element.
pub proof fn lemma_filter_ext<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] f(s[i]) == g(s[i]),
    ensures
        s.filter(f) == s.filter(g),
    decreases s.len(),
{
    if s.len() == 0 {
        reveal(Seq::filter);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] f(t[i]) == g(t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_ext(t, f, g);
        t.lemma_filter_push(x, f);
        t.lemma_filter_push(x, g);
        assert(f(s[s.len() - 1]) == g(s[s.len() - 1]));
    }
}

/// filter keeps all when the predicate holds on each element.
pub proof fn lemma_filter_all<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] f(s[i]),
    ensures
        s.filter(f) == s,
    decreases s.len(),
{
    if s.len() == 0 {
        reveal(Seq::filter);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] f(t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_all(t, f);
        t.lemma_filter_push(x, f);
        assert(f(s[s.len() - 1]));
    }
}

/// filter keeps nothing when the predicate fails on each element.
pub proof fn lemma_filter_none<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> !#[trigger] f(s[i]),
    ensures
        s.filter(f) == Seq::<A>::empty(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        assert forall|i: int| 0 <= i < t.len() implies !#[trigger] f(t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_none(t, f);
        t.lemma_filter_push(x, f);
        assert(!f(s[s.len() - 1]));
    }
}

/// A map over a filter is a flat_map giving one element or none.
pub proof fn lemma_filter_map_flat_map<A, B>(
    s: Seq<A>,
    p: spec_fn(A) -> bool,
    h: spec_fn(A) -> B,
    k: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] k(s[i]) == if p(s[i]) {
            seq![h(s[i])]
        } else {
            Seq::<B>::empty()
        },
    ensures
        s.filter(p).map_values(h) == s.flat_map(k),
    decreases s.len(),
{
    if s.len() == 0 {
        reveal(Seq::filter);
        lemma_flat_map_empty(s, k);
        assert(s.filter(p).map_values(h) =~= Seq::<B>::empty());
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] k(t[i]) == if p(t[i]) {
            seq![h(t[i])]
        } else {
            Seq::<B>::empty()
        } by {
            assert(t[i] == s[i]);
        }
        lemma_filter_map_flat_map(t, p, h, k);
        t.lemma_filter_push(x, p);
        lemma_flat_map_push(t, x, k);
        assert(k(s[s.len() - 1]) == k(x));
        if p(x) {
            assert(s.filter(p).map_values(h) =~= t.filter(p).map_values(h) + seq![h(x)]);
        } else {
            assert(t.flat_map(k) + k(x) =~= t.flat_map(k));
        }
    }
}

/// Filtering twice is filtering by both.
pub proof fn lemma_filter_filter<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    ensures
        s.filter(f).filter(g) == s.filter(|x: A| f(x) && g(x)),
    decreases s.len(),
{
    if s.len() == 0 {
        reveal(Seq::filter);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_filter_filter(t, f, g);
        t.lemma_filter_push(x, f);
        t.lemma_filter_push(x, |x: A| f(x) && g(x));
        t.filter(f).lemma_filter_push(x, g);
    }
}

/// A filter over a flat_map filters each part.
pub proof fn lemma_flat_map_filter<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>, p: spec_fn(B) -> bool)
    ensures
        s.flat_map(f).filter(p) == s.flat_map(|x: A| f(x).filter(p)),
    decreases s.len(),
{
    let g = |x: A| f(x).filter(p);
    if s.len() == 0 {
        lemma_flat_map_empty(s, f);
        lemma_flat_map_empty(s, g);
        reveal(Seq::filter);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_flat_map_filter(t, f, p);
        lemma_flat_map_push(t, x, f);
        lemma_flat_map_push(t, x, g);
        Seq::filter_distributes_over_add(t.flat_map(f), f(x), p);
    }
}

/// A flat_map over a filter is a flat_map that gives nothing for the
/// elements the filter drops.
pub proof fn lemma_filter_flat_map<A, B>(s: Seq<A>, g: spec_fn(A) -> bool, f: spec_fn(A) -> Seq<B>)
    ensures
        s.filter(g).flat_map(f) == s.flat_map(
            |x: A|
                if g(x) {
                    f(x)
                } else {
                    Seq::<B>::empty()
                },
        ),
    decreases s.len(),
{
    let h = |x: A|
        if g(x) {
            f(x)
        } else {
            Seq::<B>::empty()
        };
    if s.len() == 0 {
        reveal(Seq::filter);
        lemma_flat_map_empty(s, h);
        lemma_flat_map_empty(s.filter(g), f);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_filter_flat_map(t, g, f);
        t.lemma_filter_push(x, g);
        lemma_flat_map_push(t, x, h);
        if g(x) {
            lemma_flat_map_push(t.filter(g), x, f);
        } else {
            assert(t.flat_map(h) + h(x) =~= t.flat_map(h));
        }
    }
}

/// A filter over a map is a map over a filter.
pub proof fn lemma_map_filter<A, B>(s: Seq<A>, h: spec_fn(A) -> B, p: spec_fn(B) -> bool)
    ensures
        s.map_values(h).filter(p) == s.filter(|x: A| p(h(x))).map_values(h),
    decreases s.len(),
{
    if s.len() == 0 {
        reveal(Seq::filter);
        assert(s.filter(|x: A| p(h(x))).len() == 0);
        assert(s.map_values(h).filter(p) =~= s.filter(|x: A| p(h(x))).map_values(h));
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_map_filter(t, h, p);
        assert(s.map_values(h) =~= t.map_values(h).push(h(x)));
        t.map_values(h).lemma_filter_push(h(x), p);
        t.lemma_filter_push(x, |x: A| p(h(x)));
        assert(t.filter(|x: A| p(h(x))).push(x).map_values(h) =~= t.filter(|x: A| p(h(x))).map_values(
            h,
        ).push(h(x)));
    }
}

/// A map over a flat_map maps each part.
pub proof fn lemma_flat_map_map<A, B, C>(s: Seq<A>, f: spec_fn(A) -> Seq<B>, h: spec_fn(B) -> C)
    ensures
        s.flat_map(f).map_values(h) == s.flat_map(|x: A| f(x).map_values(h)),
    decreases s.len(),
{
    let g = |x: A| f(x).map_values(h);
    if s.len() == 0 {
        lemma_flat_map_empty(s, f);
        lemma_flat_map_empty(s, g);
        assert(s.flat_map(f).map_values(h) =~= Seq::<C>::empty());
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_flat_map_map(t, f, h);
        lemma_flat_map_push(t, x, f);
        lemma_flat_map_push(t, x, g);
        assert((t.flat_map(f) + f(x)).map_values(h) =~= t.flat_map(f).map_values(h) + f(
            x,
        ).map_values(h));
    }
}

/// A flat_map over a map composes.
pub proof fn lemma_map_flat_map<A, B, C>(s: Seq<A>, h: spec_fn(A) -> B, f: spec_fn(B) -> Seq<C>)
    ensures
        s.map_values(h).flat_map(f) == s.flat_map(|x: A| f(h(x))),
{
    assert(s.map_values(h).map_values(f) =~= s.map_values(|x: A| f(h(x))));
}

/// flat_map is associative.
pub proof fn lemma_flat_map_assoc<A, B, C>(
    s: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(B) -> Seq<C>,
)
    ensures
        s.flat_map(f).flat_map(g) == s.flat_map(|x: A| f(x).flat_map(g)),
    decreases s.len(),
{
    let fg = |x: A| f(x).flat_map(g);
    if s.len() == 0 {
        lemma_flat_map_empty(s, f);
        lemma_flat_map_empty(s, fg);
        lemma_flat_map_empty(s.flat_map(f), g);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_flat_map_assoc(t, f, g);
        lemma_flat_map_push(t, x, f);
        lemma_flat_map_push(t, x, fg);
        lemma_flat_map_add(t.flat_map(f), f(x), g);
    }
}

/// Concatenating onto each part: the parts, then the concatenated parts.
pub proof fn lemma_flat_map_concat_each<A, B>(
    t: Seq<A>,
    fp: spec_fn(A) -> Seq<B>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int| 0 <= i < t.len() ==> #[trigger] fp(t[i]) == f(t[i]) + g(t[i]),
    ensures
        bag_eq(t.flat_map(fp), t.flat_map(f) + t.flat_map(g)),
    decreases t.len(),
{
    if t.len() == 0 {
        lemma_flat_map_empty(t, f);
        lemma_flat_map_empty(t, fp);
        lemma_flat_map_empty(t, g);
        assert(Seq::<B>::empty() + Seq::<B>::empty() =~= Seq::<B>::empty());
    } else {
        let u = t.drop_last();
        let y = t.last();
        assert(t =~= u.push(y));
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] fp(u[i]) == f(u[i]) + g(u[i]) by {
            assert(u[i] == t[i]);
        }
        lemma_flat_map_concat_each(u, fp, f, g);
        lemma_flat_map_push(u, y, fp);
        lemma_flat_map_push(u, y, f);
        lemma_flat_map_push(u, y, g);
        assert(fp(t[t.len() - 1]) == f(y) + g(y));
        let (pf, pg, a, b) = (u.flat_map(f), u.flat_map(g), f(y), g(y));
        lemma_bag_add(u.flat_map(fp), a + b);
        lemma_bag_add(a, b);
        lemma_bag_add(pf + a, pg + b);
        lemma_bag_add(pf, a);
        lemma_bag_add(pg, b);
        lemma_bag_add(pf, pg);
        assert(t.flat_map(fp).to_multiset() =~= (t.flat_map(f) + t.flat_map(g)).to_multiset());
    }
}

/// flat_map giving nothing for each element gives nothing.
pub proof fn lemma_flat_map_nothing<A, B>(t: Seq<A>, f: spec_fn(A) -> Seq<B>)
    requires
        forall|i: int| 0 <= i < t.len() ==> #[trigger] f(t[i]).len() == 0,
    ensures
        t.flat_map(f) == Seq::<B>::empty(),
    decreases t.len(),
{
    if t.len() == 0 {
        lemma_flat_map_empty(t, f);
    } else {
        let u = t.drop_last();
        assert(t =~= u.push(t.last()));
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] f(u[i]).len() == 0 by {
            assert(u[i] == t[i]);
        }
        lemma_flat_map_nothing(u, f);
        lemma_flat_map_push(u, t.last(), f);
        assert(f(t[t.len() - 1]).len() == 0);
        assert(u.flat_map(f) + f(t.last()) =~= Seq::<B>::empty());
    }
}

/// A flat_map of singletons is a map.
pub proof fn lemma_flat_map_singletons<A, B>(s: Seq<A>, g: spec_fn(A) -> Seq<B>, f: spec_fn(A) -> B)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] g(s[i]) == seq![f(s[i])],
    ensures
        s.flat_map(g) == s.map_values(f),
    decreases s.len(),
{
    if s.len() == 0 {
        lemma_flat_map_empty(s, g);
        assert(s.map_values(f) =~= Seq::<B>::empty());
    } else {
        let u = s.drop_last();
        assert(s =~= u.push(s.last()));
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] g(u[i]) == seq![f(u[i])] by {
            assert(u[i] == s[i]);
        }
        lemma_flat_map_singletons(u, g, f);
        lemma_flat_map_push(u, s.last(), g);
        assert(g(s[s.len() - 1]) == seq![f(s.last())]);
        assert(s.map_values(f) =~= u.map_values(f) + seq![f(s.last())]);
    }
}

/// All pairs of `s` and `t`, taken by elements of `s` or by elements of
/// `t`: the same bag. A hash join may build on either side.
pub proof fn lemma_transpose<A, B, C>(
    s: Seq<A>,
    t: Seq<B>,
    by_s: spec_fn(A) -> Seq<C>,
    by_t: spec_fn(B) -> Seq<C>,
    g: spec_fn(A, B) -> Seq<C>,
)
    requires
        forall|x: A| #[trigger] by_s(x) == t.flat_map(|y: B| g(x, y)),
        forall|y: B| #[trigger] by_t(y) == s.flat_map(|x: A| g(x, y)),
    ensures
        bag_eq(s.flat_map(by_s), t.flat_map(by_t)),
    decreases s.len(),
{
    if s.len() == 0 {
        lemma_flat_map_empty(s, by_s);
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] by_t(t[i]).len() == 0 by {
            lemma_flat_map_empty(s, |x: A| g(x, t[i]));
        }
        lemma_flat_map_nothing(t, by_t);
    } else {
        let u = s.drop_last();
        let x0 = s.last();
        assert(s =~= u.push(x0));
        let by_u = |y: B| u.flat_map(|x: A| g(x, y));
        lemma_transpose(u, t, by_s, by_u, g);
        lemma_flat_map_push(u, x0, by_s);
        let gx = |y: B| g(x0, y);
        assert forall|i: int| 0 <= i < t.len() implies #[trigger] by_t(t[i]) == by_u(t[i]) + gx(
            t[i],
        ) by {
            lemma_flat_map_push(u, x0, |x: A| g(x, t[i]));
        }
        lemma_flat_map_concat_each(t, by_t, by_u, gx);
        assert(by_s(x0) == t.flat_map(gx));
        lemma_bag_add_cong(u.flat_map(by_s), t.flat_map(by_u), by_s(x0), t.flat_map(gx));
        lemma_bag_add_comm(t.flat_map(by_u), t.flat_map(gx));
    }
}

/// Every element of a flat_map is in the part of some element.
pub proof fn lemma_flat_map_contains<A, B>(s: Seq<A>, f: spec_fn(A) -> Seq<B>, y: B)
    requires
        s.flat_map(f).contains(y),
    ensures
        exists|i: int| 0 <= i < s.len() && #[trigger] f(s[i]).contains(y),
    decreases s.len(),
{
    if s.len() == 0 {
        lemma_flat_map_empty(s, f);
    } else {
        let t = s.drop_last();
        let x = s.last();
        assert(s =~= t.push(x));
        lemma_flat_map_push(t, x, f);
        if f(x).contains(y) {
            assert(f(s[s.len() - 1]).contains(y));
        } else {
            assert(t.flat_map(f).contains(y)) by {
                let k = choose|k: int| 0 <= k < s.flat_map(f).len() && #[trigger] s.flat_map(f)[k] == y;
                if k >= t.flat_map(f).len() {
                    assert(f(x)[k - t.flat_map(f).len()] == y);
                }
                assert(t.flat_map(f)[k] == y);
            }
            lemma_flat_map_contains(t, f, y);
            let i = choose|i: int| 0 <= i < t.len() && #[trigger] f(t[i]).contains(y);
            assert(s[i] == t[i]);
        }
    }
}

} // verus!
