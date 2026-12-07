//! Rewrites that keep the meaning of a plan (DESIGN.md, The storage and
//! query cores, Q2): each lemma proves `equiv` for one rewrite, which a
//! planner may apply in either direction.
//!
//! * Columns: an expression reads the same in a row that holds its columns
//!   at other positions (`lemma_rename`), at the start (`lemma_prefix`) or
//!   after other columns (`lemma_shift`).
//! * Mark pushdown: a conjunct of a filter marks the rows below it
//!   (`lemma_mark_intro`), and a mark moves into the side of a cross product
//!   whose columns it reads (`lemma_mark_cross_left`,
//!   `lemma_mark_cross_right`).
//! * Join order: a cross product is associative (`lemma_cross_assoc`) and
//!   commutes up to a projection that swaps the columns back
//!   (`lemma_cross_comm`).
//! * Hash join: an equality mark over a cross product keeps, for each left
//!   row, the right rows whose key does not drop it (`lemma_hash_join`), and
//!   which those are depends only on the two key values (`lemma_key_out`). A
//!   hash join may build on either side (`lemma_build_side`).
//! * Projection pruning: a projection that only picks columns
//!   (`cols`) merges into the projection above it (`lemma_project_cols`),
//!   and a filter or mark moves below it (`lemma_filter_cols`,
//!   `lemma_mark_cols`); picks on both sides of a cross product move above
//!   it (`lemma_cross_cols`), so a scan reads only the columns used.
//! * Congruence: a rewrite of a part is a rewrite of the whole
//!   (`lemma_equiv_congr`; below an aggregate or a join, `congr`).
#[cfg(verus_keep_ghost)]
use crate::bag::*;
#[cfg(verus_keep_ghost)]
use crate::plan::*;
#[cfg(verus_keep_ghost)]
use crate::value::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::*;

verus! {

// ---------------------------------------------------------------- columns
/// `e` reads column `i`.
pub open spec fn reads(e: Expr, i: nat) -> bool
    decreases e,
{
    match e {
        Expr::Col(j) => j == i,
        Expr::Lit(_) => false,
        Expr::Neg(a) => reads(*a, i),
        Expr::Not(a) => reads(*a, i),
        Expr::IsNull(a) => reads(*a, i),
        Expr::Arith(_, a, b) => reads(*a, i) || reads(*b, i),
        Expr::Cmp(_, a, b) => reads(*a, i) || reads(*b, i),
        Expr::Concat(a, b) => reads(*a, i) || reads(*b, i),
        Expr::And(a, b) => reads(*a, i) || reads(*b, i),
        Expr::Or(a, b) => reads(*a, i) || reads(*b, i),
        Expr::Case(c, t, f) => reads(*c, i) || reads(*t, i) || reads(*f, i),
        Expr::Coalesce(a, b) => reads(*a, i) || reads(*b, i),
    }
}

/// Every column `e` reads is below `n`.
pub open spec fn cols_lt(e: Expr, n: nat) -> bool {
    forall|i: nat| #[trigger] reads(e, i) ==> i < n
}

/// `e`, reading column `m(i)` where it read column `i`.
pub open spec fn rename(e: Expr, m: spec_fn(nat) -> nat) -> Expr
    decreases e,
{
    match e {
        Expr::Col(i) => Expr::Col(m(i)),
        Expr::Lit(v) => Expr::Lit(v),
        Expr::Neg(a) => Expr::Neg(Box::new(rename(*a, m))),
        Expr::Not(a) => Expr::Not(Box::new(rename(*a, m))),
        Expr::IsNull(a) => Expr::IsNull(Box::new(rename(*a, m))),
        Expr::Arith(op, a, b) => Expr::Arith(op, Box::new(rename(*a, m)), Box::new(rename(*b, m))),
        Expr::Cmp(op, a, b) => Expr::Cmp(op, Box::new(rename(*a, m)), Box::new(rename(*b, m))),
        Expr::Concat(a, b) => Expr::Concat(Box::new(rename(*a, m)), Box::new(rename(*b, m))),
        Expr::And(a, b) => Expr::And(Box::new(rename(*a, m)), Box::new(rename(*b, m))),
        Expr::Or(a, b) => Expr::Or(Box::new(rename(*a, m)), Box::new(rename(*b, m))),
        Expr::Case(c, t, f) => Expr::Case(
            Box::new(rename(*c, m)),
            Box::new(rename(*t, m)),
            Box::new(rename(*f, m)),
        ),
        Expr::Coalesce(a, b) => Expr::Coalesce(Box::new(rename(*a, m)), Box::new(rename(*b, m))),
    }
}

pub open spec fn ident() -> spec_fn(nat) -> nat {
    |i: nat| i
}

pub open spec fn plus(n: nat) -> spec_fn(nat) -> nat {
    |i: nat| i + n
}

/// `e` over the columns after the first `n`.
pub open spec fn shift(e: Expr, n: nat) -> Expr {
    rename(e, plus(n))
}

/// Column `i` of `row` is column `m(i)` of `row2`: both are there and
/// equal, or neither is there.
pub open spec fn moved(m: spec_fn(nat) -> nat, row: Row, row2: Row, i: nat) -> bool {
    (i < row.len() <==> m(i) < row2.len()) && (i < row.len() ==> row2[m(i) as int] == row[i as int])
}

/// Each column `e` reads is moved from `row` to `row2`.
pub open spec fn moves(e: Expr, m: spec_fn(nat) -> nat, row: Row, row2: Row) -> bool {
    forall|i: nat| reads(e, i) ==> #[trigger] moved(m, row, row2, i)
}

/// A renamed expression gives the same in a row with the columns moved.
pub proof fn lemma_rename_ev(e: Expr, m: spec_fn(nat) -> nat, row: Row, row2: Row)
    requires
        moves(e, m, row, row2),
    ensures
        ev(rename(e, m), row2) == ev(e, row),
    decreases e,
{
    match e {
        Expr::Col(i) => {
            assert(moved(m, row, row2, i));
        },
        Expr::Lit(_) => {},
        Expr::Neg(a) => {
            lemma_rename_ev(*a, m, row, row2);
        },
        Expr::Not(a) => {
            lemma_rename_ev(*a, m, row, row2);
        },
        Expr::IsNull(a) => {
            lemma_rename_ev(*a, m, row, row2);
        },
        Expr::Arith(_, a, b) => {
            lemma_rename_ev(*a, m, row, row2);
            lemma_rename_ev(*b, m, row, row2);
        },
        Expr::Cmp(_, a, b) => {
            lemma_rename_ev(*a, m, row, row2);
            lemma_rename_ev(*b, m, row, row2);
        },
        Expr::Concat(a, b) => {
            lemma_rename_ev(*a, m, row, row2);
            lemma_rename_ev(*b, m, row, row2);
        },
        Expr::And(a, b) => {
            lemma_rename_ev(*a, m, row, row2);
            lemma_rename_ev(*b, m, row, row2);
        },
        Expr::Or(a, b) => {
            lemma_rename_ev(*a, m, row, row2);
            lemma_rename_ev(*b, m, row, row2);
        },
        Expr::Case(c, t, f) => {
            lemma_rename_ev(*c, m, row, row2);
            lemma_rename_ev(*t, m, row, row2);
            lemma_rename_ev(*f, m, row, row2);
        },
        Expr::Coalesce(a, b) => {
            lemma_rename_ev(*a, m, row, row2);
            lemma_rename_ev(*b, m, row, row2);
        },
    }
}

/// A renamed predicate does the same with a row with the columns moved.
pub proof fn lemma_rename(e: Expr, m: spec_fn(nat) -> nat, row: Row, row2: Row)
    requires
        moves(e, m, row, row2),
    ensures
        ev(rename(e, m), row2) == ev(e, row),
        forall|t: bool| #[trigger] test(rename(e, m), row2, t) == test(e, row, t),
    decreases e,
{
    lemma_rename_ev(e, m, row, row2);
    let r = rename(e, m);
    match e {
        Expr::Not(a) => {
            lemma_rename(*a, m, row, row2);
            assert forall|t: bool| #[trigger] test(r, row2, t) == test(e, row, t) by {
                assert(test(rename(*a, m), row2, !t) == test(*a, row, !t));
            }
        },
        Expr::And(a, b) => {
            lemma_rename(*a, m, row, row2);
            lemma_rename(*b, m, row, row2);
            assert forall|t: bool| #[trigger] test(r, row2, t) == test(e, row, t) by {
                assert(test(rename(*a, m), row2, t) == test(*a, row, t));
                assert(test(rename(*b, m), row2, t) == test(*b, row, t));
            }
        },
        Expr::Or(a, b) => {
            lemma_rename(*a, m, row, row2);
            lemma_rename(*b, m, row, row2);
            assert forall|t: bool| #[trigger] test(r, row2, t) == test(e, row, t) by {
                assert(test(rename(*a, m), row2, t) == test(*a, row, t));
                assert(test(rename(*b, m), row2, t) == test(*b, row, t));
            }
        },
        _ => {
            assert(!(r is Not) && !(r is And) && !(r is Or));
            assert forall|t: bool| #[trigger] test(r, row2, t) == test(e, row, t) by {
                assert(as_bool(ev(r, row2)) == as_bool(ev(e, row)));
            }
        },
    }
}

pub proof fn lemma_rename_ident(e: Expr)
    ensures
        rename(e, ident()) == e,
    decreases e,
{
    match e {
        Expr::Col(_) => {},
        Expr::Lit(_) => {},
        Expr::Neg(a) => lemma_rename_ident(*a),
        Expr::Not(a) => lemma_rename_ident(*a),
        Expr::IsNull(a) => lemma_rename_ident(*a),
        Expr::Arith(_, a, b) => {
            lemma_rename_ident(*a);
            lemma_rename_ident(*b);
        },
        Expr::Cmp(_, a, b) => {
            lemma_rename_ident(*a);
            lemma_rename_ident(*b);
        },
        Expr::Concat(a, b) => {
            lemma_rename_ident(*a);
            lemma_rename_ident(*b);
        },
        Expr::And(a, b) => {
            lemma_rename_ident(*a);
            lemma_rename_ident(*b);
        },
        Expr::Or(a, b) => {
            lemma_rename_ident(*a);
            lemma_rename_ident(*b);
        },
        Expr::Case(c, t, f) => {
            lemma_rename_ident(*c);
            lemma_rename_ident(*t);
            lemma_rename_ident(*f);
        },
        Expr::Coalesce(a, b) => {
            lemma_rename_ident(*a);
            lemma_rename_ident(*b);
        },
    }
}

/// An expression over the first columns of a row reads the same with more
/// columns after them.
pub proof fn lemma_prefix(e: Expr, a: Row, b: Row)
    requires
        cols_lt(e, a.len()),
    ensures
        ev(e, a + b) == ev(e, a),
        forall|t: bool| #[trigger] test(e, a + b, t) == test(e, a, t),
{
    assert forall|i: nat| reads(e, i) implies #[trigger] moved(ident(), a, a + b, i) by {}
    lemma_rename(e, ident(), a, a + b);
    lemma_rename_ident(e);
}

/// A shifted expression reads the columns after `a` as the expression
/// reads `b`.
pub proof fn lemma_shift(e: Expr, a: Row, b: Row)
    ensures
        ev(shift(e, a.len()), a + b) == ev(e, b),
        forall|t: bool| #[trigger] test(shift(e, a.len()), a + b, t) == test(e, b, t),
{
    assert forall|i: nat| reads(e, i) implies #[trigger] moved(plus(a.len()), b, a + b, i) by {}
    lemma_rename(e, plus(a.len()), b, a + b);
}

// ---------------------------------------------------------------- conjuncts
/// `c` is a conjunct of `q`.
pub open spec fn conj_of(c: Expr, q: Expr) -> bool
    decreases q,
{
    c == q || match q {
        Expr::And(x, y) => conj_of(c, *x) || conj_of(c, *y),
        _ => false,
    }
}

/// A conjunct that drops a row drops it from the whole; the whole keeps a
/// row only if each conjunct does.
pub proof fn lemma_conj(c: Expr, q: Expr, row: Row)
    requires
        conj_of(c, q),
    ensures
        holds(c, row) is Drop ==> holds(q, row) is Drop,
        holds(q, row) is Keep ==> holds(c, row) is Keep,
    decreases q,
{
    if c != q {
        match q {
            Expr::And(x, y) => {
                if conj_of(c, *x) {
                    lemma_conj(c, *x, row);
                } else {
                    lemma_conj(c, *y, row);
                }
            },
            _ => {},
        }
    }
}

// ---------------------------------------------------------------- errors
/// `errs_over` depends only on which rows there are.
pub proof fn lemma_errs_over_contains(s: Seq<Row>, t: Seq<Row>, f: spec_fn(Row) -> ISet<Fault>)
    requires
        forall|x: Row| s.contains(x) <==> t.contains(x),
    ensures
        errs_over(s, f) == errs_over(t, f),
{
    assert forall|e: Fault| #[trigger] errs_over(s, f).contains(e) implies errs_over(t, f).contains(
        e,
    ) by {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] f(s[i]).contains(e);
        assert(s.contains(s[i]));
        let j = choose|j: int| 0 <= j < t.len() && t[j] == s[i];
        assert(f(t[j]).contains(e));
    }
    assert forall|e: Fault| #[trigger] errs_over(t, f).contains(e) implies errs_over(s, f).contains(
        e,
    ) by {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] f(t[i]).contains(e);
        assert(t.contains(t[i]));
        let j = choose|j: int| 0 <= j < s.len() && s[j] == t[i];
        assert(f(s[j]).contains(e));
    }
    assert(errs_over(s, f) =~= errs_over(t, f));
}

/// `errs_over` of equal bags.
pub proof fn lemma_errs_over_bag(s: Seq<Row>, t: Seq<Row>, f: spec_fn(Row) -> ISet<Fault>)
    requires
        bag_eq(s, t),
    ensures
        errs_over(s, f) == errs_over(t, f),
{
    lemma_bag_contains(s, t);
    lemma_errs_over_contains(s, t, f);
}

/// `errs_over` does not see the rows a filter drops if they have no
/// errors.
pub proof fn lemma_errs_over_filter(
    s: Seq<Row>,
    g: spec_fn(Row) -> bool,
    f: spec_fn(Row) -> ISet<Fault>,
)
    requires
        forall|i: int| 0 <= i < s.len() && !g(s[i]) ==> #[trigger] f(s[i]) == ISet::<Fault>::empty(),
    ensures
        errs_over(s.filter(g), f) == errs_over(s, f),
{
    assert forall|e: Fault| #[trigger] errs_over(s.filter(g), f).contains(e) implies errs_over(
        s,
        f,
    ).contains(e) by {
        let i = choose|i: int| 0 <= i < s.filter(g).len() && #[trigger] f(s.filter(g)[i]).contains(e);
        let x = s.filter(g)[i];
        assert(s.filter(g).contains(x));
        lemma_filter_contains(s, g, x);
        let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
        assert(f(s[j]).contains(e));
    }
    assert forall|e: Fault| #[trigger] errs_over(s, f).contains(e) implies errs_over(
        s.filter(g),
        f,
    ).contains(e) by {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] f(s[i]).contains(e);
        assert(g(s[i]));
        assert(s.contains(s[i]));
        lemma_filter_contains(s, g, s[i]);
        let j = choose|j: int| 0 <= j < s.filter(g).len() && s.filter(g)[j] == s[i];
        assert(f(s.filter(g)[j]).contains(e));
    }
    assert(errs_over(s.filter(g), f) =~= errs_over(s, f));
}

/// `errs_over` with functions equal on the rows.
pub proof fn lemma_errs_over_ext(
    s: Seq<Row>,
    f: spec_fn(Row) -> ISet<Fault>,
    g: spec_fn(Row) -> ISet<Fault>,
)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] f(s[i]) == g(s[i]),
    ensures
        errs_over(s, f) == errs_over(s, g),
{
    assert forall|e: Fault| #[trigger] errs_over(s, f).contains(e) implies errs_over(s, g).contains(
        e,
    ) by {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] f(s[i]).contains(e);
        assert(g(s[i]).contains(e));
    }
    assert forall|e: Fault| #[trigger] errs_over(s, g).contains(e) implies errs_over(s, f).contains(
        e,
    ) by {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] g(s[i]).contains(e);
        assert(f(s[i]).contains(e));
    }
    assert(errs_over(s, f) =~= errs_over(s, g));
}

// ---------------------------------------------------------------- widths
/// Every row of `s` has `n` columns.
pub open spec fn all_len(s: Seq<Row>, n: nat) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).len() == n
}

pub proof fn lemma_all_len_contains(s: Seq<Row>, n: nat, x: Row)
    requires
        all_len(s, n),
        s.contains(x),
    ensures
        x.len() == n,
{
}

pub proof fn lemma_all_len_filter(s: Seq<Row>, f: spec_fn(Row) -> bool, n: nat)
    requires
        all_len(s, n),
    ensures
        all_len(s.filter(f), n),
{
    assert forall|i: int| 0 <= i < s.filter(f).len() implies (#[trigger] s.filter(f)[i]).len()
        == n by {
        assert(s.filter(f).contains(s.filter(f)[i]));
        lemma_filter_contains(s, f, s.filter(f)[i]);
    }
}

pub proof fn lemma_all_len_flat_map(s: Seq<Row>, f: spec_fn(Row) -> Seq<Row>, n: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> all_len(#[trigger] f(s[i]), n),
    ensures
        all_len(s.flat_map(f), n),
{
    assert forall|k: int| 0 <= k < s.flat_map(f).len() implies (#[trigger] s.flat_map(
        f,
    )[k]).len() == n by {
        let y = s.flat_map(f)[k];
        assert(s.flat_map(f).contains(y));
        lemma_flat_map_contains(s, f, y);
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] f(s[i]).contains(y);
        lemma_all_len_contains(f(s[i]), n, y);
    }
}

/// The first occurrences: each element of `s` once.
pub proof fn lemma_dedup<A>(s: Seq<A>, x: A)
    ensures
        dedup(s).to_multiset().count(x) == if s.contains(x) {
            1nat
        } else {
            0nat
        },
        dedup(s).contains(x) <==> s.contains(x),
    decreases s.len(),
{
    broadcast use group_to_multiset_ensures;

    if s.len() > 0 {
        let t = s.drop_last();
        let y = s.last();
        assert(s =~= t.push(y));
        lemma_dedup(t, x);
        lemma_dedup(t, y);
        assert(s.contains(x) <==> t.contains(x) || x == y) by {
            if s.contains(x) && x != y {
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                assert(t[i] == x);
            }
            if t.contains(x) {
                let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
                assert(s[i] == x);
            }
            if x == y {
                assert(s[s.len() - 1] == x);
            }
        }
    }
    to_multiset_contains(dedup(s), x);
}

/// Deduplicated sequences with the same elements are equal bags.
pub proof fn lemma_dedup_bag<A>(s: Seq<A>, t: Seq<A>)
    requires
        forall|x: A| s.contains(x) <==> t.contains(x),
    ensures
        bag_eq(dedup(s), dedup(t)),
{
    assert forall|x: A| dedup(s).to_multiset().count(x) == dedup(t).to_multiset().count(x) by {
        lemma_dedup(s, x);
        lemma_dedup(t, x);
    }
    assert(dedup(s).to_multiset() =~= dedup(t).to_multiset());
}

/// Each row of a plan has `arity` columns.
pub proof fn lemma_arity(p: Plan, db: Db)
    requires
        db_wf(db),
    ensures
        all_len(meaning(p, db).good, arity(p, db.widths)),
    decreases p,
{
    let w = db.widths;
    match p {
        Plan::Scan(t) => {
            if db.rows.contains_key(t) {
                assert(w.contains_key(t));
            }
        },
        Plan::Filter(e, q) => {
            lemma_arity(*q, db);
            lemma_all_len_filter(meaning(*q, db).good, keeps(e), arity(*q, w));
        },
        Plan::Mark(e, q) => {
            lemma_arity(*q, db);
            lemma_all_len_filter(meaning(*q, db).good, passes(e), arity(*q, w));
        },
        Plan::Project(es, q) => {},
        Plan::Cross(l, r) => {
            lemma_arity(*l, db);
            lemma_arity(*r, db);
            let (gl, gr) = (meaning(*l, db).good, meaning(*r, db).good);
            assert forall|i: int| 0 <= i < gl.len() implies all_len(
                #[trigger] pairs(gr)(gl[i]),
                arity(p, w),
            ) by {}
            lemma_all_len_flat_map(gl, pairs(gr), arity(p, w));
        },
        Plan::Join(k, on, l, r) => {
            lemma_arity(*l, db);
            lemma_arity(*r, db);
            let (ml, mr) = (meaning(*l, db), meaning(*r, db));
            let f = |a: Row| join_rows(k, on, a, mr, arity(*r, w));
            assert forall|i: int| 0 <= i < ml.good.len() implies all_len(
                #[trigger] f(ml.good[i]),
                arity(p, w),
            ) by {
                let a = ml.good[i];
                let matched = mr.good.filter(|b: Row| holds(on, a + b) is Keep);
                lemma_all_len_filter(mr.good, |b: Row| holds(on, a + b) is Keep, arity(*r, w));
                assert(all_len(matched, arity(*r, w)));
            }
            lemma_all_len_flat_map(ml.good, f, arity(p, w));
        },
        Plan::Aggregate(keys, aggs, q) => {
            let r = meaning(*q, db);
            let groups = group_keys(keys, r.good);
            if keys.len() > 0 {
                let ks = r.good.map_values(|row: Row| evs_vals(evs(keys, row)));
                assert forall|i: int| 0 <= i < groups.len() implies (#[trigger] groups[i]).len()
                    == keys.len() by {
                    assert(groups.contains(groups[i]));
                    lemma_dedup(ks, groups[i]);
                }
            }
        },
        Plan::Distinct(q) => {
            lemma_arity(*q, db);
            let g = meaning(*q, db).good;
            assert forall|i: int| 0 <= i < dedup(g).len() implies (#[trigger] dedup(g)[i]).len()
                == arity(p, w) by {
                assert(dedup(g).contains(dedup(g)[i]));
                lemma_dedup(g, dedup(g)[i]);
            }
        },
    }
}

// ---------------------------------------------------------------- equiv
pub proof fn lemma_equiv_refl(p: Plan, w: Map<nat, nat>)
    ensures
        equiv(p, p, w),
{
}

pub proof fn lemma_equiv_sym(p: Plan, q: Plan, w: Map<nat, nat>)
    ensures
        equiv(p, q, w) ==> equiv(q, p, w),
{
    if equiv(p, q, w) {
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(q, db),
            meaning(p, db),
        ) by {
            assert(same(meaning(p, db), meaning(q, db)));
        }
    }
}

pub proof fn lemma_equiv_trans(p: Plan, q: Plan, r: Plan, w: Map<nat, nat>)
    ensures
        equiv(p, q, w) && equiv(q, r, w) ==> equiv(p, r, w),
{
    if equiv(p, q, w) && equiv(q, r, w) {
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(p, db),
            meaning(r, db),
        ) by {
            assert(same(meaning(p, db), meaning(q, db)));
            assert(same(meaning(q, db), meaning(r, db)));
        }
    }
}

// ---------------------------------------------------------------- marks
pub open spec fn filter_of(p: Expr, x: Plan) -> Plan {
    Plan::Filter(p, Box::new(x))
}

pub open spec fn mark_of(p: Expr, x: Plan) -> Plan {
    Plan::Mark(p, Box::new(x))
}

pub open spec fn cross_of(l: Plan, r: Plan) -> Plan {
    Plan::Cross(Box::new(l), Box::new(r))
}

pub open spec fn project_of(es: Seq<Expr>, x: Plan) -> Plan {
    Plan::Project(es, Box::new(x))
}

/// Marking the rows a conjunct drops does not change a filter.
pub proof fn lemma_filter_mark(c: Expr, q: Expr, s: Seq<Row>)
    requires
        conj_of(c, q),
    ensures
        s.filter(passes(c)).filter(keeps(q)) == s.filter(keeps(q)),
        errs_over(s.filter(passes(c)), fails(q)) == errs_over(s, fails(q)),
{
    let both = |x: Row| passes(c)(x) && keeps(q)(x);
    lemma_filter_filter(s, passes(c), keeps(q));
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] both(s[i]) == keeps(q)(s[i]) by {
        lemma_conj(c, q, s[i]);
    }
    lemma_filter_ext(s, both, keeps(q));
    assert forall|i: int| 0 <= i < s.len() && !passes(c)(s[i]) implies #[trigger] fails(q)(s[i])
        == ISet::<Fault>::empty() by {
        lemma_conj(c, q, s[i]);
    }
    lemma_errs_over_filter(s, passes(c), fails(q));
}

/// A conjunct of a filter may mark the rows below it.
pub proof fn lemma_mark_intro(c: Expr, q: Expr, x: Plan, w: Map<nat, nat>)
    ensures
        conj_of(c, q) ==> equiv(filter_of(q, x), filter_of(q, mark_of(c, x)), w),
{
    if conj_of(c, q) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(filter_of(q, x), db),
            meaning(filter_of(q, mark_of(c, x)), db),
        ) by {
            lemma_filter_mark(c, q, meaning(x, db).good);
        }
    }
}

/// A mark over the left columns of a cross product marks its left side.
pub proof fn lemma_mark_left_rows(c: Expr, l: Seq<Row>, r: Seq<Row>, n: nat)
    requires
        all_len(l, n),
        cols_lt(c, n),
    ensures
        l.flat_map(pairs(r)).filter(passes(c)) == l.filter(passes(c)).flat_map(pairs(r)),
{
    let f1 = |x: Row| pairs(r)(x).filter(passes(c));
    let f2 = |x: Row|
        if passes(c)(x) {
            pairs(r)(x)
        } else {
            Seq::<Row>::empty()
        };
    lemma_flat_map_filter(l, pairs(r), passes(c));
    lemma_filter_flat_map(l, passes(c), pairs(r));
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] f1(l[i]) == f2(l[i]) by {
        let a = l[i];
        let ps = pairs(r)(a);
        assert forall|k: int| 0 <= k < ps.len() implies #[trigger] passes(c)(ps[k]) == passes(c)(
            a,
        ) by {
            lemma_prefix(c, a, r[k]);
        }
        if passes(c)(a) {
            lemma_filter_all(ps, passes(c));
        } else {
            lemma_filter_none(ps, passes(c));
        }
    }
    lemma_flat_map_ext(l, f1, f2);
}

pub proof fn lemma_mark_cross_left(c: Expr, l: Plan, r: Plan, w: Map<nat, nat>)
    ensures
        cols_lt(c, arity(l, w)) ==> equiv(
            mark_of(c, cross_of(l, r)),
            cross_of(mark_of(c, l), r),
            w,
        ),
{
    if cols_lt(c, arity(l, w)) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(mark_of(c, cross_of(l, r)), db),
            meaning(cross_of(mark_of(c, l), r), db),
        ) by {
            lemma_arity(l, db);
            lemma_mark_left_rows(c, meaning(l, db).good, meaning(r, db).good, arity(l, w));
        }
    }
}

/// A mark over the right columns of a cross product marks its right side.
pub proof fn lemma_mark_right_rows(c: Expr, l: Seq<Row>, r: Seq<Row>, n: nat)
    requires
        all_len(l, n),
    ensures
        l.flat_map(pairs(r)).filter(passes(shift(c, n))) == l.flat_map(pairs(r.filter(passes(c)))),
{
    let sc = shift(c, n);
    let f1 = |x: Row| pairs(r)(x).filter(passes(sc));
    lemma_flat_map_filter(l, pairs(r), passes(sc));
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] f1(l[i]) == pairs(
        r.filter(passes(c)),
    )(l[i]) by {
        let a = l[i];
        let moved = |x: Row| passes(sc)(after(a)(x));
        lemma_map_filter(r, after(a), passes(sc));
        assert forall|k: int| 0 <= k < r.len() implies #[trigger] moved(r[k]) == passes(c)(r[k]) by {
            lemma_shift(c, a, r[k]);
        }
        lemma_filter_ext(r, moved, passes(c));
    }
    lemma_flat_map_ext(l, f1, pairs(r.filter(passes(c))));
}

pub proof fn lemma_mark_cross_right(c: Expr, l: Plan, r: Plan, w: Map<nat, nat>)
    ensures
        equiv(mark_of(shift(c, arity(l, w)), cross_of(l, r)), cross_of(l, mark_of(c, r)), w),
{
    reveal_with_fuel(meaning, 2);
    assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
        meaning(mark_of(shift(c, arity(l, w)), cross_of(l, r)), db),
        meaning(cross_of(l, mark_of(c, r)), db),
    ) by {
        lemma_arity(l, db);
        lemma_mark_right_rows(c, meaning(l, db).good, meaning(r, db).good, arity(l, w));
    }
}

// ---------------------------------------------------------------- join order
pub proof fn lemma_cross_assoc_rows(a: Seq<Row>, b: Seq<Row>, c: Seq<Row>)
    ensures
        a.flat_map(pairs(b)).flat_map(pairs(c)) == a.flat_map(pairs(b.flat_map(pairs(c)))),
{
    let f1 = |x: Row| pairs(b)(x).flat_map(pairs(c));
    lemma_flat_map_assoc(a, pairs(b), pairs(c));
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] f1(a[i]) == pairs(
        b.flat_map(pairs(c)),
    )(a[i]) by {
        let x = a[i];
        lemma_map_flat_map(b, after(x), pairs(c));
        lemma_flat_map_map(b, pairs(c), after(x));
        let g1 = |y: Row| pairs(c)(after(x)(y));
        let g2 = |y: Row| pairs(c)(y).map_values(after(x));
        assert forall|j: int| 0 <= j < b.len() implies #[trigger] g1(b[j]) == g2(b[j]) by {
            let y = b[j];
            assert forall|k: int| 0 <= k < c.len() implies after(x + y)(c[k]) == after(x)(
                after(y)(c[k]),
            ) by {
                assert((x + y) + c[k] =~= x + (y + c[k]));
            }
            assert(g1(y) =~= g2(y));
        }
        lemma_flat_map_ext(b, g1, g2);
    }
    lemma_flat_map_ext(a, f1, pairs(b.flat_map(pairs(c))));
}

pub proof fn lemma_cross_assoc(a: Plan, b: Plan, c: Plan, w: Map<nat, nat>)
    ensures
        equiv(cross_of(cross_of(a, b), c), cross_of(a, cross_of(b, c)), w),
{
    reveal_with_fuel(meaning, 2);
    assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
        meaning(cross_of(cross_of(a, b), c), db),
        meaning(cross_of(a, cross_of(b, c)), db),
    ) by {
        let (ma, mb, mc) = (meaning(a, db), meaning(b, db), meaning(c, db));
        lemma_cross_assoc_rows(ma.good, mb.good, mc.good);
        assert(ma.errs.union(mb.errs).union(mc.errs) =~= ma.errs.union(mb.errs.union(mc.errs)));
    }
}

/// The columns of a row of `r` × `l` reordered to a row of `l` × `r`, where
/// `l` has `n` columns and `r` has `m`.
pub open spec fn swap(n: nat, m: nat) -> Seq<Expr> {
    Seq::new(
        n + m,
        |i: int|
            if i < n {
                Expr::Col((i + m) as nat)
            } else {
                Expr::Col((i - n) as nat)
            },
    )
}

pub proof fn lemma_swap_row(n: nat, m: nat, a: Row, b: Row)
    requires
        a.len() == n,
        b.len() == m,
    ensures
        proj_ok(swap(n, m))(b + a),
        proj_row(swap(n, m))(b + a) == a + b,
        proj_errs(swap(n, m))(b + a) == ISet::<Fault>::empty(),
{
    let v = evs(swap(n, m), b + a);
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] == Ev::Val((a + b)[i]) by {}
    assert(evs_vals(v) =~= a + b);
    assert(evs_errs(v) =~= ISet::<Fault>::empty());
}

pub proof fn lemma_all_len_flat_map_pairs(l: Seq<Row>, r: Seq<Row>, n: nat, m: nat)
    requires
        all_len(l, n),
        all_len(r, m),
    ensures
        all_len(l.flat_map(pairs(r)), n + m),
{
    assert forall|i: int| 0 <= i < l.len() implies all_len(#[trigger] pairs(r)(l[i]), n + m) by {}
    lemma_all_len_flat_map(l, pairs(r), n + m);
}

/// The pairs of `l` and `r` in either order: the same bag.
pub proof fn lemma_cross_comm_rows(l: Seq<Row>, r: Seq<Row>, n: nat, m: nat)
    requires
        all_len(l, n),
        all_len(r, m),
    ensures
        bag_eq(
            l.flat_map(pairs(r)),
            r.flat_map(pairs(l)).filter(proj_ok(swap(n, m))).map_values(proj_row(swap(n, m))),
        ),
        errs_over(r.flat_map(pairs(l)), proj_errs(swap(n, m))) == ISet::<Fault>::empty(),
{
    let sw = swap(n, m);
    let rl = r.flat_map(pairs(l));
    lemma_all_len_flat_map_pairs(r, l, m, n);
    assert forall|k: int| 0 <= k < rl.len() implies #[trigger] proj_ok(sw)(rl[k]) && proj_errs(sw)(
        rl[k],
    ) == ISet::<Fault>::empty() by {
        let row = rl[k];
        let (b, a) = (row.subrange(0, m as int), row.subrange(m as int, (m + n) as int));
        assert(row =~= b + a);
        lemma_swap_row(n, m, a, b);
    }
    lemma_filter_all(rl, proj_ok(sw));
    assert(errs_over(rl, proj_errs(sw)) =~= ISet::<Fault>::empty());
    let g = |x: Row, y: Row| seq![x + y];
    let by_t = |y: Row| l.flat_map(|x: Row| g(x, y));
    assert forall|x: Row| #[trigger] pairs(r)(x) == r.flat_map(|y: Row| g(x, y)) by {
        lemma_flat_map_singletons(r, |y: Row| g(x, y), after(x));
    }
    lemma_transpose(l, r, pairs(r), by_t, g);
    lemma_flat_map_map(r, pairs(l), proj_row(sw));
    let f1 = |y: Row| pairs(l)(y).map_values(proj_row(sw));
    assert forall|j: int| 0 <= j < r.len() implies #[trigger] f1(r[j]) == by_t(r[j]) by {
        let y = r[j];
        lemma_flat_map_singletons(l, |x: Row| g(x, y), |x: Row| x + y);
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] proj_row(sw)(after(y)(l[i]))
            == l[i] + y by {
            lemma_swap_row(n, m, l[i], y);
        }
        assert(f1(y) =~= l.map_values(|x: Row| x + y));
    }
    lemma_flat_map_ext(r, f1, by_t);
}

/// A cross product commutes, up to a projection that swaps the columns
/// back.
pub proof fn lemma_cross_comm(l: Plan, r: Plan, w: Map<nat, nat>)
    ensures
        equiv(cross_of(l, r), project_of(swap(arity(l, w), arity(r, w)), cross_of(r, l)), w),
{
    let (n, m) = (arity(l, w), arity(r, w));
    reveal_with_fuel(meaning, 2);
    assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
        meaning(cross_of(l, r), db),
        meaning(project_of(swap(n, m), cross_of(r, l)), db),
    ) by {
        let (ml, mr) = (meaning(l, db), meaning(r, db));
        lemma_arity(l, db);
        lemma_arity(r, db);
        lemma_cross_comm_rows(ml.good, mr.good, n, m);
        assert(ml.errs.union(mr.errs) =~= mr.errs.union(ml.errs).union(ISet::<Fault>::empty()));
    }
}

// ---------------------------------------------------------------- hash join
/// What an equality does with a row, from the values of its two sides.
pub open spec fn key_out(x: Ev, y: Ev) -> Out {
    match as_bool(strict(x, y, |u: Val, v: Val| compare(Cmp::Eq, u, v))) {
        Ev::Val(Val::Bool(b)) => if b {
            Out::Keep
        } else {
            Out::Drop
        },
        Ev::Val(_) => Out::Drop,
        Ev::Fail(s) => Out::Fail(s),
    }
}

pub open spec fn same_type(u: Val, v: Val) -> bool {
    match (u, v) {
        (Val::Int(_), Val::Int(_)) | (Val::Text(_), Val::Text(_)) | (Val::Bool(_), Val::Bool(_)) => true,
        _ => false,
    }
}

/// An equality keeps a row when both sides are the same non-NULL value,
/// drops it when both are values and one is NULL or they are of one type
/// and differ, and fails otherwise: a hash join finds the rows it keeps by
/// the key value, and checks the others (a failing key or a key of another
/// type) one by one.
pub proof fn lemma_key_out(x: Ev, y: Ev)
    ensures
        key_out(x, y) is Keep <==> x is Val && y == x && !(x->Val_0 is Null),
        key_out(x, y) is Drop <==> x is Val && y is Val && (x->Val_0 is Null || y->Val_0 is Null || (
        same_type(x->Val_0, y->Val_0) && x != y)),
{
}

/// The equality of a key over a left row and a key over a right row.
pub open spec fn eq_keys(kl: Expr, kr: Expr, n: nat) -> Expr {
    Expr::Cmp(Cmp::Eq, Box::new(kl), Box::new(shift(kr, n)))
}

pub proof fn lemma_eq_keys(kl: Expr, kr: Expr, a: Row, b: Row)
    requires
        cols_lt(kl, a.len()),
    ensures
        holds(eq_keys(kl, kr, a.len()), a + b) == key_out(ev(kl, a), ev(kr, b)),
{
    lemma_prefix(kl, a, b);
    lemma_shift(kr, a, b);
}

/// The left row `a` and a right row `b` whose keys do not drop the pair.
pub open spec fn key_pass(kl: Expr, kr: Expr) -> spec_fn(Row, Row) -> bool {
    |a: Row, b: Row| !(key_out(ev(kl, a), ev(kr, b)) is Drop)
}

/// The right rows that the left row `a` passes with.
pub open spec fn passing(kl: Expr, kr: Expr, a: Row) -> spec_fn(Row) -> bool {
    |b: Row| key_pass(kl, kr)(a, b)
}

/// A left row, then each right row it passes with.
pub open spec fn hash_pairs(kl: Expr, kr: Expr, r: Seq<Row>) -> spec_fn(Row) -> Seq<Row> {
    |a: Row| r.filter(passing(kl, kr, a)).map_values(after(a))
}

/// A hash join on `kl` (over the left rows) and `kr` (over the right rows).
pub open spec fn hash_join(kl: Expr, kr: Expr, l: Rel, r: Rel) -> Rel {
    Rel { good: l.good.flat_map(hash_pairs(kl, kr, r.good)), errs: l.errs.union(r.errs) }
}

pub proof fn lemma_hash_join_rows(kl: Expr, kr: Expr, l: Seq<Row>, r: Seq<Row>, n: nat)
    requires
        all_len(l, n),
        cols_lt(kl, n),
    ensures
        l.flat_map(pairs(r)).filter(passes(eq_keys(kl, kr, n))) == l.flat_map(
            hash_pairs(kl, kr, r),
        ),
{
    let eq = eq_keys(kl, kr, n);
    let f1 = |x: Row| pairs(r)(x).filter(passes(eq));
    lemma_flat_map_filter(l, pairs(r), passes(eq));
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] f1(l[i]) == hash_pairs(kl, kr, r)(
        l[i],
    ) by {
        let a = l[i];
        let moved = |x: Row| passes(eq)(after(a)(x));
        lemma_map_filter(r, after(a), passes(eq));
        assert forall|k: int| 0 <= k < r.len() implies #[trigger] moved(r[k]) == passing(kl, kr, a)(
            r[k],
        ) by {
            lemma_eq_keys(kl, kr, a, r[k]);
        }
        lemma_filter_ext(r, moved, passing(kl, kr, a));
    }
    lemma_flat_map_ext(l, f1, hash_pairs(kl, kr, r));
}

/// An equality mark over a cross product is a hash join.
pub proof fn lemma_hash_join(kl: Expr, kr: Expr, l: Plan, r: Plan, w: Map<nat, nat>)
    ensures
        cols_lt(kl, arity(l, w)) ==> forall|db: Db|
            db_wf(db) && db.widths == w ==> #[trigger] meaning(
                mark_of(eq_keys(kl, kr, arity(l, w)), cross_of(l, r)),
                db,
            ) == hash_join(kl, kr, meaning(l, db), meaning(r, db)),
{
    if cols_lt(kl, arity(l, w)) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] meaning(
            mark_of(eq_keys(kl, kr, arity(l, w)), cross_of(l, r)),
            db,
        ) == hash_join(kl, kr, meaning(l, db), meaning(r, db)) by {
            lemma_arity(l, db);
            lemma_hash_join_rows(kl, kr, meaning(l, db).good, meaning(r, db).good, arity(l, w));
        }
    }
}

/// The left rows that pass with the right row `b`.
pub open spec fn passing_left(kl: Expr, kr: Expr, b: Row) -> spec_fn(Row) -> bool {
    |a: Row| key_pass(kl, kr)(a, b)
}

/// The left rows that pass with a right row, then that row.
pub open spec fn hash_pairs_left(kl: Expr, kr: Expr, l: Seq<Row>) -> spec_fn(Row) -> Seq<Row> {
    |b: Row| l.filter(passing_left(kl, kr, b)).map_values(|a: Row| a + b)
}

/// A hash join may build on either side: by left rows or by right rows,
/// the same bag.
pub proof fn lemma_build_side(kl: Expr, kr: Expr, l: Seq<Row>, r: Seq<Row>)
    ensures
        bag_eq(l.flat_map(hash_pairs(kl, kr, r)), r.flat_map(hash_pairs_left(kl, kr, l))),
{
    let g = |x: Row, y: Row|
        if key_pass(kl, kr)(x, y) {
            seq![x + y]
        } else {
            Seq::<Row>::empty()
        };
    assert forall|x: Row| #[trigger] hash_pairs(kl, kr, r)(x) == r.flat_map(|y: Row| g(x, y)) by {
        lemma_filter_map_flat_map(r, passing(kl, kr, x), after(x), |y: Row| g(x, y));
    }
    assert forall|y: Row| #[trigger] hash_pairs_left(kl, kr, l)(y) == l.flat_map(|x: Row| g(x, y))
        by {
        lemma_filter_map_flat_map(l, passing_left(kl, kr, y), |a: Row| a + y, |x: Row| g(x, y));
    }
    lemma_transpose(l, r, hash_pairs(kl, kr, r), hash_pairs_left(kl, kr, l), g);
}

// ---------------------------------------------------------------- congruence
pub proof fn lemma_filter_congr(p: Expr, a: Rel, b: Rel)
    requires
        same(a, b),
    ensures
        same(filter(p, a), filter(p, b)),
        same(mark(p, a), mark(p, b)),
{
    lemma_bag_filter(a.good, b.good, keeps(p));
    lemma_bag_filter(a.good, b.good, passes(p));
    lemma_errs_over_bag(a.good, b.good, fails(p));
}

pub proof fn lemma_project_congr(es: Seq<Expr>, a: Rel, b: Rel)
    requires
        same(a, b),
    ensures
        same(project(es, a), project(es, b)),
{
    lemma_bag_filter(a.good, b.good, proj_ok(es));
    lemma_bag_map(a.good.filter(proj_ok(es)), b.good.filter(proj_ok(es)), proj_row(es));
    lemma_errs_over_bag(a.good, b.good, proj_errs(es));
}

pub proof fn lemma_cross_congr(l1: Rel, l2: Rel, r1: Rel, r2: Rel)
    requires
        same(l1, l2),
        same(r1, r2),
    ensures
        same(cross(l1, r1), cross(l2, r2)),
{
    lemma_bag_flat_map(l1.good, l2.good, pairs(r1.good));
    assert forall|i: int| 0 <= i < l2.good.len() implies bag_eq(
        #[trigger] pairs(r1.good)(l2.good[i]),
        pairs(r2.good)(l2.good[i]),
    ) by {
        lemma_bag_map(r1.good, r2.good, after(l2.good[i]));
    }
    lemma_flat_map_pointwise(l2.good, pairs(r1.good), pairs(r2.good));
    lemma_bag_trans(
        l1.good.flat_map(pairs(r1.good)),
        l2.good.flat_map(pairs(r1.good)),
        l2.good.flat_map(pairs(r2.good)),
    );
}

pub proof fn lemma_distinct_congr(a: Rel, b: Rel)
    requires
        same(a, b),
    ensures
        same(distinct(a), distinct(b)),
{
    lemma_bag_contains(a.good, b.good);
    lemma_dedup_bag(a.good, b.good);
}

/// A rewrite below a filter, mark, projection or DISTINCT, or on either
/// side of a cross product, is a rewrite of the whole.
pub proof fn lemma_equiv_congr(x: Plan, y: Plan, z: Plan, p: Expr, es: Seq<Expr>, w: Map<nat, nat>)
    ensures
        equiv(x, y, w) ==> equiv(filter_of(p, x), filter_of(p, y), w) && equiv(
            mark_of(p, x),
            mark_of(p, y),
            w,
        ) && equiv(project_of(es, x), project_of(es, y), w) && equiv(
            Plan::Distinct(Box::new(x)),
            Plan::Distinct(Box::new(y)),
            w,
        ) && equiv(cross_of(x, z), cross_of(y, z), w) && equiv(cross_of(z, x), cross_of(z, y), w),
{
    if equiv(x, y, w) {
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(filter_of(p, x), db),
            meaning(filter_of(p, y), db),
        ) by {
            lemma_filter_congr(p, meaning(x, db), meaning(y, db));
        }
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(mark_of(p, x), db),
            meaning(mark_of(p, y), db),
        ) by {
            lemma_filter_congr(p, meaning(x, db), meaning(y, db));
        }
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(project_of(es, x), db),
            meaning(project_of(es, y), db),
        ) by {
            lemma_project_congr(es, meaning(x, db), meaning(y, db));
        }
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(Plan::Distinct(Box::new(x)), db),
            meaning(Plan::Distinct(Box::new(y)), db),
        ) by {
            lemma_distinct_congr(meaning(x, db), meaning(y, db));
        }
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(cross_of(x, z), db),
            meaning(cross_of(y, z), db),
        ) by {
            let mz = meaning(z, db);
            lemma_bag_refl(mz.good);
            lemma_cross_congr(meaning(x, db), meaning(y, db), mz, mz);
        }
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(cross_of(z, x), db),
            meaning(cross_of(z, y), db),
        ) by {
            let mz = meaning(z, db);
            lemma_bag_refl(mz.good);
            lemma_cross_congr(mz, mz, meaning(x, db), meaning(y, db));
        }
    }
}

// ---------------------------------------------------------------- projections
/// The columns `m` of a row, as expressions.
pub open spec fn cols(m: Seq<nat>) -> Seq<Expr> {
    m.map_values(|i: nat| Expr::Col(i))
}

pub open spec fn all_lt(m: Seq<nat>, n: nat) -> bool {
    forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i] < n
}

/// The columns `m` of `row`.
pub open spec fn pick(m: Seq<nat>, row: Row) -> Row {
    m.map_values(|i: nat| row[i as int])
}

/// Column `i` of a row of the columns `m` of a row of `n` columns: an
/// index past `m` maps past `n`, so it is missing in both.
pub open spec fn at(m: Seq<nat>, n: nat) -> spec_fn(nat) -> nat {
    |i: nat|
        if i < m.len() {
            m[i as int]
        } else {
            (i - m.len() + n) as nat
        }
}

pub open spec fn renamed(es: Seq<Expr>, f: spec_fn(nat) -> nat) -> Seq<Expr> {
    es.map_values(|e: Expr| rename(e, f))
}

pub proof fn lemma_cols_row(m: Seq<nat>, row: Row)
    requires
        all_lt(m, row.len()),
    ensures
        proj_ok(cols(m))(row),
        proj_row(cols(m))(row) == pick(m, row),
        proj_errs(cols(m))(row) == ISet::<Fault>::empty(),
{
    let v = evs(cols(m), row);
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] v[i] == Ev::Val(row[m[i] as int]) by {}
    assert(evs_vals(v) =~= pick(m, row));
    assert(evs_errs(v) =~= ISet::<Fault>::empty());
}

/// An expression over the columns `m` of a row reads the row through
/// `at(m, n)`.
pub proof fn lemma_at(e: Expr, m: Seq<nat>, row: Row)
    requires
        all_lt(m, row.len()),
    ensures
        ev(rename(e, at(m, row.len())), row) == ev(e, pick(m, row)),
        forall|t: bool| #[trigger] test(rename(e, at(m, row.len())), row, t) == test(e, pick(m, row), t),
{
    let f = at(m, row.len());
    assert forall|i: nat| reads(e, i) implies #[trigger] moved(f, pick(m, row), row, i) by {}
    lemma_rename(e, f, pick(m, row), row);
}

pub proof fn lemma_at_all(es: Seq<Expr>, m: Seq<nat>, row: Row)
    requires
        all_lt(m, row.len()),
    ensures
        evs(renamed(es, at(m, row.len())), row) == evs(es, pick(m, row)),
{
    assert forall|i: int| 0 <= i < es.len() implies #[trigger] evs(renamed(es, at(m, row.len())), row)[i]
        == evs(es, pick(m, row))[i] by {
        lemma_at(es[i], m, row);
    }
    assert(evs(renamed(es, at(m, row.len())), row) =~= evs(es, pick(m, row)));
}

/// A projection of columns that are there: no row fails it.
pub proof fn lemma_cols_rows(m: Seq<nat>, s: Seq<Row>, n: nat)
    requires
        all_len(s, n),
        all_lt(m, n),
    ensures
        s.filter(proj_ok(cols(m))) == s,
        errs_over(s, proj_errs(cols(m))) == ISet::<Fault>::empty(),
        s.map_values(proj_row(cols(m))) == s.map_values(|row: Row| pick(m, row)),
{
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] proj_ok(cols(m))(s[i]) && proj_row(
        cols(m),
    )(s[i]) == pick(m, s[i]) && proj_errs(cols(m))(s[i]) == ISet::<Fault>::empty() by {
        lemma_cols_row(m, s[i]);
    }
    lemma_filter_all(s, proj_ok(cols(m)));
    assert(errs_over(s, proj_errs(cols(m))) =~= ISet::<Fault>::empty());
    assert(s.map_values(proj_row(cols(m))) =~= s.map_values(|row: Row| pick(m, row)));
}

pub proof fn lemma_project_cols_rows(es: Seq<Expr>, m: Seq<nat>, s: Seq<Row>, n: nat)
    requires
        all_len(s, n),
        all_lt(m, n),
    ensures
        s.map_values(proj_row(cols(m))).filter(proj_ok(es)).map_values(proj_row(es)) == s.filter(
            proj_ok(renamed(es, at(m, n))),
        ).map_values(proj_row(renamed(es, at(m, n)))),
        errs_over(s.map_values(proj_row(cols(m))), proj_errs(es)) == errs_over(
            s,
            proj_errs(renamed(es, at(m, n))),
        ),
{
    let es2 = renamed(es, at(m, n));
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] proj_row(cols(m))(s[i]) == pick(
        m,
        s[i],
    ) && evs(es2, s[i]) == evs(es, pick(m, s[i])) by {
        lemma_cols_row(m, s[i]);
        lemma_at_all(es, m, s[i]);
    }
    let pm = s.map_values(proj_row(cols(m)));
    lemma_map_filter(s, proj_row(cols(m)), proj_ok(es));
    let g = |row: Row| proj_ok(es)(proj_row(cols(m))(row));
    lemma_filter_ext(s, g, proj_ok(es2));
    let f1 = s.filter(proj_ok(es2));
    assert forall|i: int| 0 <= i < f1.len() implies #[trigger] proj_row(es)(proj_row(cols(m))(f1[i]))
        == proj_row(es2)(f1[i]) by {
        lemma_filter_contains(s, proj_ok(es2), f1[i]);
        assert(f1.contains(f1[i]));
        let j = choose|j: int| 0 <= j < s.len() && s[j] == f1[i];
        assert(s[j] == f1[i]);
    }
    assert(f1.map_values(proj_row(cols(m))).map_values(proj_row(es)) =~= f1.map_values(
        proj_row(es2),
    ));
    assert forall|x: Fault| errs_over(pm, proj_errs(es)).contains(x) implies #[trigger] errs_over(
        s,
        proj_errs(es2),
    ).contains(x) by {
        let i = choose|i: int| 0 <= i < pm.len() && #[trigger] proj_errs(es)(pm[i]).contains(x);
        assert(proj_errs(es2)(s[i]).contains(x));
    }
    assert forall|x: Fault| errs_over(s, proj_errs(es2)).contains(x) implies #[trigger] errs_over(
        pm,
        proj_errs(es),
    ).contains(x) by {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] proj_errs(es2)(s[i]).contains(x);
        assert(proj_errs(es)(pm[i]).contains(x));
    }
    assert(errs_over(pm, proj_errs(es)) =~= errs_over(s, proj_errs(es2)));
}

/// A projection over a projection of columns is one projection.
pub proof fn lemma_project_cols(es: Seq<Expr>, m: Seq<nat>, x: Plan, w: Map<nat, nat>)
    ensures
        all_lt(m, arity(x, w)) ==> equiv(
            project_of(es, project_of(cols(m), x)),
            project_of(renamed(es, at(m, arity(x, w))), x),
            w,
        ),
{
    if all_lt(m, arity(x, w)) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(project_of(es, project_of(cols(m), x)), db),
            meaning(project_of(renamed(es, at(m, arity(x, w))), x), db),
        ) by {
            let mx = meaning(x, db);
            lemma_arity(x, db);
            lemma_cols_rows(m, mx.good, arity(x, w));
            lemma_project_cols_rows(es, m, mx.good, arity(x, w));
            assert(mx.errs.union(ISet::<Fault>::empty()).union(
                errs_over(mx.good.map_values(proj_row(cols(m))), proj_errs(es)),
            ) =~= mx.errs.union(errs_over(mx.good, proj_errs(renamed(es, at(m, arity(x, w)))))));
        }
    }
}

/// A predicate over the columns `m` of the rows `s`, and the predicate
/// read through `at`: the same rows pass, with the same errors.
pub proof fn lemma_filter_cols_rows(p: Expr, m: Seq<nat>, s: Seq<Row>, n: nat)
    requires
        all_len(s, n),
        all_lt(m, n),
    ensures
        s.map_values(proj_row(cols(m))).filter(keeps(p)) == s.filter(keeps(rename(p, at(m, n)))).map_values(
            proj_row(cols(m)),
        ),
        s.map_values(proj_row(cols(m))).filter(passes(p)) == s.filter(
            passes(rename(p, at(m, n))),
        ).map_values(proj_row(cols(m))),
        errs_over(s.map_values(proj_row(cols(m))), fails(p)) == errs_over(
            s,
            fails(rename(p, at(m, n))),
        ),
{
    let p2 = rename(p, at(m, n));
    let pk = proj_row(cols(m));
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] holds(p2, s[i]) == holds(p, pk(s[i])) by {
        lemma_cols_row(m, s[i]);
        lemma_at(p, m, s[i]);
    }
    lemma_map_filter(s, pk, keeps(p));
    lemma_map_filter(s, pk, passes(p));
    let g1 = |row: Row| keeps(p)(pk(row));
    let g2 = |row: Row| passes(p)(pk(row));
    lemma_filter_ext(s, g1, keeps(p2));
    lemma_filter_ext(s, g2, passes(p2));
    let sm = s.map_values(pk);
    assert forall|e: Fault| errs_over(sm, fails(p)).contains(e) implies #[trigger] errs_over(
        s,
        fails(p2),
    ).contains(e) by {
        let i = choose|i: int| 0 <= i < sm.len() && #[trigger] fails(p)(sm[i]).contains(e);
        assert(fails(p2)(s[i]).contains(e));
    }
    assert forall|e: Fault| errs_over(s, fails(p2)).contains(e) implies #[trigger] errs_over(
        sm,
        fails(p),
    ).contains(e) by {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] fails(p2)(s[i]).contains(e);
        assert(fails(p)(sm[i]).contains(e));
    }
    assert(errs_over(sm, fails(p)) =~= errs_over(s, fails(p2)));
}

/// A filter over a projection of columns moves below it.
pub proof fn lemma_filter_cols(p: Expr, m: Seq<nat>, x: Plan, w: Map<nat, nat>)
    ensures
        all_lt(m, arity(x, w)) ==> equiv(
            filter_of(p, project_of(cols(m), x)),
            project_of(cols(m), filter_of(rename(p, at(m, arity(x, w))), x)),
            w,
        ),
{
    let n = arity(x, w);
    let p2 = rename(p, at(m, n));
    if all_lt(m, n) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(filter_of(p, project_of(cols(m), x)), db),
            meaning(project_of(cols(m), filter_of(p2, x)), db),
        ) by {
            let mx = meaning(x, db);
            let s = mx.good;
            lemma_arity(x, db);
            lemma_cols_rows(m, s, n);
            lemma_all_len_filter(s, keeps(p2), n);
            lemma_cols_rows(m, s.filter(keeps(p2)), n);
            lemma_filter_cols_rows(p, m, s, n);
            assert(mx.errs.union(ISet::<Fault>::empty()).union(
                errs_over(s.map_values(proj_row(cols(m))), fails(p)),
            ) =~= mx.errs.union(errs_over(s, fails(p2))).union(ISet::<Fault>::empty()));
        }
    }
}

/// A mark over a projection of columns moves below it.
pub proof fn lemma_mark_cols(p: Expr, m: Seq<nat>, x: Plan, w: Map<nat, nat>)
    ensures
        all_lt(m, arity(x, w)) ==> equiv(
            mark_of(p, project_of(cols(m), x)),
            project_of(cols(m), mark_of(rename(p, at(m, arity(x, w))), x)),
            w,
        ),
{
    let n = arity(x, w);
    let p2 = rename(p, at(m, n));
    if all_lt(m, n) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(mark_of(p, project_of(cols(m), x)), db),
            meaning(project_of(cols(m), mark_of(p2, x)), db),
        ) by {
            let mx = meaning(x, db);
            let s = mx.good;
            lemma_arity(x, db);
            lemma_cols_rows(m, s, n);
            lemma_all_len_filter(s, passes(p2), n);
            lemma_cols_rows(m, s.filter(passes(p2)), n);
            lemma_filter_cols_rows(p, m, s, n);
            assert(mx.errs.union(ISet::<Fault>::empty()) =~= mx.errs.union(ISet::<Fault>::empty()));
        }
    }
}

/// The columns `ml` of a left row, then the columns `mr` of a right row
/// that follows `n` left columns.
pub open spec fn cols2(ml: Seq<nat>, mr: Seq<nat>, n: nat) -> Seq<nat> {
    ml + mr.map_values(|j: nat| j + n)
}

pub proof fn lemma_cross_cols_rows(
    ml: Seq<nat>,
    mr: Seq<nat>,
    ls: Seq<Row>,
    rs: Seq<Row>,
    nl: nat,
    nr: nat,
)
    requires
        all_len(ls, nl),
        all_len(rs, nr),
        all_lt(ml, nl),
        all_lt(mr, nr),
    ensures
        ls.map_values(|row: Row| pick(ml, row)).flat_map(
            pairs(rs.map_values(|row: Row| pick(mr, row))),
        ) == ls.flat_map(pairs(rs)).map_values(|row: Row| pick(cols2(ml, mr, nl), row)),
{
    let m = cols2(ml, mr, nl);
    let (pl, pr, pm) = (
        |row: Row| pick(ml, row),
        |row: Row| pick(mr, row),
        |row: Row| pick(m, row),
    );
    lemma_map_flat_map(ls, pl, pairs(rs.map_values(pr)));
    lemma_flat_map_map(ls, pairs(rs), pm);
    let f1 = |a: Row| pairs(rs.map_values(pr))(pl(a));
    let f2 = |a: Row| pairs(rs)(a).map_values(pm);
    assert forall|i: int| 0 <= i < ls.len() implies #[trigger] f1(ls[i]) == f2(ls[i]) by {
        let a = ls[i];
        assert forall|k: int| 0 <= k < rs.len() implies #[trigger] pick(m, a + rs[k]) == pick(ml, a)
            + pick(mr, rs[k]) by {
            assert(pick(m, a + rs[k]) =~= pick(ml, a) + pick(mr, rs[k]));
        }
        assert(f1(a) =~= f2(a));
    }
    lemma_flat_map_ext(ls, f1, f2);
}

/// Projections of columns below a cross product are one above it.
pub proof fn lemma_cross_cols(ml: Seq<nat>, mr: Seq<nat>, l: Plan, r: Plan, w: Map<nat, nat>)
    ensures
        all_lt(ml, arity(l, w)) && all_lt(mr, arity(r, w)) ==> equiv(
            cross_of(project_of(cols(ml), l), project_of(cols(mr), r)),
            project_of(cols(cols2(ml, mr, arity(l, w))), cross_of(l, r)),
            w,
        ),
{
    let (nl, nr) = (arity(l, w), arity(r, w));
    let m = cols2(ml, mr, nl);
    if all_lt(ml, nl) && all_lt(mr, nr) {
        reveal_with_fuel(meaning, 2);
        assert forall|db: Db| db_wf(db) && db.widths == w implies #[trigger] same(
            meaning(cross_of(project_of(cols(ml), l), project_of(cols(mr), r)), db),
            meaning(project_of(cols(m), cross_of(l, r)), db),
        ) by {
            let (ls, rs) = (meaning(l, db).good, meaning(r, db).good);
            lemma_arity(l, db);
            lemma_arity(r, db);
            lemma_cols_rows(ml, ls, nl);
            lemma_cols_rows(mr, rs, nr);
            lemma_all_len_flat_map_pairs(ls, rs, nl, nr);
            assert(all_lt(m, nl + nr));
            lemma_cols_rows(m, ls.flat_map(pairs(rs)), nl + nr);
            lemma_cross_cols_rows(ml, mr, ls, rs, nl, nr);
            let (el, er) = (meaning(l, db).errs, meaning(r, db).errs);
            assert(el.union(ISet::<Fault>::empty()).union(er.union(ISet::<Fault>::empty())) =~= el.union(
                er,
            ).union(ISet::<Fault>::empty()));
        }
    }
}

} // verus!
