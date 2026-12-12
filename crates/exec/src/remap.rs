//! Rebind an expression to a different alias order. The source layout is
//! indexed by FROM occurrence, never catalog id. Values are not coerced.
use crate::expr::*;
use crate::join::pred_total;
#[cfg(verus_keep_ghost)]
use crate::join::{conj_spec, pred_total_spec};
#[cfg(verus_keep_ghost)]
use crate::lplan::lower;
#[cfg(verus_keep_ghost)]
use clank_spec::rewrite::*;
use clank_spec::ColType;
#[cfg(verus_keep_ghost)]
use clank_spec::Val;
use vstd::prelude::*;

verus! {

pub open spec fn slots(m: Seq<usize>) -> spec_fn(nat) -> nat {
    |i: nat| m[i as int] as nat
}

/// Preserve both the logical plan expression and the actual evaluator's
/// first error, which is more specific than the logical set of errors.
/// Only columns this expression reads need to be present in the new row.
pub open spec fn renamed_expr(e: Expr, out: Expr, m: Seq<usize>) -> bool {
    &&& cols_lt(lower(e), m.len())
    &&& lower(out) == rename(lower(e), slots(m))
    &&& forall|a: Seq<Val>, b: Seq<Val>| #[trigger] moves(lower(e), slots(m), a, b)
        ==> eval(out, b) == eval(e, a)
}

proof fn unary(op: UnOp, x: Expr, y: Expr, m: Seq<usize>)
    requires renamed_expr(x, y, m),
    ensures renamed_expr(Expr::Unary(op, Box::new(x)), Expr::Unary(op, Box::new(y)), m),
{
    let e = Expr::Unary(op, Box::new(x));
    let out = Expr::Unary(op, Box::new(y));
    reveal_with_fuel(rename, 2);
    reveal_with_fuel(reads, 2);
    assert forall|i: nat| #[trigger] reads(lower(e), i) implies i < m.len() by {
        assert(reads(lower(x), i));
    }
    assert forall|a: Seq<Val>, b: Seq<Val>| #[trigger] moves(lower(e), slots(m), a, b)
        implies eval(out, b) == eval(e, a) by {
        assert(moves(lower(x), slots(m), a, b));
    }
}

proof fn binary(op: BinOp, x: Expr, y: Expr, u: Expr, v: Expr, m: Seq<usize>)
    requires renamed_expr(x, y, m), renamed_expr(u, v, m),
    ensures renamed_expr(Expr::Binary(op, Box::new(x), Box::new(u)), Expr::Binary(op, Box::new(y), Box::new(v)), m),
{
    let e = Expr::Binary(op, Box::new(x), Box::new(u));
    let out = Expr::Binary(op, Box::new(y), Box::new(v));
    assert forall|i: nat| #[trigger] reads(lower(e), i) implies i < m.len() by {
        assert(reads(lower(x), i) || reads(lower(u), i));
    }
    assert forall|a: Seq<Val>, b: Seq<Val>| #[trigger] moves(lower(e), slots(m), a, b)
        implies eval(out, b) == eval(e, a) by {
        assert(moves(lower(x), slots(m), a, b));
        assert(moves(lower(u), slots(m), a, b));
        assert(eval(y, b) == eval(x, a));
        assert(eval(v, b) == eval(u, a));
    }
}

/// Map each source column to a supplied target slot. This primitive also
/// supports non-bijective maps. Require `check_layout` for join reordering.
fn remap(e: &Expr, map: &[usize]) -> (r: Option<Expr>)
    ensures r matches Some(x) ==> renamed_expr(*e, x, map@),
    decreases e,
{
    match e {
        Expr::Col(i) => {
            if *i >= map.len() { return None; }
            let out = Expr::Col(map[*i]);
            proof {
                assert forall|j: nat| #[trigger] reads(lower(*e), j) implies j < map.len() by {}
                assert forall|a: Seq<Val>, b: Seq<Val>| #[trigger] moves(lower(*e), slots(map@), a, b)
                    implies eval(out, b) == eval(*e, a) by {
                    assert(moved(slots(map@), a, b, *i as nat));
                }
            }
            Some(out)
        },
        Expr::Lit(v) => {
            proof {
                assert forall|j: nat| #[trigger] reads(lower(*e), j) implies j < map.len() by {}
            }
            Some(Expr::Lit(v.clone_value()))
        },
        Expr::Unary(op, x) => {
            let y = remap(x, map)?;
            proof { unary(*op, **x, y, map@); }
            Some(Expr::Unary(*op, Box::new(y)))
        },
        Expr::Binary(op, x, u) => {
            let y = remap(x, map)?;
            let v = remap(u, map)?;
            proof { binary(*op, **x, y, **u, v, map@); }
            Some(Expr::Binary(*op, Box::new(y), Box::new(v)))
        },
    }
}

/// Check both directions, including aliases with zero columns.
pub open spec fn left_inverse(f: Seq<usize>, g: Seq<usize>) -> bool {
    &&& f.len() == g.len()
    &&& forall|i: int| 0 <= i < f.len() ==>
        (#[trigger] f[i] < g.len() && g[f[i] as int] == i)
}

fn check_inverse(f: &[usize], g: &[usize]) -> (ok: bool)
    ensures ok ==> left_inverse(f@, g@),
{
    if f.len() != g.len() { return false; }
    let mut i = 0;
    while i < f.len()
        invariant
            f.len() == g.len(),
            i <= f.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] f@[k] < g.len() && g@[f@[k] as int] == k),
        decreases f.len() - i,
    {
        if f[i] >= g.len() || g[f[i]] != i { return false; }
        i += 1;
    }
    true
}

pub open spec fn block(src: Seq<usize>, dst: Seq<usize>, to: Seq<usize>, map: Seq<usize>, i: int) -> bool {
    let j = to[i] as int;
    &&& src[i] <= src[i + 1] <= map.len()
    &&& dst[j] <= dst[j + 1] <= map.len()
    &&& src[i + 1] - src[i] == dst[j + 1] - dst[j]
    &&& forall|c: int| src[i] <= c < src[i + 1] ==> #[trigger] map[c] == dst[j] + (c - src[i])
}

/// The source and destination offsets end at the full row width.
/// `order` maps new FROM positions to old ones. `to` is its inverse.
/// `map` maps old columns to new ones. `back` is its inverse.
pub open spec fn layout(src: Seq<usize>, dst: Seq<usize>, order: Seq<usize>, to: Seq<usize>,
    map: Seq<usize>, back: Seq<usize>) -> bool {
    &&& left_inverse(order, to) && left_inverse(to, order)
    &&& left_inverse(map, back) && left_inverse(back, map)
    &&& src.len() == order.len() + 1 && dst.len() == src.len()
    &&& src[0] == 0 && dst[0] == 0
    &&& src.last() == map.len() && dst.last() == map.len()
    &&& forall|i: int| 0 <= i < to.len() ==> #[trigger] block(src, dst, to, map, i)
}

/// Validate an untrusted layout in time linear in the layout size.
/// It cannot omit aliases, mix columns or reorder columns within an alias.
pub fn check_layout(src: &[usize], dst: &[usize], order: &[usize], to: &[usize],
    map: &[usize], back: &[usize]) -> (ok: bool)
    ensures ok ==> layout(src@, dst@, order@, to@, map@, back@),
{
    if !check_inverse(order, to) || !check_inverse(to, order)
        || !check_inverse(map, back) || !check_inverse(back, map) { return false; }
    if src.is_empty() || src.len() != dst.len() || src.len() - 1 != order.len() { return false; }
    if src[0] != 0 || dst[0] != 0 || src[order.len()] != map.len() || dst[order.len()] != map.len() { return false; }
    let mut i = 0;
    while i < to.len()
        invariant
            i <= to.len(),
            left_inverse(to@, order@),
            src.len() == to.len() + 1, dst.len() == src.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] block(src@, dst@, to@, map@, k),
        decreases to.len() - i,
    {
        let j = to[i];
        let (a, b) = (src[i], src[i + 1]);
        let (x, y) = (dst[j], dst[j + 1]);
        if a > b || b > map.len() || x > y || y > map.len() || b - a != y - x { return false; }
        let mut c = a;
        while c < b
            invariant
                a <= c <= b <= map.len(),
                x <= y <= map.len(), b - a == y - x,
                forall|k: int| a <= k < c ==> #[trigger] map@[k] == x + (k - a),
            decreases b - c,
        {
            if map[c] != x + (c - a) { return false; }
            c += 1;
        }
        assert(block(src@, dst@, to@, map@, i as int));
        i += 1;
    }
    assert(src@[order.len() as int] == src@.last());
    assert(dst@[order.len() as int] == dst@.last());
    true
}

proof fn find_src(src: Seq<usize>, c: nat, end: int) -> (i: int)
    requires 0 <= end < src.len(), src[0] <= c < src[end],
    ensures 0 <= i < end, src[i] <= c < src[i + 1],
    decreases end,
{
    if src[end - 1] <= c {
        end - 1
    } else {
        find_src(src, c, end - 1)
    }
}

/// Each source alias contributes the same row at its target position.
/// Check both the evaluator and the logical expression used by `Planned`.
pub proof fn lemma_layout_eval(e: Expr, out: Expr, src: Seq<usize>, dst: Seq<usize>,
    order: Seq<usize>, to: Seq<usize>, map: Seq<usize>, back: Seq<usize>, a: Seq<Val>, b: Seq<Val>)
    requires
        layout(src, dst, order, to, map, back),
        renamed_expr(e, out, map),
        a.len() == src.last(), b.len() == dst.last(),
        forall|i: int| 0 <= i < to.len() ==>
            #[trigger] a.subrange(src[i] as int, src[i + 1] as int) ==
            b.subrange(dst[to[i] as int] as int, dst[to[i] as int + 1] as int),
    ensures
        eval(out, b) == eval(e, a),
        clank_spec::plan::ev(lower(out), b) == clank_spec::plan::ev(lower(e), a),
        forall|t: bool| #[trigger] clank_spec::plan::test(lower(out), b, t) == clank_spec::plan::test(lower(e), a, t),
{
    assert forall|c: nat| reads(lower(e), c) implies #[trigger] moved(slots(map), a, b, c) by {
        assert(c < map.len());
        assert(src[to.len() as int] == src.last());
        let i = find_src(src, c, to.len() as int);
        assert(i < to.len());
        assert(block(src, dst, to, map, i));
        let j = to[i] as int;
        let x = a.subrange(src[i] as int, src[i + 1] as int);
        let y = b.subrange(dst[j] as int, dst[j + 1] as int);
        assert(x == y);
        assert(x[c - src[i]] == a[c as int]);
        assert(map[c as int] == dst[j] + (c - src[i]));
        assert(y[c - src[i]] == b[map[c as int] as int]);
    }
    assert(moves(lower(e), slots(map), a, b));
    lemma_rename(lower(e), slots(map), a, b);
}

/// Two combined rows formed from the same source row at each alias.
pub open spec fn same_inputs(src: Seq<usize>, dst: Seq<usize>, to: Seq<usize>,
    a: Seq<Val>, b: Seq<Val>) -> bool {
    &&& a.len() == src.last() && b.len() == dst.last()
    &&& forall|i: int| 0 <= i < to.len() ==>
        #[trigger] a.subrange(src[i] as int, src[i + 1] as int) ==
        b.subrange(dst[to[i] as int] as int, dst[to[i] as int + 1] as int)
}

/// Stage routing with no trusted indexing. check_layout certifies the
/// resulting maps and rejects skipped, repeated or out-of-range aliases.
struct Routing {
    _dst: Ghost<Seq<usize>>,
    _to: Ghost<Seq<usize>>,
    map: Vec<usize>,
    back: Vec<usize>,
}

fn blank(len: usize) -> (r: Option<Vec<usize>>)
    ensures r matches Some(v) ==> v@.len() == len,
{
    let mut v = Vec::new();
    if v.try_reserve_exact(len).is_err() { return None; }
    while v.len() < len
        invariant v@.len() <= len,
        decreases len - v.len(),
    {
        v.push(0);
    }
    Some(v)
}

fn routing(src: &[usize], order: &[usize], width: usize) -> (r: Option<Routing>)
    ensures r matches Some(l) ==> {
        &&& layout(src@, l._dst@, order@, l._to@, l.map@, l.back@)
        &&& l.map@.len() == width
    },
{
    let n = order.len();
    if src.is_empty() || src.len() - 1 != n || src[n] != width { return None; }
    let mut dst = Vec::new();
    let mut back = Vec::new();
    if dst.try_reserve_exact(src.len()).is_err() || back.try_reserve_exact(width).is_err() { return None; }
    let mut to = blank(n)?;
    let mut map = blank(width)?;
    dst.push(0);
    let mut i = 0;
    while i < n
        invariant
            i <= n == order.len(), n + 1 == src.len(),
            to@.len() == n, map@.len() == width,
            dst@.len() == i + 1, back@.len() <= width,
        decreases n - i,
    {
        let j = order[i];
        if j >= n { return None; }
        to.set(j, i);
        let mut c = src[j];
        let end = src[j + 1];
        if c > end || end > width { return None; }
        while c < end
            invariant c <= end <= width, map@.len() == width, back@.len() <= width,
            decreases end - c,
        {
            if back.len() == width { return None; }
            map.set(c, back.len());
            back.push(c);
            c += 1;
        }
        dst.push(back.len());
        i += 1;
    }
    if !check_layout(src, dst.as_slice(), order, to.as_slice(), map.as_slice(), back.as_slice()) { return None; }
    Some(Routing { _dst: Ghost(dst@), _to: Ghost(to@), map, back })
}

pub open spec fn new_types(types: Seq<ColType>, back: Seq<usize>) -> Seq<ColType> {
    back.map_values(|i: usize| types[i as int])
}

fn reordered(types: &[ColType], back: &[usize]) -> (r: Option<Vec<ColType>>)
    ensures r matches Some(v) ==> v@ == new_types(types@, back@),
{
    let mut v = Vec::new();
    if v.try_reserve_exact(back.len()).is_err() { return None; }
    let mut i = 0;
    while i < back.len()
        invariant
            i <= back.len(), v@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] v@[k] == types@[back@[k] as int],
        decreases back.len() - i,
    {
        let j = back[i];
        if j >= types.len() { return None; }
        v.push(types[j]);
        i += 1;
    }
    assert(v@ =~= new_types(types@, back@));
    Some(v)
}

/// A total conjunction has only total conjuncts, including under nested
/// AND. The live planner classifies each flattened conjunct separately.
pub open spec fn total(e: Expr, types: Seq<ColType>) -> bool {
    &&& pred_total_spec(e, types)
    &&& forall|i: int| 0 <= i < conj_spec(e).len() ==> pred_total_spec(#[trigger] conj_spec(e)[i], types)
}

proof fn lemma_total(e: Expr, types: Seq<ColType>)
    requires pred_total_spec(e, types),
    ensures total(e, types),
    decreases e,
{
    if let Expr::Binary(BinOp::And, a, b) = e {
        assert(pred_total_spec(*a, types) && pred_total_spec(*b, types));
        lemma_total(*a, types);
        lemma_total(*b, types);
        let x = conj_spec(*a);
        let y = conj_spec(*b);
        assert forall|i: int| 0 <= i < conj_spec(e).len() implies
            pred_total_spec(#[trigger] conj_spec(e)[i], types) by {
            if i < x.len() {
                assert(conj_spec(e)[i] == x[i]);
            } else {
                assert(conj_spec(e)[i] == y[i - x.len()]);
            }
        }
    }
}

/// The original ON clauses in occurrence order, each paired with its
/// available prefix width. WHERE is last and sees the whole input.
pub open spec fn clauses(ons: Seq<Option<Expr>>, pred: Option<Expr>, src: Seq<usize>,
    n: int) -> Seq<(Expr, usize)>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        let earlier = clauses(ons, pred, src, n - 1);
        let last = if n <= ons.len() { ons[n - 1] } else { pred };
        match last {
            None => earlier,
            Some(e) => earlier.push((e, if n <= ons.len() { src[n] } else { src.last() })),
        }
    }
}

pub open spec fn rebound(original: Seq<(Expr, usize)>, out: Seq<Expr>, types: Seq<ColType>,
    target: Seq<ColType>, map: Seq<usize>) -> bool {
    &&& original.len() == out.len()
    &&& forall|i: int| 0 <= i < out.len() ==> {
        &&& renamed_expr(original[i].0, #[trigger] out[i], map)
        &&& original[i].1 <= types.len()
        &&& total(original[i].0, types.take(original[i].1 as int))
        &&& total(out[i], target)
    }
}

fn collect(ons: &[Option<Expr>], pred: &Option<Expr>, types: &[ColType], src: &[usize],
    target: &[ColType], map: &[usize]) -> (r: Option<Vec<Expr>>)
    requires src.len() == ons.len() + 1,
    ensures r matches Some(out) ==>
        rebound(clauses(ons@, *pred, src@, src.len() as int), out@, types@, target@, map@),
{
    let mut out: Vec<Expr> = Vec::new();
    if out.try_reserve_exact(src.len()).is_err() { return None; }
    let mut i = 0;
    while i < src.len()
        invariant
            i <= src.len() == ons.len() + 1,
            out@.len() <= i,
            rebound(clauses(ons@, *pred, src@, i as int), out@, types@, target@, map@),
        decreases src.len() - i,
    {
        let (clause, width) = if i < ons.len() {
            (&ons[i], src[i + 1])
        } else {
            assert(src@[i as int] == src@.last());
            (pred, src[i])
        };
        let ghost prior = clauses(ons@, *pred, src@, i as int);
        let ghost after = clauses(ons@, *pred, src@, i + 1);
        if let Some(e) = clause {
            assert(after == prior.push((*e, width)));
            if width > types.len() { return None; }
            let prefix = vstd::slice::slice_subrange(types, 0, width);
            if !pred_total(e, prefix) { return None; }
            let x = remap(e, map)?;
            if !pred_total(&x, target) { return None; }
            let ghost before = out@;
            out.push(x);
            proof {
                assert(prefix@ =~= types@.take(width as int));
                lemma_total(*e, prefix@);
                lemma_total(x, target@);
                assert forall|k: int| 0 <= k < out@.len() implies {
                    &&& renamed_expr(after[k].0, #[trigger] out@[k], map@)
                    &&& after[k].1 <= types.len()
                    &&& total(after[k].0, types@.take(after[k].1 as int))
                    &&& total(out@[k], target@)
                } by {
                    if k < before.len() {
                        assert(before[k] == out@[k] && prior[k] == after[k]);
                    } else {
                        assert(after[k] == (*e, width));
                    }
                }
            }
        } else {
            assert(after == prior);
        }
        i += 1;
    }
    Some(out)
}

pub open spec fn predicate_plan(ons: Seq<Option<Expr>>, pred: Option<Expr>, types: Seq<ColType>,
    src: Seq<usize>, order: Seq<usize>, out: Seq<Expr>, dst: Seq<usize>, to: Seq<usize>,
    map: Seq<usize>, back: Seq<usize>) -> bool {
    let original = clauses(ons, pred, src, src.len() as int);
    &&& ons.len() == order.len() > 0 && ons[0] is None
    &&& types.len() == map.len()
    &&& layout(src, dst, order, to, map, back)
    &&& rebound(original, out, types, new_types(types, back), map)
    &&& forall|i: int, a: Seq<Val>, b: Seq<Val>| 0 <= i < out.len()
        && #[trigger] same_inputs(src, dst, to, a, b) ==> {
            &&& eval(#[trigger] out[i], b) == eval(original[i].0, a)
            &&& clank_spec::plan::ev(lower(out[i]), b) == clank_spec::plan::ev(lower(original[i].0), a)
            &&& forall|t: bool| #[trigger] clank_spec::plan::test(lower(out[i]), b, t)
                == clank_spec::plan::test(lower(original[i].0), a, t)
        }
}

/// Rebind a scalar COUNT(*) inner-join input. The caller establishes the
/// consumer and join kinds, source schema and that each clause is supplied.
/// No trust is placed in the proposed order. None retains the original plan.
pub fn checked_predicates(ons: &[Option<Expr>], pred: &Option<Expr>, types: &[ColType],
    src: &[usize], order: &[usize]) -> (r: Option<Vec<Expr>>)
    ensures
        r matches Some(out) ==> exists|dst: Seq<usize>, to: Seq<usize>, map: Seq<usize>, back: Seq<usize>|
            #[trigger] predicate_plan(ons@, *pred, types@, src@, order@, out@, dst, to, map, back),
{
    if ons.len() != order.len() || ons.is_empty() || ons[0].is_some() { return None; }
    let routing = routing(src, order, types.len())?;
    let target = reordered(types, routing.back.as_slice())?;
    let out = collect(ons, pred, types, src, target.as_slice(), routing.map.as_slice())?;
    proof {
        let dst = routing._dst@;
        let to = routing._to@;
        let map = routing.map@;
        let back = routing.back@;
        let original = clauses(ons@, *pred, src@, src.len() as int);
        assert forall|i: int, a: Seq<Val>, b: Seq<Val>| 0 <= i < out.len()
            && #[trigger] same_inputs(src@, dst, to, a, b) implies {
                &&& eval(#[trigger] out@[i], b) == eval(original[i].0, a)
                &&& clank_spec::plan::ev(lower(out@[i]), b) == clank_spec::plan::ev(lower(original[i].0), a)
                &&& forall|t: bool| #[trigger] clank_spec::plan::test(lower(out@[i]), b, t)
                    == clank_spec::plan::test(lower(original[i].0), a, t)
            } by {
            lemma_layout_eval(original[i].0, out@[i], src@, dst, order@, to, map, back, a, b);
        }
        assert(predicate_plan(ons@, *pred, types@, src@, order@, out@, dst, to, map, back));
    }
    Some(out)
}

}

#[cfg(test)]
mod tests;
