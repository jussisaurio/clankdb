//! Aggregation with GROUP BY and DISTINCT aggregates. Without GROUP BY there
//! is exactly one group.
//!
//! * `group_agg_spec` IS the semantics: a left fold over the scanned rows.
//!   Per row: WHERE (only TRUE keeps it), then the argument list left to
//!   right (its first `nkeys` values are the group key), then every
//!   aggregate of the row's group in order. The first error in row order
//!   wins. Groups appear in first-occurrence order and are finished in that
//!   order (the first finish error wins).
//! * DISTINCT: an aggregate keeps the values it has taken. It skips NULL and
//!   a value it has already taken; any other value goes to the accumulator
//!   and is recorded.
//! * `lemma_group_scalar`: without GROUP BY and DISTINCT, the result is the
//!   one row that `scalar_agg_spec` computes.
//! * `lemma_group_merge`: within the capacity bound, folding `r1 ++ r2`
//!   equals merging the folds of `r1` and `r2`, and the first error (in row
//!   order) is the same error. This holds for DISTINCT too: a value accepted
//!   once is accepted from every state (`lemma_step_err`), so skipping it in
//!   one morsel and taking it in another cannot change an error.
//! * `group_agg_leaves` / `group_agg_rows`: the morsel-parallel driver,
//!   proven equal to the spec. Morsels run through `par_map` and merge in
//!   scan order. Each row does one hash lookup of its key; a key is copied
//!   only when its group is new.
use crate::agg::*;
use crate::expr::*;
use crate::join::*;
use crate::par::*;
use crate::scalar::*;
use crate::select::*;
use crate::vector::*;
use clank_spec::*;
use clank_store::*;
use vstd::prelude::*;

verus! {

/// `SELECT k.., f1(..), .. FROM .. WHERE pred GROUP BY k..`. The argument
/// list starts with the `nkeys` group-key expressions, and the calls index
/// into it. `nkeys == 0` is aggregation without GROUP BY.
pub struct GroupAgg {
    pub pred: Option<Expr>,
    pub args: Vec<Expr>,
    pub nkeys: usize,
    pub calls: Vec<AggCall>,
}

pub ghost struct GroupQ {
    pub pred: Option<Expr>,
    pub args: Seq<Expr>,
    pub nkeys: int,
    pub cs: Seq<AggCall>,
}

impl GroupAgg {
    pub open spec fn q(&self) -> GroupQ {
        GroupQ { pred: self.pred, args: self.args@, nkeys: self.nkeys as int, cs: self.calls@ }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.nkeys <= self.args@.len()
        &&& forall|i: int| 0 <= i < self.calls@.len() ==> call_wf(#[trigger] self.calls@[i], self.args@.len() as int)
    }

    /// `wf`, checked at run time.
    pub fn check_wf(&self) -> (b: bool)
        ensures
            b == self.wf(),
    {
        if self.nkeys > self.args.len() {
            return false;
        }
        let mut i: usize = 0;
        while i < self.calls.len()
            invariant
                i <= self.calls@.len(),
                self.nkeys <= self.args@.len(),
                forall|j: int| 0 <= j < i ==> call_wf(#[trigger] self.calls@[j], self.args@.len() as int),
            decreases self.calls@.len() - i,
        {
            if let Some(k) = self.calls[i].arg {
                if k >= self.args.len() {
                    assert(!call_wf(self.calls@[i as int], self.args@.len() as int));
                    return false;
                }
            }
            i += 1;
        }
        true
    }
}

// ===================================================================
// Semantics
// ===================================================================

/// One aggregate in one group: its accumulator and, for DISTINCT, the
/// values it has taken (in first-occurrence order).
pub ghost struct CallAbs {
    pub st: AggAbs,
    pub seen: Seq<Val>,
}

/// Feed one value to an aggregate.
pub open spec fn call_step(c: AggCall, s: CallAbs, v: Val) -> Result<CallAbs, EvalError> {
    if c.distinct && (v is Null || s.seen.contains(v)) {
        Ok(s)
    } else {
        match agg_step(c.f, s.st, v) {
            Err(e) => Err(e),
            Ok(t) => Ok(
                CallAbs {
                    st: t,
                    seen: if c.distinct {
                        s.seen.push(v)
                    } else {
                        s.seen
                    },
                },
            ),
        }
    }
}

/// Feed one row (argument values `vs`) to the aggregates `0..k` of a group,
/// in order; the first error wins.
pub open spec fn grp_step(cs: Seq<AggCall>, g: Seq<CallAbs>, vs: Seq<Val>, k: int) -> Result<
    Seq<CallAbs>,
    EvalError,
>
    decreases k,
{
    if k <= 0 {
        Ok(Seq::empty())
    } else {
        match grp_step(cs, g, vs, k - 1) {
            Err(e) => Err(e),
            Ok(p) => match call_step(cs[k - 1], g[k - 1], call_arg(cs[k - 1], vs)) {
                Err(e) => Err(e),
                Ok(s) => Ok(p.push(s)),
            },
        }
    }
}

pub open spec fn call_init() -> CallAbs {
    CallAbs { st: agg_init(), seen: Seq::empty() }
}

pub open spec fn grp_init(cs: Seq<AggCall>) -> Seq<CallAbs> {
    Seq::new(cs.len(), |i: int| call_init())
}

/// The groups so far: the keys in first-occurrence order, and each key's
/// aggregates.
pub ghost struct TblAbs {
    pub keys: Seq<Seq<Val>>,
    pub grp: Map<Seq<Val>, Seq<CallAbs>>,
}

pub open spec fn push_key(ks: Seq<Seq<Val>>, k: Seq<Val>) -> Seq<Seq<Val>> {
    if ks.contains(k) {
        ks
    } else {
        ks.push(k)
    }
}

/// The aggregates of group `k` (initial if the group is new).
pub open spec fn tbl_get(cs: Seq<AggCall>, t: TblAbs, k: Seq<Val>) -> Seq<CallAbs> {
    if t.grp.dom().contains(k) {
        t.grp[k]
    } else {
        grp_init(cs)
    }
}

/// No rows yet. Without GROUP BY there is one group (key `[]`) already.
pub open spec fn tbl_init(q: GroupQ) -> TblAbs {
    if q.nkeys == 0 {
        TblAbs {
            keys: seq![Seq::<Val>::empty()],
            grp: Map::<Seq<Val>, Seq<CallAbs>>::empty().insert(Seq::<Val>::empty(), grp_init(q.cs)),
        }
    } else {
        TblAbs { keys: Seq::empty(), grp: Map::empty() }
    }
}

/// One row: WHERE (only TRUE keeps it), the arguments (the key first), then
/// the aggregates of the row's group.
pub open spec fn tbl_row(q: GroupQ, t: TblAbs, row: Seq<Val>) -> Result<TblAbs, EvalError> {
    match pred_holds(q.pred, row) {
        Err(e) => Err(e),
        Ok(false) => Ok(t),
        Ok(true) => match eval_list(q.args, row) {
            Err(e) => Err(e),
            Ok(vs) => {
                let key = vs.take(q.nkeys);
                match grp_step(q.cs, tbl_get(q.cs, t, key), vs, q.cs.len() as int) {
                    Err(e) => Err(e),
                    Ok(g) => Ok(TblAbs { keys: push_key(t.keys, key), grp: t.grp.insert(key, g) }),
                }
            },
        },
    }
}

/// Left fold of `tbl_row` from `t`; the first error (in row order) wins.
pub open spec fn tbl_rows_from(q: GroupQ, t: TblAbs, rows: Seq<Seq<Val>>) -> Result<TblAbs, EvalError>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok(t)
    } else {
        match tbl_rows_from(q, t, rows.drop_last()) {
            Err(e) => Err(e),
            Ok(u) => tbl_row(q, u, rows.last()),
        }
    }
}

/// Finish the aggregates of one group, left to right.
pub open spec fn grp_finish(cs: Seq<AggCall>, g: Seq<CallAbs>) -> Result<Seq<Val>, EvalError> {
    calls_finish(cs, g.map_values(|c: CallAbs| c.st), cs.len() as int)
}

/// Finish groups `0..k` in first-occurrence order. Each output row is the
/// key followed by the aggregates; the first error wins.
pub open spec fn tbl_finish(cs: Seq<AggCall>, t: TblAbs, k: int) -> Result<Seq<Seq<Val>>, EvalError>
    decreases k,
{
    if k <= 0 {
        Ok(Seq::empty())
    } else {
        match tbl_finish(cs, t, k - 1) {
            Err(e) => Err(e),
            Ok(p) => match grp_finish(cs, t.grp[t.keys[k - 1]]) {
                Err(e) => Err(e),
                Ok(out) => Ok(p.push(t.keys[k - 1] + out)),
            },
        }
    }
}

/// THE semantics of an aggregation (with or without GROUP BY) over `rows`:
/// one output row per group, in first-occurrence order.
pub open spec fn group_agg_spec(q: GroupQ, rows: Seq<Seq<Val>>) -> Result<Seq<Seq<Val>>, EvalError> {
    match tbl_rows_from(q, tbl_init(q), rows) {
        Err(e) => Err(e),
        Ok(t) => tbl_finish(q.cs, t, t.keys.len() as int),
    }
}

// ===================================================================
// Merging (the morsel combine step)
// ===================================================================

/// Feed `vs` to one aggregate, in order.
pub open spec fn seen_fold(c: AggCall, a: CallAbs, vs: Seq<Val>) -> Result<CallAbs, EvalError>
    decreases vs.len(),
{
    if vs.len() == 0 {
        Ok(a)
    } else {
        match seen_fold(c, a, vs.drop_last()) {
            Err(e) => Err(e),
            Ok(t) => call_step(c, t, vs.last()),
        }
    }
}

/// Merge a later state `b` into `a`: a plain aggregate merges the
/// accumulators; a DISTINCT one takes `b`'s values, in order.
pub open spec fn call_merge(c: AggCall, a: CallAbs, b: CallAbs) -> CallAbs {
    if c.distinct {
        seen_fold(c, a, b.seen)->Ok_0
    } else {
        CallAbs { st: agg_merge(c.f, a.st, b.st)->Ok_0, seen: a.seen }
    }
}

pub open spec fn grp_merge(cs: Seq<AggCall>, a: Seq<CallAbs>, b: Seq<CallAbs>) -> Seq<CallAbs> {
    Seq::new(cs.len(), |i: int| call_merge(cs[i], a[i], b[i]))
}

/// `ks` followed by the keys of `new` it does not have, in order.
pub open spec fn add_keys(ks: Seq<Seq<Val>>, new: Seq<Seq<Val>>) -> Seq<Seq<Val>>
    decreases new.len(),
{
    if new.len() == 0 {
        ks
    } else {
        push_key(add_keys(ks, new.drop_last()), new.last())
    }
}

/// Merge the groups of a later table `b` into `a`.
pub open spec fn tbl_merge(cs: Seq<AggCall>, a: TblAbs, b: TblAbs) -> TblAbs {
    TblAbs {
        keys: add_keys(a.keys, b.keys),
        grp: Map::new(
            a.grp.dom().union(b.grp.dom()),
            |k: Seq<Val>|
                if !b.grp.dom().contains(k) {
                    a.grp[k]
                } else if a.grp.dom().contains(k) {
                    grp_merge(cs, a.grp[k], b.grp[k])
                } else {
                    b.grp[k]
                },
        ),
    }
}

/// The table restricted to its first `j` keys.
pub open spec fn tbl_prefix(t: TblAbs, j: int) -> TblAbs {
    TblAbs { keys: t.keys.take(j), grp: Map::new(t.keys.take(j).to_set(), |k: Seq<Val>| t.grp[k]) }
}

// ===================================================================
// Invariants of reachable states
// ===================================================================

/// A value the aggregate takes from the initial state (so from every state
/// within the capacity bound).
pub open spec fn accepts(f: AggFn, v: Val) -> bool {
    !(v is Null) && agg_step(f, agg_init(), v) is Ok
}

/// Reachable within `m` rows. A DISTINCT aggregate has taken exactly its
/// recorded values, each accepted.
pub open spec fn call_inv(c: AggCall, s: CallAbs, m: int) -> bool {
    &&& agg_wf(c.f, s.st)
    &&& s.st.n <= m
    &&& c.distinct ==> s.st.n == s.seen.len()
    &&& c.distinct ==> forall|i: int| 0 <= i < s.seen.len() ==> accepts(c.f, #[trigger] s.seen[i])
}

pub open spec fn grp_inv(cs: Seq<AggCall>, g: Seq<CallAbs>, m: int) -> bool {
    &&& g.len() == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> call_inv(cs[i], #[trigger] g[i], m)
}

pub open spec fn tbl_wf(q: GroupQ, t: TblAbs, m: int) -> bool {
    &&& t.keys.no_duplicates()
    &&& forall|k: Seq<Val>|
        #![trigger t.grp.dom().contains(k)]
        #![trigger t.keys.contains(k)]
        t.grp.dom().contains(k) <==> t.keys.contains(k)
    &&& forall|k: Seq<Val>| #[trigger] t.grp.dom().contains(k) ==> grp_inv(q.cs, t.grp[k], m)
    &&& q.nkeys == 0 ==> t.keys == seq![Seq::<Val>::empty()]
}

// ===================================================================
// Lemmas: sequences of keys
// ===================================================================

pub proof fn lemma_push_contains<A>(s: Seq<A>, v: A, x: A)
    ensures
        s.push(v).contains(x) <==> (s.contains(x) || x == v),
{
    if s.contains(x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(s.push(v)[i] == x);
    }
    assert(s.push(v)[s.len() as int] == v);
    if s.push(v).contains(x) {
        let i = choose|i: int| 0 <= i < s.push(v).len() && s.push(v)[i] == x;
        if i < s.len() {
            assert(s[i] == x);
        }
    }
}

proof fn lemma_push_key(ks: Seq<Seq<Val>>, k: Seq<Val>)
    ensures
        forall|x: Seq<Val>| #[trigger] push_key(ks, k).contains(x) <==> (ks.contains(x) || x == k),
        ks.no_duplicates() ==> push_key(ks, k).no_duplicates(),
{
    assert forall|x: Seq<Val>| #[trigger] push_key(ks, k).contains(x) <==> (ks.contains(x) || x == k) by {
        lemma_push_contains(ks, k, x);
    }
    if ks.no_duplicates() && !ks.contains(k) {
        lemma_push_unique(ks, k);
    }
}

proof fn lemma_push_unique(ks: Seq<Seq<Val>>, k: Seq<Val>)
    requires
        ks.no_duplicates(),
        !ks.contains(k),
    ensures
        ks.push(k).no_duplicates(),
{
    let p = ks.push(k);
    assert forall|i: int, j: int| 0 <= i < p.len() && 0 <= j < p.len() && i != j implies p[i] != p[j] by {
        if i < ks.len() && j < ks.len() {
            assert(p[i] == ks[i] && p[j] == ks[j]);
        } else if i < ks.len() {
            assert(p[i] == ks[i]);
        } else {
            assert(p[j] == ks[j]);
        }
    }
}

proof fn lemma_add_keys(ks: Seq<Seq<Val>>, new: Seq<Seq<Val>>)
    ensures
        forall|x: Seq<Val>| #[trigger] add_keys(ks, new).contains(x) <==> (ks.contains(x) || new.contains(x)),
        ks.no_duplicates() ==> add_keys(ks, new).no_duplicates(),
    decreases new.len(),
{
    if new.len() > 0 {
        let p = new.drop_last();
        lemma_add_keys(ks, p);
        lemma_push_key(add_keys(ks, p), new.last());
        assert(new =~= p.push(new.last()));
        assert forall|x: Seq<Val>| #[trigger] add_keys(ks, new).contains(x) <==> (ks.contains(x) || new.contains(
            x,
        )) by {
            lemma_push_contains(p, new.last(), x);
            assert(add_keys(ks, p).contains(x) <==> (ks.contains(x) || p.contains(x)));
        }
    }
}

// ===================================================================
// Lemmas: one aggregate
// ===================================================================

/// A non-NULL value one step took is accepted.
proof fn lemma_accepts(f: AggFn, s: AggAbs, v: Val)
    requires
        !(v is Null),
        agg_step(f, s, v) is Ok,
    ensures
        accepts(f, v),
{
}

proof fn lemma_call_step_inv(c: AggCall, s: CallAbs, v: Val, m: int)
    requires
        call_inv(c, s, m),
    ensures
        call_step(c, s, v) is Ok ==> call_inv(c, call_step(c, s, v)->Ok_0, m + 1),
{
    lemma_step_wf(c.f, s.st, v);
    if call_step(c, s, v) is Ok {
        let r = call_step(c, s, v)->Ok_0;
        if c.distinct && !(v is Null || s.seen.contains(v)) {
            lemma_accepts(c.f, s.st, v);
            assert forall|i: int| 0 <= i < r.seen.len() implies accepts(c.f, #[trigger] r.seen[i]) by {
                if i < s.seen.len() {
                    assert(r.seen[i] == s.seen[i]);
                }
            }
        }
    }
}

proof fn lemma_call_inv_mono(c: AggCall, s: CallAbs, m: int, m2: int)
    requires
        call_inv(c, s, m),
        m <= m2,
    ensures
        call_inv(c, s, m2),
{
}

/// Feeding accepted values to a DISTINCT aggregate within the capacity
/// bound succeeds, and records each of them.
proof fn lemma_seen_fold(c: AggCall, a: CallAbs, vs: Seq<Val>, m: int)
    requires
        c.distinct,
        call_inv(c, a, m),
        m + vs.len() <= i64::MAX,
        forall|i: int| 0 <= i < vs.len() ==> accepts(c.f, #[trigger] vs[i]),
    ensures
        seen_fold(c, a, vs) is Ok,
        call_inv(c, seen_fold(c, a, vs)->Ok_0, m + vs.len()),
        forall|x: Val| #[trigger] vs.contains(x) ==> seen_fold(c, a, vs)->Ok_0.seen.contains(x),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let p = vs.drop_last();
        let v = vs.last();
        assert forall|i: int| 0 <= i < p.len() implies accepts(c.f, #[trigger] p[i]) by {
            assert(p[i] == vs[i]);
        }
        lemma_seen_fold(c, a, p, m);
        let t = seen_fold(c, a, p)->Ok_0;
        assert(accepts(c.f, vs[vs.len() - 1]));
        lemma_step_err(c.f, agg_init(), t.st, v);
        lemma_call_step_inv(c, t, v, m + p.len());
        let r = call_step(c, t, v)->Ok_0;
        assert forall|x: Val| #[trigger] vs.contains(x) implies r.seen.contains(x) by {
            if !t.seen.contains(v) {
                lemma_push_contains(t.seen, v, x);
            }
            if x != v {
                let i = choose|i: int| 0 <= i < vs.len() && vs[i] == x;
                assert(p[i] == x);
                assert(p.contains(x));
            }
        }
    }
}

/// One step commutes with merging an earlier state `a` in front: stepping
/// the merged state equals merging the stepped state, and an error is the
/// same error.
proof fn lemma_call_step_merge(c: AggCall, a: CallAbs, b: CallAbs, v: Val, m1: int, m2: int)
    requires
        call_inv(c, a, m1),
        call_inv(c, b, m2),
        m1 + m2 + 1 <= i64::MAX,
    ensures
        call_step(c, b, v) is Ok ==> call_step(c, call_merge(c, a, b), v) == Ok::<CallAbs, EvalError>(
            call_merge(c, a, call_step(c, b, v)->Ok_0),
        ),
        call_step(c, b, v) is Err ==> call_step(c, call_merge(c, a, b), v) == call_step(c, b, v),
{
    if c.distinct {
        lemma_seen_fold(c, a, b.seen, m1);
        let mm = seen_fold(c, a, b.seen)->Ok_0;
        assert(call_merge(c, a, b) == mm);
        lemma_step_err(c.f, mm.st, b.st, v);
        lemma_step_err(c.f, agg_init(), b.st, v);
        if !(v is Null) && !b.seen.contains(v) {
            let bs = b.seen.push(v);
            assert(bs.drop_last() =~= b.seen);
            assert(seen_fold(c, a, bs) == call_step(c, mm, v));
            if mm.seen.contains(v) {
                let i = choose|i: int| 0 <= i < mm.seen.len() && mm.seen[i] == v;
                assert(accepts(c.f, mm.seen[i]));
            }
        }
    } else {
        lemma_step_merge(c.f, a.st, b.st, v);
    }
}

// ===================================================================
// Lemmas: one group
// ===================================================================

pub proof fn lemma_grp_step_shape(cs: Seq<AggCall>, g: Seq<CallAbs>, vs: Seq<Val>, k: int)
    requires
        0 <= k,
    ensures
        grp_step(cs, g, vs, k) is Ok ==> ({
            let r = grp_step(cs, g, vs, k)->Ok_0;
            &&& r.len() == k
            &&& forall|i: int|
                0 <= i < k ==> call_step(cs[i], g[i], call_arg(cs[i], vs)) == Ok::<CallAbs, EvalError>(
                    #[trigger] r[i],
                )
        }),
    decreases k,
{
    if k > 0 {
        lemma_grp_step_shape(cs, g, vs, k - 1);
    }
}

proof fn lemma_grp_step_err(cs: Seq<AggCall>, g: Seq<CallAbs>, vs: Seq<Val>, j: int, k: int)
    requires
        0 <= j <= k,
        grp_step(cs, g, vs, j) is Err,
    ensures
        grp_step(cs, g, vs, k) == grp_step(cs, g, vs, j),
    decreases k - j,
{
    if k > j {
        lemma_grp_step_err(cs, g, vs, j, k - 1);
    }
}

proof fn lemma_grp_init_inv(cs: Seq<AggCall>, m: int)
    requires
        0 <= m,
    ensures
        grp_inv(cs, grp_init(cs), m),
{
    assert forall|i: int| 0 <= i < cs.len() implies call_inv(cs[i], #[trigger] grp_init(cs)[i], m) by {
        assert(grp_init(cs)[i] == call_init());
    }
}

proof fn lemma_grp_inv_mono(cs: Seq<AggCall>, g: Seq<CallAbs>, m: int, m2: int)
    requires
        grp_inv(cs, g, m),
        m <= m2,
    ensures
        grp_inv(cs, g, m2),
{
    assert forall|i: int| 0 <= i < cs.len() implies call_inv(cs[i], #[trigger] g[i], m2) by {
        lemma_call_inv_mono(cs[i], g[i], m, m2);
    }
}

proof fn lemma_grp_step_inv(cs: Seq<AggCall>, g: Seq<CallAbs>, vs: Seq<Val>, m: int)
    requires
        grp_inv(cs, g, m),
    ensures
        grp_step(cs, g, vs, cs.len() as int) is Ok ==> grp_inv(cs, grp_step(cs, g, vs, cs.len() as int)->Ok_0, m + 1),
{
    let k = cs.len() as int;
    lemma_grp_step_shape(cs, g, vs, k);
    if let Ok(r) = grp_step(cs, g, vs, k) {
        assert forall|i: int| 0 <= i < k implies call_inv(cs[i], #[trigger] r[i], m + 1) by {
            lemma_call_step_inv(cs[i], g[i], call_arg(cs[i], vs), m);
        }
    }
}

/// Merging the initial state in is the identity.
proof fn lemma_grp_merge_init(cs: Seq<AggCall>, a: Seq<CallAbs>, m: int)
    requires
        grp_inv(cs, a, m),
    ensures
        grp_merge(cs, a, grp_init(cs)) == a,
{
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] grp_merge(cs, a, grp_init(cs))[i] == a[i] by {
        assert(call_inv(cs[i], a[i], m));
        assert(grp_init(cs)[i] == call_init());
        if !cs[i].distinct {
            lemma_merge_init(cs[i].f, a[i].st);
        }
    }
    assert(grp_merge(cs, a, grp_init(cs)) =~= a);
}

/// `lemma_call_step_merge` for the aggregates `0..k` of a group.
proof fn lemma_grp_step_merge(
    cs: Seq<AggCall>,
    a: Seq<CallAbs>,
    b: Seq<CallAbs>,
    vs: Seq<Val>,
    k: int,
    m1: int,
    m2: int,
)
    requires
        0 <= k <= cs.len(),
        grp_inv(cs, a, m1),
        grp_inv(cs, b, m2),
        m1 + m2 + 1 <= i64::MAX,
    ensures
        grp_step(cs, b, vs, k) is Ok ==> {
            &&& grp_step(cs, grp_merge(cs, a, b), vs, k) is Ok
            &&& forall|i: int|
                0 <= i < k ==> #[trigger] grp_step(cs, grp_merge(cs, a, b), vs, k)->Ok_0[i] == call_merge(
                    cs[i],
                    a[i],
                    grp_step(cs, b, vs, k)->Ok_0[i],
                )
        },
        grp_step(cs, b, vs, k) is Err ==> grp_step(cs, grp_merge(cs, a, b), vs, k) == grp_step(cs, b, vs, k),
    decreases k,
{
    let mg = grp_merge(cs, a, b);
    lemma_grp_step_shape(cs, b, vs, k);
    lemma_grp_step_shape(cs, mg, vs, k);
    if k > 0 {
        let j = k - 1;
        lemma_grp_step_merge(cs, a, b, vs, j, m1, m2);
        lemma_grp_step_shape(cs, b, vs, j);
        lemma_grp_step_shape(cs, mg, vs, j);
        assert(mg[j] == call_merge(cs[j], a[j], b[j]));
        assert(call_inv(cs[j], a[j], m1));
        assert(call_inv(cs[j], b[j], m2));
        lemma_call_step_merge(cs[j], a[j], b[j], call_arg(cs[j], vs), m1, m2);
        if grp_step(cs, b, vs, k) is Ok {
            let rb = grp_step(cs, b, vs, k)->Ok_0;
            let rm = grp_step(cs, mg, vs, k)->Ok_0;
            assert forall|i: int| 0 <= i < k implies #[trigger] rm[i] == call_merge(cs[i], a[i], rb[i]) by {
                if i < j {
                    assert(rb[i] == grp_step(cs, b, vs, j)->Ok_0[i]);
                    assert(rm[i] == grp_step(cs, mg, vs, j)->Ok_0[i]);
                }
            }
        }
    }
}

/// The whole-group form of `lemma_grp_step_merge`.
proof fn lemma_grp_step_merge_all(cs: Seq<AggCall>, a: Seq<CallAbs>, b: Seq<CallAbs>, vs: Seq<Val>, m1: int, m2: int)
    requires
        grp_inv(cs, a, m1),
        grp_inv(cs, b, m2),
        m1 + m2 + 1 <= i64::MAX,
    ensures
        grp_step(cs, b, vs, cs.len() as int) is Ok ==> grp_step(cs, grp_merge(cs, a, b), vs, cs.len() as int)
            == Ok::<Seq<CallAbs>, EvalError>(grp_merge(cs, a, grp_step(cs, b, vs, cs.len() as int)->Ok_0)),
        grp_step(cs, b, vs, cs.len() as int) is Err ==> grp_step(cs, grp_merge(cs, a, b), vs, cs.len() as int)
            == grp_step(cs, b, vs, cs.len() as int),
{
    let k = cs.len() as int;
    lemma_grp_step_merge(cs, a, b, vs, k, m1, m2);
    lemma_grp_step_shape(cs, b, vs, k);
    lemma_grp_step_shape(cs, grp_merge(cs, a, b), vs, k);
    if let Ok(rb) = grp_step(cs, b, vs, k) {
        let rm = grp_step(cs, grp_merge(cs, a, b), vs, k)->Ok_0;
        assert(rm =~= grp_merge(cs, a, rb));
    }
}

// ===================================================================
// Lemmas: tables
// ===================================================================

pub(crate) proof fn lemma_tbl_init_wf(q: GroupQ)
    ensures
        tbl_wf(q, tbl_init(q), 0),
{
    let t = tbl_init(q);
    lemma_grp_init_inv(q.cs, 0);
    if q.nkeys == 0 {
        let e = Seq::<Val>::empty();
        assert(t.keys[0] == e);
        assert forall|k: Seq<Val>| #[trigger] t.grp.dom().contains(k) <==> t.keys.contains(k) by {
            if t.keys.contains(k) {
                let i = choose|i: int| 0 <= i < t.keys.len() && t.keys[i] == k;
                assert(i == 0);
            }
        }
    }
}

proof fn lemma_tbl_wf_mono(q: GroupQ, t: TblAbs, m: int, m2: int)
    requires
        tbl_wf(q, t, m),
        m <= m2,
    ensures
        tbl_wf(q, t, m2),
{
    assert forall|k: Seq<Val>| #[trigger] t.grp.dom().contains(k) implies grp_inv(q.cs, t.grp[k], m2) by {
        lemma_grp_inv_mono(q.cs, t.grp[k], m, m2);
    }
}

proof fn lemma_tbl_row_wf(q: GroupQ, t: TblAbs, row: Seq<Val>, m: int)
    requires
        tbl_wf(q, t, m),
        0 <= m,
    ensures
        tbl_row(q, t, row) is Ok ==> tbl_wf(q, tbl_row(q, t, row)->Ok_0, m + 1),
{
    lemma_tbl_wf_mono(q, t, m, m + 1);
    if let Ok(true) = pred_holds(q.pred, row) {
        if let Ok(vs) = eval_list(q.args, row) {
            let cs = q.cs;
            let key = vs.take(q.nkeys);
            let g0 = tbl_get(cs, t, key);
            lemma_grp_init_inv(cs, m);
            assert(grp_inv(cs, g0, m));
            lemma_grp_step_inv(cs, g0, vs, m);
            if let Ok(g) = grp_step(cs, g0, vs, cs.len() as int) {
                let t2 = TblAbs { keys: push_key(t.keys, key), grp: t.grp.insert(key, g) };
                lemma_push_key(t.keys, key);
                assert forall|k: Seq<Val>| #[trigger] t2.grp.dom().contains(k) implies grp_inv(cs, t2.grp[k], m + 1) by {
                    if k != key {
                        lemma_grp_inv_mono(cs, t.grp[k], m, m + 1);
                    }
                }
                assert forall|k: Seq<Val>| #[trigger] t2.grp.dom().contains(k) <==> t2.keys.contains(k) by {
                    assert(t2.keys.contains(k) <==> (t.keys.contains(k) || k == key));
                }
                if q.nkeys == 0 {
                    assert(key =~= Seq::<Val>::empty());
                    assert(t.keys[0] == key);
                }
            }
        }
    }
}

pub(crate) proof fn lemma_tbl_rows_wf(q: GroupQ, t: TblAbs, rows: Seq<Seq<Val>>, m: int)
    requires
        tbl_wf(q, t, m),
        0 <= m,
    ensures
        tbl_rows_from(q, t, rows) is Ok ==> tbl_wf(q, tbl_rows_from(q, t, rows)->Ok_0, m + rows.len()),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        lemma_tbl_rows_wf(q, t, p, m);
        if let Ok(u) = tbl_rows_from(q, t, p) {
            lemma_tbl_row_wf(q, u, rows.last(), m + p.len());
        }
    }
}

/// Folding `r1 ++ r2` continues the fold of `r1` with `r2`.
pub proof fn lemma_tbl_rows_concat(q: GroupQ, t: TblAbs, r1: Seq<Seq<Val>>, r2: Seq<Seq<Val>>)
    ensures
        tbl_rows_from(q, t, r1 + r2) == match tbl_rows_from(q, t, r1) {
            Err(e) => Err(e),
            Ok(u) => tbl_rows_from(q, u, r2),
        },
    decreases r2.len(),
{
    if r2.len() == 0 {
        assert(r1 + r2 =~= r1);
    } else {
        lemma_tbl_rows_concat(q, t, r1, r2.drop_last());
        assert((r1 + r2).drop_last() =~= r1 + r2.drop_last());
        assert((r1 + r2).last() == r2.last());
    }
}

/// Only a row-step error can be preserved before the last batch. A
/// finish-only error such as narrowing a wide SUM might disappear.
pub proof fn lemma_group_error_suffix(q: GroupQ, prefix: Seq<Seq<Val>>, suffix: Seq<Seq<Val>>)
    ensures
        tbl_rows_from(q, tbl_init(q), prefix) matches Err(e) ==>
            group_agg_spec(q, prefix + suffix) == Err::<Seq<Seq<Val>>, EvalError>(e),
{
    lemma_tbl_rows_concat(q, tbl_init(q), prefix, suffix);
}

/// Merging the initial table in is the identity.
proof fn lemma_merge_init_tbl(q: GroupQ, a: TblAbs, m: int)
    requires
        tbl_wf(q, a, m),
    ensures
        tbl_merge(q.cs, a, tbl_init(q)) == a,
{
    let init = tbl_init(q);
    let mv = tbl_merge(q.cs, a, init);
    if q.nkeys == 0 {
        let e = Seq::<Val>::empty();
        assert(a.keys[0] == e);
        assert(a.keys.contains(e));
        assert(init.keys.drop_last() =~= Seq::<Seq<Val>>::empty());
        assert(init.keys.last() == e);
        assert(add_keys(a.keys, init.keys.drop_last()) == a.keys);
        assert(add_keys(a.keys, init.keys) == push_key(a.keys, e));
        assert(a.grp.dom().contains(e));
        lemma_grp_merge_init(q.cs, a.grp[e], m);
        assert(mv.grp =~= a.grp);
    } else {
        assert(mv.grp =~= a.grp);
    }
}

/// THE ROW-MERGE LEMMA: one row commutes with merging an earlier table `a`
/// in front, errors included.
proof fn lemma_tbl_row_merge(q: GroupQ, a: TblAbs, b: TblAbs, row: Seq<Val>, m1: int, m2: int)
    requires
        tbl_wf(q, a, m1),
        tbl_wf(q, b, m2),
        0 <= m1,
        0 <= m2,
        m1 + m2 + 1 <= i64::MAX,
    ensures
        tbl_row(q, b, row) is Ok ==> tbl_row(q, tbl_merge(q.cs, a, b), row) == Ok::<TblAbs, EvalError>(
            tbl_merge(q.cs, a, tbl_row(q, b, row)->Ok_0),
        ),
        tbl_row(q, b, row) is Err ==> tbl_row(q, tbl_merge(q.cs, a, b), row) == tbl_row(q, b, row),
{
    let cs = q.cs;
    let mv = tbl_merge(cs, a, b);
    lemma_add_keys(a.keys, b.keys);
    if let Ok(true) = pred_holds(q.pred, row) {
        if let Ok(vs) = eval_list(q.args, row) {
            let key = vs.take(q.nkeys);
            let k = cs.len() as int;
            let ina = a.grp.dom().contains(key);
            let inb = b.grp.dom().contains(key);
            lemma_grp_init_inv(cs, 0);
            if inb {
                let gb = b.grp[key];
                assert(grp_inv(cs, gb, m2));
                assert(b.keys.contains(key));
                assert(mv.keys.contains(key));
                if ina {
                    let ga = a.grp[key];
                    assert(grp_inv(cs, ga, m1));
                    lemma_grp_step_merge_all(cs, ga, gb, vs, m1, m2);
                    assert(tbl_get(cs, mv, key) == grp_merge(cs, ga, gb));
                    if let Ok(g2) = grp_step(cs, gb, vs, k) {
                        let b2 = TblAbs { keys: push_key(b.keys, key), grp: b.grp.insert(key, g2) };
                        assert(b2.keys == b.keys);
                        assert(tbl_merge(cs, a, b2).grp =~= mv.grp.insert(key, grp_merge(cs, ga, g2)));
                    }
                } else {
                    assert(tbl_get(cs, mv, key) == gb);
                    if let Ok(g2) = grp_step(cs, gb, vs, k) {
                        let b2 = TblAbs { keys: push_key(b.keys, key), grp: b.grp.insert(key, g2) };
                        assert(b2.keys == b.keys);
                        assert(tbl_merge(cs, a, b2).grp =~= mv.grp.insert(key, g2));
                    }
                }
            } else {
                assert(!b.keys.contains(key));
                let bk2 = b.keys.push(key);
                assert(bk2.drop_last() =~= b.keys);
                assert(bk2.last() == key);
                assert(add_keys(a.keys, bk2) == push_key(add_keys(a.keys, b.keys), key));
                if ina {
                    let ga = a.grp[key];
                    assert(grp_inv(cs, ga, m1));
                    lemma_grp_merge_init(cs, ga, m1);
                    lemma_grp_step_merge_all(cs, ga, grp_init(cs), vs, m1, 0);
                    assert(tbl_get(cs, mv, key) == ga);
                    if let Ok(g2) = grp_step(cs, grp_init(cs), vs, k) {
                        let b2 = TblAbs { keys: bk2, grp: b.grp.insert(key, g2) };
                        assert(tbl_merge(cs, a, b2).grp =~= mv.grp.insert(key, grp_merge(cs, ga, g2)));
                    }
                } else {
                    assert(tbl_get(cs, mv, key) == grp_init(cs));
                    if let Ok(g2) = grp_step(cs, grp_init(cs), vs, k) {
                        let b2 = TblAbs { keys: bk2, grp: b.grp.insert(key, g2) };
                        assert(tbl_merge(cs, a, b2).grp =~= mv.grp.insert(key, g2));
                    }
                }
            }
        }
    }
}

/// Folding from a reachable table `a` equals merging `a` with the fold from
/// the initial table; an error is the same error.
proof fn lemma_tbl_rows_merge(q: GroupQ, a: TblAbs, rows: Seq<Seq<Val>>, m1: int)
    requires
        tbl_wf(q, a, m1),
        0 <= m1,
        m1 + rows.len() <= i64::MAX,
    ensures
        tbl_rows_from(q, tbl_init(q), rows) is Ok ==> tbl_rows_from(q, a, rows) == Ok::<TblAbs, EvalError>(
            tbl_merge(q.cs, a, tbl_rows_from(q, tbl_init(q), rows)->Ok_0),
        ),
        tbl_rows_from(q, tbl_init(q), rows) is Err ==> tbl_rows_from(q, a, rows) == tbl_rows_from(
            q,
            tbl_init(q),
            rows,
        ),
    decreases rows.len(),
{
    let init = tbl_init(q);
    if rows.len() == 0 {
        lemma_merge_init_tbl(q, a, m1);
    } else {
        let p = rows.drop_last();
        lemma_tbl_rows_merge(q, a, p, m1);
        lemma_tbl_init_wf(q);
        lemma_tbl_rows_wf(q, init, p, 0);
        if let Ok(b) = tbl_rows_from(q, init, p) {
            lemma_tbl_row_merge(q, a, b, rows.last(), m1, p.len() as int);
        }
    }
}

/// THE MORSEL THEOREM: within the capacity bound, the fold of `r1 ++ r2` is
/// the merge of the folds of `r1` and `r2`; if either fails, the first
/// failure (in row order) is the result.
pub proof fn lemma_group_merge(q: GroupQ, r1: Seq<Seq<Val>>, r2: Seq<Seq<Val>>)
    requires
        r1.len() + r2.len() <= i64::MAX,
    ensures
        ({
            let init = tbl_init(q);
            match (tbl_rows_from(q, init, r1), tbl_rows_from(q, init, r2)) {
                (Err(e), _) => tbl_rows_from(q, init, r1 + r2) == Err::<TblAbs, EvalError>(e),
                (Ok(a), Err(e)) => tbl_rows_from(q, init, r1 + r2) == Err::<TblAbs, EvalError>(e),
                (Ok(a), Ok(b)) => {
                    &&& tbl_rows_from(q, init, r1 + r2) == Ok::<TblAbs, EvalError>(tbl_merge(q.cs, a, b))
                    &&& tbl_wf(q, a, r1.len() as int)
                    &&& tbl_wf(q, b, r2.len() as int)
                },
            }
        }),
{
    let init = tbl_init(q);
    lemma_tbl_init_wf(q);
    lemma_tbl_rows_concat(q, init, r1, r2);
    lemma_tbl_rows_wf(q, init, r1, 0);
    lemma_tbl_rows_wf(q, init, r2, 0);
    if let Ok(a) = tbl_rows_from(q, init, r1) {
        lemma_tbl_rows_merge(q, a, r2, r1.len() as int);
    }
}

/// Merging the groups of `b` one key at a time: the step from the first `j`
/// keys to the first `j + 1`.
proof fn lemma_merge_prefix_step(cs: Seq<AggCall>, a: TblAbs, b: TblAbs, j: int)
    requires
        forall|k: Seq<Val>| #[trigger] a.grp.dom().contains(k) <==> a.keys.contains(k),
        b.keys.no_duplicates(),
        0 <= j < b.keys.len(),
    ensures
        ({
            let m = tbl_merge(cs, a, tbl_prefix(b, j));
            let kj = b.keys[j];
            &&& m.grp.dom().contains(kj) ==> a.grp.dom().contains(kj) && m.grp[kj] == a.grp[kj]
            &&& m.grp.dom().contains(kj) <==> m.keys.contains(kj)
            &&& tbl_merge(cs, a, tbl_prefix(b, j + 1)) == TblAbs {
                keys: push_key(m.keys, kj),
                grp: m.grp.insert(
                    kj,
                    if m.grp.dom().contains(kj) {
                        grp_merge(cs, m.grp[kj], b.grp[kj])
                    } else {
                        b.grp[kj]
                    },
                ),
            }
        }),
{
    let m = tbl_merge(cs, a, tbl_prefix(b, j));
    let m2 = tbl_merge(cs, a, tbl_prefix(b, j + 1));
    let kj = b.keys[j];
    let t0 = b.keys.take(j);
    let t1 = b.keys.take(j + 1);
    assert(t1 =~= t0.push(kj));
    assert(t1.drop_last() =~= t0);
    assert(!t0.contains(kj)) by {
        if t0.contains(kj) {
            let i = choose|i: int| 0 <= i < t0.len() && t0[i] == kj;
            assert(b.keys[i] == b.keys[j]);
        }
    }
    lemma_add_keys(a.keys, t0);
    assert forall|x: Seq<Val>| #[trigger] t1.contains(x) <==> (t0.contains(x) || x == kj) by {
        lemma_push_contains(t0, kj, x);
    }
    let p0 = tbl_prefix(b, j);
    let p1 = tbl_prefix(b, j + 1);
    assert(p0.grp.dom() == t0.to_set());
    assert(p1.grp.dom() == t1.to_set());
    assert(!p0.grp.dom().contains(kj));
    assert(m.grp.dom().contains(kj) <==> a.grp.dom().contains(kj));
    assert(m.keys.contains(kj) <==> a.keys.contains(kj));
    if m.grp.dom().contains(kj) {
        assert(m.grp[kj] == a.grp[kj]);
    }
    assert(t1.last() == kj);
    assert(m2.keys == push_key(m.keys, kj));
    let g2 = m.grp.insert(
        kj,
        if m.grp.dom().contains(kj) {
            grp_merge(cs, m.grp[kj], b.grp[kj])
        } else {
            b.grp[kj]
        },
    );
    assert forall|k: Seq<Val>| #[trigger] m2.grp.dom().contains(k) <==> g2.dom().contains(k) by {
        assert(t1.contains(k) <==> (t0.contains(k) || k == kj));
    }
    assert forall|k: Seq<Val>| #[trigger] m2.grp.dom().contains(k) implies m2.grp[k] == g2[k] by {
        if k != kj {
            assert(t1.contains(k) <==> t0.contains(k));
            if t0.contains(k) {
                assert(p1.grp[k] == b.grp[k]);
                assert(p0.grp[k] == b.grp[k]);
            }
        } else {
            assert(p1.grp[k] == b.grp[k]);
        }
    }
    assert(m2.grp =~= g2);
}

proof fn lemma_merge_prefix_zero(cs: Seq<AggCall>, a: TblAbs, b: TblAbs)
    ensures
        tbl_merge(cs, a, tbl_prefix(b, 0)) == a,
{
    let m = tbl_merge(cs, a, tbl_prefix(b, 0));
    assert(b.keys.take(0) =~= Seq::<Seq<Val>>::empty());
    assert(m.grp =~= a.grp);
}

proof fn lemma_prefix_full(b: TblAbs)
    requires
        forall|k: Seq<Val>| #[trigger] b.grp.dom().contains(k) <==> b.keys.contains(k),
    ensures
        tbl_prefix(b, b.keys.len() as int) == b,
{
    let p = tbl_prefix(b, b.keys.len() as int);
    assert(b.keys.take(b.keys.len() as int) =~= b.keys);
    assert(p.grp =~= b.grp);
}

proof fn lemma_tbl_finish_err(cs: Seq<AggCall>, t: TblAbs, j: int, k: int)
    requires
        0 <= j <= k,
        tbl_finish(cs, t, j) is Err,
    ensures
        tbl_finish(cs, t, k) == tbl_finish(cs, t, j),
    decreases k - j,
{
    if k > j {
        lemma_tbl_finish_err(cs, t, j, k - 1);
    }
}

// ===================================================================
// Without GROUP BY and DISTINCT: the scalar semantics
// ===================================================================

/// No call is DISTINCT.
pub open spec fn all_plain(cs: Seq<AggCall>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> !(#[trigger] cs[i]).distinct
}

pub open spec fn scalar_q(q: GroupQ) -> AggQ {
    AggQ { pred: q.pred, args: q.args, cs: q.cs }
}

pub open spec fn lift(st: Seq<AggAbs>) -> Seq<CallAbs> {
    Seq::new(st.len(), |i: int| CallAbs { st: st[i], seen: Seq::empty() })
}

pub open spec fn one_group(g: Seq<CallAbs>) -> TblAbs {
    TblAbs {
        keys: seq![Seq::<Val>::empty()],
        grp: Map::<Seq<Val>, Seq<CallAbs>>::empty().insert(Seq::<Val>::empty(), g),
    }
}

proof fn lemma_lift_step(cs: Seq<AggCall>, st: Seq<AggAbs>, vs: Seq<Val>, k: int)
    requires
        all_plain(cs),
        st.len() == cs.len(),
        0 <= k <= cs.len(),
    ensures
        grp_step(cs, lift(st), vs, k) == match calls_step(cs, st, vs, k) {
            Ok(r) => Ok::<Seq<CallAbs>, EvalError>(lift(r)),
            Err(e) => Err(e),
        },
    decreases k,
{
    if k > 0 {
        lemma_lift_step(cs, st, vs, k - 1);
        if let Ok(p) = calls_step(cs, st, vs, k - 1) {
            let c = cs[k - 1];
            let v = call_arg(c, vs);
            let s0 = lift(st)[k - 1];
            assert(s0 == CallAbs { st: st[k - 1], seen: Seq::<Val>::empty() });
            assert(!c.distinct);
            match agg_step(c.f, st[k - 1], v) {
                Err(e) => {
                    assert(call_step(c, s0, v) == Err::<CallAbs, EvalError>(e));
                },
                Ok(t) => {
                    assert(call_step(c, s0, v) == Ok::<CallAbs, EvalError>(
                        CallAbs { st: t, seen: Seq::<Val>::empty() },
                    ));
                    assert(lift(p.push(t)) =~= lift(p).push(CallAbs { st: t, seen: Seq::<Val>::empty() }));
                },
            }
        }
    } else {
        assert(lift(Seq::<AggAbs>::empty()) =~= Seq::<CallAbs>::empty());
    }
}

proof fn lemma_lift_rows(q: GroupQ, rows: Seq<Seq<Val>>)
    requires
        q.nkeys == 0,
        all_plain(q.cs),
    ensures
        tbl_rows_from(q, tbl_init(q), rows) == match agg_rows_from(scalar_q(q), calls_init(q.cs), rows) {
            Ok(st) => Ok::<TblAbs, EvalError>(one_group(lift(st))),
            Err(e) => Err(e),
        },
        agg_rows_from(scalar_q(q), calls_init(q.cs), rows) is Ok ==> agg_rows_from(
            scalar_q(q),
            calls_init(q.cs),
            rows,
        )->Ok_0.len() == q.cs.len(),
    decreases rows.len(),
{
    let cs = q.cs;
    if rows.len() == 0 {
        assert(lift(calls_init(cs)) =~= grp_init(cs));
    } else {
        let p = rows.drop_last();
        let row = rows.last();
        lemma_lift_rows(q, p);
        if let Ok(st) = agg_rows_from(scalar_q(q), calls_init(cs), p) {
            let t = one_group(lift(st));
            if let Ok(true) = pred_holds(q.pred, row) {
                if let Ok(vs) = eval_list(q.args, row) {
                    let key = vs.take(0);
                    assert(key =~= Seq::<Val>::empty());
                    assert(t.keys[0] == key);
                    assert(t.keys.contains(key));
                    assert(tbl_get(cs, t, key) == lift(st));
                    lemma_lift_step(cs, st, vs, cs.len() as int);
                    lemma_calls_step_shape(cs, st, vs, cs.len() as int);
                    if let Ok(r) = calls_step(cs, st, vs, cs.len() as int) {
                        assert(t.grp.insert(key, lift(r)) =~= one_group(lift(r)).grp);
                    }
                }
            }
        }
    }
}

/// THE ONE-GROUP THEOREM: without GROUP BY and DISTINCT, the result is the
/// one row of `scalar_agg_spec` (and its error is the same error).
pub proof fn lemma_group_scalar(q: GroupQ, rows: Seq<Seq<Val>>)
    requires
        q.nkeys == 0,
        all_plain(q.cs),
    ensures
        group_agg_spec(q, rows) == match scalar_agg_spec(scalar_q(q), rows) {
            Ok(out) => Ok::<Seq<Seq<Val>>, EvalError>(seq![out]),
            Err(e) => Err(e),
        },
{
    lemma_lift_rows(q, rows);
    if let Ok(st) = agg_rows_from(scalar_q(q), calls_init(q.cs), rows) {
        let t = one_group(lift(st));
        let e = Seq::<Val>::empty();
        assert(t.keys.len() == 1);
        assert(t.keys[0] == e);
        assert(t.grp[e] == lift(st));
        assert(lift(st).map_values(|c: CallAbs| c.st) =~= st);
        assert(grp_finish(q.cs, lift(st)) == calls_finish(q.cs, st, q.cs.len() as int));
        assert(tbl_finish(q.cs, t, 0) == Ok::<Seq<Seq<Val>>, EvalError>(Seq::empty()));
        if let Ok(out) = calls_finish(q.cs, st, q.cs.len() as int) {
            assert(e + out =~= out);
            assert(Seq::<Seq<Val>>::empty().push(out) =~= seq![out]);
        }
    }
}


/// The exact scalar query served from storage metadata. No grouping,
/// argument expression, filter or DISTINCT is evaluated on this path.
pub open spec fn count_query() -> GroupQ {
    GroupQ {
        pred: None, args: Seq::empty(), nkeys: 0,
        cs: seq![AggCall { f: AggFn::CountStar, arg: None, distinct: false }],
    }
}

spec fn counted(n: int) -> AggAbs {
    AggAbs { n, sum: 0, ext: None }
}

proof fn lemma_count_fold(rows: Seq<Seq<Val>>)
    requires rows.len() <= i64::MAX,
    ensures
        agg_rows_from(scalar_q(count_query()), calls_init(count_query().cs), rows)
            == Ok::<Seq<AggAbs>, EvalError>(seq![counted(rows.len() as int)]),
    decreases rows.len(),
{
    let q = scalar_q(count_query());
    assert(q.cs.len() == 1);
    if rows.len() == 0 {
        assert(calls_init(q.cs) =~= seq![counted(0)]);
    } else {
        lemma_count_fold(rows.drop_last());
        let st = seq![counted(rows.len() - 1)];
        let vs = Seq::<Val>::empty();
        assert(eval_list(q.args, rows.last()) == Ok::<Seq<Val>, EvalError>(vs));
        assert(calls_step(q.cs, st, vs, 0) == Ok::<Seq<AggAbs>, EvalError>(Seq::empty()));
        assert(calls_step(q.cs, st, vs, 1) == Ok::<Seq<AggAbs>, EvalError>(seq![counted(rows.len() as int)]));
    }
}

/// Read the immutable root. On saturation or SQL integer overflow, decline
/// the shortcut and let the normal aggregate handle the full input.
pub fn table_count<P: Pages>(t: &Keyed<Tree<P>>) -> (r: Option<i64>)
    ensures
        r is Some <==> t.entries().len() < usize::MAX && t.entries().len() <= i64::MAX,
        r matches Some(n) ==> n == t.entries().len() && group_agg_spec(count_query(), ents_rows(t.entries()))
            == Ok::<Seq<Seq<Val>>, EvalError>(seq![seq![Val::Int(n)]]),
{
    let count = t.row_count();
    if count == usize::MAX || count as u64 > i64::MAX as u64 {
        return None;
    }
    proof {
        let q = count_query();
        let rows = ents_rows(t.entries());
        assert(rows.len() == count);
        assert forall|i: int| 0 <= i < q.cs.len() implies !(#[trigger] q.cs[i]).distinct by {
            assert(i == 0);
        }
        lemma_group_scalar(q, rows);
        lemma_count_fold(rows);
        let st = seq![counted(count as int)];
        assert(calls_finish(q.cs, st, 0) == Ok::<Seq<Val>, EvalError>(Seq::empty()));
        assert(calls_finish(q.cs, st, 1) == Ok::<Seq<Val>, EvalError>(seq![Val::Int(count as i64)]));
    }
    Some(count as i64)
}

// ===================================================================
// Executable: a key index (the distinct keys, in insertion order)
// ===================================================================

spec fn key_hash(k: Seq<Val>) -> u64 {
    hash_vals_spec(k, ROW_SEED)
}

/// The bucket of each entry.
spec fn kbs(hs: Seq<u64>, mask: usize) -> Seq<usize> {
    Seq::new(hs.len(), |i: int| bucket_of(hs[i], mask))
}

/// One chain per bucket over all entries, last entry first. A link is an
/// entry index plus one; 0 ends a chain.
spec fn chains_ok(hs: Seq<u64>, heads: Seq<usize>, next: Seq<usize>) -> bool {
    let n = hs.len() as int;
    let nb = heads.len() as int;
    let kb = kbs(hs, (nb - 1) as usize);
    &&& next.len() == n
    &&& nb == 0 ==> n == 0
    &&& nb > 0 ==> forall|b: int| 0 <= b < nb ==> #[trigger] heads[b] as int == lst1(kb, b, n)
    &&& nb > 0 ==> forall|k: int| 0 <= k < n ==> #[trigger] next[k] as int == lst1(kb, kb[k] as int, k)
}

/// `lst1` depends only on the first `k` buckets.
proof fn lemma_lst1_ext(kb1: Seq<usize>, kb2: Seq<usize>, b: int, k: int)
    requires
        0 <= k <= kb1.len(),
        k <= kb2.len(),
        forall|i: int| 0 <= i < k ==> kb1[i] == kb2[i],
    ensures
        lst1(kb1, b, k) == lst1(kb2, b, k),
    decreases k,
{
    if k > 0 {
        lemma_lst1_ext(kb1, kb2, b, k - 1);
    }
}

/// A stored key viewed as a row. GROUP BY owns arbitrary-width rows.
/// A DISTINCT argument is always a singleton, stored inline.
trait StoredKey {
    spec fn vals(&self) -> Seq<Val>;

    fn as_values(&self) -> (r: &[Value])
        ensures values_view(r@) == self.vals();
}

impl StoredKey for Vec<Value> {
    closed spec fn vals(&self) -> Seq<Val> { self.deep_view() }

    #[inline(always)]
    fn as_values(&self) -> (r: &[Value]) {
        proof { lemma_vv_deep(*self); }
        self.as_slice()
    }
}

impl StoredKey for [Value; 1] {
    closed spec fn vals(&self) -> Seq<Val> { seq![self@[0]@] }

    #[inline(always)]
    fn as_values(&self) -> (r: &[Value]) {
        assert(values_view(self@) =~= self.vals());
        self.as_slice()
    }
}

/// Insertion-ordered set of keys with a chained hash index. Each key is
/// stored once, with its hash.
struct KeyIndex<K> {
    keys: Vec<K>,
    hashes: Vec<u64>,
    heads: Vec<usize>,
    next: Vec<usize>,
}

/// Link every entry into `nb` buckets.
fn link_all(hs: &Vec<u64>, nb: usize) -> (r: (Vec<usize>, Vec<usize>))
    requires
        nb > 0,
    ensures
        r.0@.len() == nb,
        chains_ok(hs@, r.0@, r.1@),
{
    let n = hs.len();
    let mask = nb - 1;
    let ghost kb = kbs(hs@, mask);
    let mut heads: Vec<usize> = vec![0usize; nb];
    let mut next: Vec<usize> = vec![0usize; n];
    let mut i: usize = 0;
    while i < n
        invariant
            n == hs@.len(),
            nb == mask + 1,
            kb == kbs(hs@, mask),
            0 <= i <= n,
            heads@.len() == nb,
            next@.len() == n,
            forall|c: int| 0 <= c < nb ==> #[trigger] heads@[c] as int == lst1(kb, c, i as int),
            forall|k: int| 0 <= k < i ==> #[trigger] next@[k] as int == lst1(kb, kb[k] as int, k),
        decreases n - i,
    {
        let b = bucket(hs[i], mask);
        let ghost h0 = heads@;
        let ghost n0 = next@;
        let hb = heads[b];
        next.set(i, hb);
        heads.set(b, i + 1);
        proof {
            assert(kb[i as int] == b);
            assert forall|c: int| 0 <= c < nb implies #[trigger] heads@[c] as int == lst1(kb, c, i + 1) by {
                lemma_lst1_step(kb, c, i as int);
                assert(h0[c] as int == lst1(kb, c, i as int));
            }
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] next@[k] as int == lst1(kb, kb[k] as int, k) by {
                if k < i {
                    assert(n0[k] as int == lst1(kb, kb[k] as int, k));
                }
            }
        }
        i += 1;
    }
    (heads, next)
}

/// A copy of a row of values.
fn clone_vals(v: &[Value]) -> (r: Vec<Value>)
    ensures
        r.deep_view() == values_view(v@),
{
    let mut o: Vec<Value> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            o@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] o@[j]@ == v@[j]@,
        decreases v@.len() - i,
    {
        o.push(v[i].clone_value());
        i += 1;
    }
    assert(o.deep_view() =~= values_view(v@));
    o
}

impl<K: StoredKey> KeyIndex<K> {
    spec fn kv(&self) -> Seq<Seq<Val>> {
        self.keys@.map_values(|v: K| v.vals())
    }

    spec fn wf(&self) -> bool {
        &&& self.hashes@.len() == self.keys@.len()
        &&& self.kv().no_duplicates()
        &&& forall|i: int| 0 <= i < self.hashes@.len() ==> #[trigger] self.hashes@[i] == key_hash(self.kv()[i])
        &&& if self.heads@.len() == 0 {
            self.keys@.len() <= 1 && self.next@.len() == 0
        } else {
            chains_ok(self.hashes@, self.heads@, self.next@)
        }
    }

    fn new() -> (r: KeyIndex<K>)
        ensures
            r.wf(),
            r.kv() == Seq::<Seq<Val>>::empty(),
    {
        let r: KeyIndex<K> = KeyIndex { keys: Vec::new(), hashes: Vec::new(), heads: Vec::new(), next: Vec::new() };
        assert(r.kv() =~= Seq::<Seq<Val>>::empty());
        r
    }

    /// Keep singleton comparison code out of the bucket probe loop.
    #[inline(never)]
    fn find_single<R: RowView>(&self, key: &R, h: u64) -> (r: Option<usize>)
        requires
            self.wf(),
            self.heads@.len() == 0,
            key.wf(),
            h == key_hash(key.row()),
        ensures
            match r {
                Some(i) => i < self.kv().len() && self.kv()[i as int] == key.row(),
                None => !self.kv().contains(key.row()),
            },
    {
        let ghost probe = key.row();
        if self.keys.len() == 1 {
            if self.hashes[0] == h && row_eq_view(self.keys[0].as_values(), key) {
                return Some(0);
            }
            proof {
                assert(self.kv()[0] != probe);
                assert(self.kv() =~= seq![self.kv()[0]]);
                lemma_push_contains(Seq::empty(), self.kv()[0], probe);
            }
        }
        None
    }

    /// The position of `key`, if present. One bucket walk; a full compare
    /// only on an equal hash. Inlined: the lane loops call it per lane.
    #[inline(always)]
    fn find<R: RowView>(&self, key: &R, h: u64) -> (r: Option<usize>)
        requires
            self.wf(),
            key.wf(),
            h == key_hash(key.row()),
        ensures
            match r {
                Some(i) => i < self.kv().len() && self.kv()[i as int] == key.row(),
                None => !self.kv().contains(key.row()),
            },
    {
        let nb = self.heads.len();
        let ghost n = self.keys@.len() as int;
        let ghost probe = key.row();
        if nb == 0 {
            return self.find_single(key, h);
        }
        let mask = nb - 1;
        let ghost kb = kbs(self.hashes@, mask);
        let b = bucket(h, mask);
        proof {
            lemma_lst1(kb, b as int, n);
        }
        let mut j1 = self.heads[b];
        while j1 > 0
            invariant
                self.wf(),
                n == self.keys@.len(),
                nb == self.heads@.len(),
                nb == mask + 1,
                kb == kbs(self.hashes@, mask),
                b < nb,
                b == bucket_of(h, mask),
                h == key_hash(probe),
                key.wf(),
                probe == key.row(),
                j1 <= n,
                j1 > 0 ==> kb[j1 - 1] as int == b,
                forall|k: int| j1 <= k < n && kb[k] as int == b ==> #[trigger] self.kv()[k] != probe,
            decreases j1,
        {
            let j = j1 - 1;
            if self.hashes[j] == h && row_eq_view(self.keys[j].as_values(), key) {
                return Some(j);
            }
            proof {
                assert(self.kv()[j as int] != probe);
                assert(self.next@[j as int] as int == lst1(kb, kb[j as int] as int, j as int));
                lemma_lst1(kb, b as int, j as int);
            }
            j1 = self.next[j];
        }
        proof {
            if self.kv().contains(probe) {
                let k = choose|k: int| 0 <= k < n && self.kv()[k] == probe;
                assert(self.hashes@[k] == h);
                assert(kb[k] == b);
            }
        }
        None
    }

    /// Append a new key.
    fn push(&mut self, key: K, h: u64)
        requires
            old(self).wf(),
            !old(self).kv().contains(key.vals()),
            h == key_hash(key.vals()),
        ensures
            final(self).wf(),
            final(self).kv() == old(self).kv().push(key.vals()),
    {
        let ghost kd = key.vals();
        let ghost hs0 = self.hashes@;
        let ghost kv0 = self.kv();
        let ghost heads0 = self.heads@;
        let ghost next0 = self.next@;
        self.keys.push(key);
        self.hashes.push(h);
        let n1 = self.keys.len();
        proof {
            assert(self.kv() =~= kv0.push(kd));
            lemma_push_unique(kv0, kd);
            assert(self.hashes@ == hs0.push(h));
            assert forall|i: int| 0 <= i < self.hashes@.len() implies #[trigger] self.hashes@[i] == key_hash(
                self.kv()[i],
            ) by {
                if i < hs0.len() {
                    assert(hs0[i] == key_hash(kv0[i]));
                }
            }
        }
        let nb = self.heads.len();
        if n1 > nb {
            // No buckets or chain links for an empty or singleton set.
            // There is only one possible match and its hash is stored.
            if n1 == 1 {
                return;
            }
            let nb2 = if nb < 8 {
                8
            } else if nb <= usize::MAX / 4 {
                nb * 2
            } else {
                nb
            };
            let (heads, next) = link_all(&self.hashes, nb2);
            self.heads = heads;
            self.next = next;
        } else {
            let mask = nb - 1;
            let b = bucket(h, mask);
            let hb = self.heads[b];
            self.next.push(hb);
            self.heads.set(b, n1);
            proof {
                let n = n1 - 1;
                let kb0 = kbs(hs0, mask);
                let kb = kbs(self.hashes@, mask);
                assert(kb.len() == n + 1);
                assert(kb[n as int] == b);
                assert forall|i: int| 0 <= i < n implies kb0[i] == kb[i] by {}
                assert forall|c: int| 0 <= c < nb implies #[trigger] self.heads@[c] as int == lst1(kb, c, n1 as int) by {
                    lemma_lst1_ext(kb0, kb, c, n as int);
                    lemma_lst1_step(kb, c, n as int);
                    assert(heads0[c] as int == lst1(kb0, c, n as int));
                }
                assert forall|k: int| 0 <= k < n1 implies #[trigger] self.next@[k] as int == lst1(
                    kb,
                    kb[k] as int,
                    k,
                ) by {
                    lemma_lst1_ext(kb0, kb, kb[k] as int, k);
                    if k < n {
                        assert(next0[k] as int == lst1(kb0, kb0[k] as int, k));
                    } else {
                        assert(heads0[b as int] as int == lst1(kb0, b as int, n as int));
                    }
                }
            }
        }
    }
}

// ===================================================================
// Executable: one group
// ===================================================================

/// A DISTINCT aggregate's values as one-value keys.
spec fn wrap(s: Seq<Val>) -> Seq<Seq<Val>> {
    s.map_values(|v: Val| seq![v])
}

proof fn lemma_wrap(s: Seq<Val>, v: Val)
    ensures
        wrap(s).contains(seq![v]) <==> s.contains(v),
        wrap(s.push(v)) == wrap(s).push(seq![v]),
{
    if s.contains(v) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == v;
        assert(wrap(s)[i] == seq![v]);
    }
    if wrap(s).contains(seq![v]) {
        let i = choose|i: int| 0 <= i < wrap(s).len() && wrap(s)[i] == seq![v];
        assert(wrap(s)[i] == seq![s[i]]);
        assert(seq![s[i]][0] == s[i]);
        assert(seq![v][0] == v);
    }
    assert(wrap(s.push(v)) =~= wrap(s).push(seq![v]));
}

/// The accumulators of one group, and (when some aggregate is DISTINCT) one
/// value set per aggregate.
struct GeneralGrp {
    accs: Vec<Acc>,
    sets: Vec<KeyIndex<[Value; 1]>>,
}

/// `nsets` is 0 when no aggregate is DISTINCT, else the number of
/// aggregates.
spec fn nsets_ok(cs: Seq<AggCall>, nsets: usize) -> bool {
    &&& nsets == 0 || nsets == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() && (#[trigger] cs[i]).distinct ==> nsets == cs.len()
}

/// Aggregate `i` of a group represents `s`.
spec fn call_rep(c: AggCall, acc: Acc, sets: Seq<KeyIndex<[Value; 1]>>, i: int, s: CallAbs) -> bool {
    &&& acc.inv()
    &&& acc.func() == c.f
    &&& acc.abs() == s.st
    &&& c.distinct ==> 0 <= i < sets.len() && sets[i].wf() && sets[i].kv() == wrap(s.seen)
}

spec fn general_rep(cs: Seq<AggCall>, g: GeneralGrp, s: Seq<CallAbs>, nsets: usize) -> bool {
    &&& g.accs@.len() == cs.len()
    &&& s.len() == cs.len()
    &&& g.sets@.len() == nsets
    &&& nsets_ok(cs, nsets)
    &&& forall|i: int| 0 <= i < cs.len() ==> #[trigger] call_rep(cs[i], g.accs@[i], g.sets@, i, s[i])
}

#[inline(always)]
fn general_new(calls: &Vec<AggCall>, nsets: usize) -> (g: GeneralGrp)
    requires
        nsets_ok(calls@, nsets),
    ensures
        general_rep(calls@, g, grp_init(calls@), nsets),
{
    let mut accs: Vec<Acc> = Vec::with_capacity(calls.len());
    let mut i: usize = 0;
    while i < calls.len()
        invariant
            i <= calls@.len(),
            accs@.len() == i,
            forall|j: int|
                0 <= j < i ==> (#[trigger] accs@[j]).inv() && accs@[j].func() == calls@[j].f && accs@[j].abs()
                    == agg_init(),
        decreases calls@.len() - i,
    {
        accs.push(Acc::new(calls[i].f));
        i += 1;
    }
    let mut sets: Vec<KeyIndex<[Value; 1]>> = Vec::with_capacity(nsets);
    let mut i: usize = 0;
    while i < nsets
        invariant
            i <= nsets,
            sets@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] sets@[j]).wf() && sets@[j].kv() == Seq::<Seq<Val>>::empty(),
        decreases nsets - i,
    {
        sets.push(KeyIndex::new());
        i += 1;
    }
    let g = GeneralGrp { accs, sets };
    proof {
        let cs = calls@;
        assert(wrap(Seq::<Val>::empty()) =~= Seq::<Seq<Val>>::empty());
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] call_rep(
            cs[i],
            g.accs@[i],
            g.sets@,
            i,
            grp_init(cs)[i],
        ) by {
            assert(grp_init(cs)[i] == call_init());
            if cs[i].distinct {
                assert(nsets == cs.len());
            }
        }
    }
    g
}

/// Feed one value (`v`, a one-value row with hash `h`) to a DISTINCT
/// aggregate: skip NULL and a value already taken; otherwise update the
/// accumulator and record the value.
// Out of line, so the inlined plain fold stays small.
#[inline(never)]
fn distinct_step<R: RowView>(
    Ghost(c): Ghost<AggCall>,
    acc: &mut Acc,
    set: &mut KeyIndex<[Value; 1]>,
    v: &R,
    h: u64,
    Ghost(s): Ghost<CallAbs>,
) -> (r: Result<(), EvalError>)
    requires
        c.distinct,
        old(acc).inv(),
        old(acc).func() == c.f,
        old(acc).abs() == s.st,
        old(set).wf(),
        old(set).kv() == wrap(s.seen),
        v.wf(),
        v.row().len() == 1,
        h == key_hash(v.row()),
    ensures
        final(acc).func() == c.f,
        match call_step(c, s, v.row()[0]) {
            Ok(t) => r is Ok && final(acc).inv() && final(acc).abs() == t.st && final(set).wf()
                && final(set).kv() == wrap(t.seen),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let x = v.col(0);
    proof {
        assert(v.row() =~= seq![x@]);
        lemma_wrap(s.seen, x@);
    }
    if is_null_ref(&x) {
        return Ok(());
    }
    if set.find(v, h).is_some() {
        return Ok(());
    }
    acc.update_ref(&x)?;
    set.push([ref_value(&x)], h);
    Ok(())
}

/// Feed one row's argument values to every aggregate of a group, in order;
/// the first error wins.
// The per-row hot path: inlined into the scan loop.
#[inline(always)]
fn general_step_exec(calls: &Vec<AggCall>, g: &mut GeneralGrp, buf: &Vec<Value>, Ghost(s0): Ghost<Seq<CallAbs>>, Ghost(
    nsets,
): Ghost<usize>) -> (r: Result<(), EvalError>)
    requires
        general_rep(calls@, *old(g), s0, nsets),
        forall|i: int| 0 <= i < calls@.len() ==> call_wf(#[trigger] calls@[i], buf@.len() as int),
    ensures
        match grp_step(calls@, s0, buf.deep_view(), calls@.len() as int) {
            Ok(s1) => r is Ok && general_rep(calls@, *final(g), s1, nsets),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost cs = calls@;
    let ghost vs = buf.deep_view();
    let ghost mut cur = s0;
    let mut i: usize = 0;
    assert(cur.take(0) =~= Seq::<CallAbs>::empty());
    while i < calls.len()
        invariant
            cs == calls@,
            vs == buf.deep_view(),
            i <= cs.len(),
            forall|i: int| 0 <= i < cs.len() ==> call_wf(#[trigger] cs[i], buf@.len() as int),
            general_rep(cs, *g, cur, nsets),
            s0.len() == cs.len(),
            forall|j: int| i <= j < cs.len() ==> #[trigger] cur[j] == s0[j],
            grp_step(cs, s0, vs, i as int) == Ok::<Seq<CallAbs>, EvalError>(cur.take(i as int)),
        decreases cs.len() - i,
    {
        let c = calls[i];
        let ghost blen = buf.len();
        let ghost ci = cur[i as int];
        let ghost arg = call_arg(c, vs);
        let ghost g0 = *g;
        assert(c == cs[i as int]);
        assert(call_wf(cs[i as int], blen as int));
        assert(call_rep(cs[i as int], g0.accs@[i as int], g0.sets@, i as int, ci));
        // One (inlined) `update` site for the plain aggregates.
        let res: Result<(), EvalError> = if !c.distinct {
            let null = Value::Null;
            let v: &Value = match c.arg {
                Some(k) => {
                    assert(buf.deep_view()[k as int] == buf@[k as int]@);
                    &buf[k]
                },
                None => &null,
            };
            g.accs[i].update(v)
        } else {
            match c.arg {
                None => Ok(()),
                Some(k) => {
                    let one = vstd::slice::slice_subrange(buf.as_slice(), k, k + 1);
                    let h = row_hash(one);
                    proof {
                        assert(one@ =~= buf@.subrange(k as int, k + 1));
                        assert(one@[0]@ == vs[k as int]);
                    }
                    distinct_step(Ghost(c), &mut g.accs[i], &mut g.sets[i], &ValuesRow { vals: one }, h, Ghost(ci))
                },
            }
        };
        if let Err(e) = res {
            proof {
                assert(call_step(cs[i as int], s0[i as int], arg) == Err::<CallAbs, EvalError>(e));
                assert(grp_step(cs, s0, vs, i + 1) == Err::<Seq<CallAbs>, EvalError>(e));
                lemma_grp_step_err(cs, s0, vs, i + 1, cs.len() as int);
            }
            return Err(e);
        }
        proof {
            let s = call_step(cs[i as int], ci, arg)->Ok_0;
            let prev = cur;
            cur = cur.update(i as int, s);
            assert(cur.take(i + 1) =~= prev.take(i as int).push(s));
            assert(g.accs@.len() == cs.len());
            assert forall|j: int| 0 <= j < cs.len() implies #[trigger] call_rep(
                cs[j],
                g.accs@[j],
                g.sets@,
                j,
                cur[j],
            ) by {
                if j != i {
                    assert(call_rep(cs[j], g0.accs@[j], g0.sets@, j, prev[j]));
                    assert(g.accs@[j] == g0.accs@[j]);
                    if cs[j].distinct {
                        assert(g.sets@[j] == g0.sets@[j]);
                    }
                }
            }
        }
        i += 1;
    }
    assert(cur.take(cs.len() as int) =~= cur);
    Ok(())
}

/// Merge a later DISTINCT aggregate (`other`, `sb`) into `acc`/`set`
/// (`sa`): feed it `sb`'s values in order.
fn distinct_merge(
    Ghost(c): Ghost<AggCall>,
    acc: &mut Acc,
    set: &mut KeyIndex<[Value; 1]>,
    other: &KeyIndex<[Value; 1]>,
    Ghost(sa): Ghost<CallAbs>,
    Ghost(sb): Ghost<CallAbs>,
    Ghost(m): Ghost<(int, int)>,
)
    requires
        c.distinct,
        old(acc).inv(),
        old(acc).func() == c.f,
        old(acc).abs() == sa.st,
        old(set).wf(),
        old(set).kv() == wrap(sa.seen),
        other.wf(),
        other.kv() == wrap(sb.seen),
        call_inv(c, sa, m.0),
        call_inv(c, sb, m.1),
        0 <= m.0,
        0 <= m.1,
        m.0 + m.1 <= i64::MAX,
    ensures
        final(acc).inv(),
        final(acc).func() == c.f,
        final(acc).abs() == call_merge(c, sa, sb).st,
        final(set).wf(),
        final(set).kv() == wrap(call_merge(c, sa, sb).seen),
{
    let ghost m1 = m.0;
    let ghost m2 = m.1;
    let n = other.keys.len();
    let ghost bs = sb.seen;
    let ghost mut cur = sa;
    let mut j: usize = 0;
    assert(bs.take(0) =~= Seq::<Val>::empty());
    while j < n
        invariant
            j <= n,
            n == other.kv().len(),
            other.wf(),
            other.kv() == wrap(bs),
            bs == sb.seen,
            c.distinct,
            call_inv(c, sa, m1),
            call_inv(c, sb, m2),
            0 <= m1,
            0 <= m2,
            m1 + m2 <= i64::MAX,
            acc.inv(),
            acc.func() == c.f,
            acc.abs() == cur.st,
            set.wf(),
            set.kv() == wrap(cur.seen),
            seen_fold(c, sa, bs.take(j as int)) == Ok::<CallAbs, EvalError>(cur),
        decreases n - j,
    {
        let kref = other.keys[j].as_slice();
        let h = other.hashes[j];
        let ghost pre = bs.take(j + 1);
        proof {
            assert(values_view(kref@) =~= other.keys@[j as int].vals());
            assert(values_view(kref@) == other.kv()[j as int]);
            assert(other.kv()[j as int] == seq![bs[j as int]]);
            assert(kref@.len() == 1);
            assert(values_view(kref@)[0] == kref@[0]@);
            assert(pre.drop_last() =~= bs.take(j as int));
            assert(pre.last() == bs[j as int]);
            assert forall|i: int| 0 <= i < pre.len() implies accepts(c.f, #[trigger] pre[i]) by {
                assert(pre[i] == bs[i]);
            }
            lemma_seen_fold(c, sa, pre, m1);
        }
        match distinct_step(Ghost(c), acc, set, &ValuesRow { vals: kref }, h, Ghost(cur)) {
            Ok(()) => {
                proof {
                    cur = call_step(c, cur, bs[j as int])->Ok_0;
                }
            },
            Err(_) => {
                proof {
                    assert(false);
                }
                return ;
            },
        }
        j += 1;
    }
    assert(bs.take(n as int) =~= bs);
}

/// Merge a later group `b` into `a`.
fn general_merge_exec(
    calls: &Vec<AggCall>,
    a: &mut GeneralGrp,
    b: &GeneralGrp,
    Ghost(sa): Ghost<Seq<CallAbs>>,
    Ghost(sb): Ghost<Seq<CallAbs>>,
    Ghost(m): Ghost<(int, int)>,
    Ghost(nsets): Ghost<usize>,
)
    requires
        general_rep(calls@, *old(a), sa, nsets),
        general_rep(calls@, *b, sb, nsets),
        grp_inv(calls@, sa, m.0),
        grp_inv(calls@, sb, m.1),
        0 <= m.0,
        0 <= m.1,
        m.0 + m.1 <= i64::MAX,
    ensures
        general_rep(calls@, *final(a), grp_merge(calls@, sa, sb), nsets),
{
    let ghost m1 = m.0;
    let ghost m2 = m.1;
    let ghost cs = calls@;
    let ghost mg = grp_merge(cs, sa, sb);
    let ghost mut cur = sa;
    let mut i: usize = 0;
    while i < calls.len()
        invariant
            cs == calls@,
            mg == grp_merge(cs, sa, sb),
            i <= cs.len(),
            general_rep(cs, *a, cur, nsets),
            general_rep(cs, *b, sb, nsets),
            grp_inv(cs, sa, m1),
            grp_inv(cs, sb, m2),
            0 <= m1,
            0 <= m2,
            m1 + m2 <= i64::MAX,
            forall|j: int| i <= j < cs.len() ==> #[trigger] cur[j] == sa[j],
            forall|j: int| 0 <= j < i ==> #[trigger] cur[j] == mg[j],
        decreases cs.len() - i,
    {
        let c = calls[i];
        let ghost a0 = *a;
        let ghost prev = cur;
        assert(prev[i as int] == sa[i as int]);
        assert(call_rep(cs[i as int], a0.accs@[i as int], a0.sets@, i as int, prev[i as int]));
        assert(call_rep(cs[i as int], b.accs@[i as int], b.sets@, i as int, sb[i as int]));
        assert(call_inv(cs[i as int], sa[i as int], m1));
        assert(call_inv(cs[i as int], sb[i as int], m2));
        assert(mg[i as int] == call_merge(cs[i as int], sa[i as int], sb[i as int]));
        if c.distinct {
            distinct_merge(
                Ghost(c),
                &mut a.accs[i],
                &mut a.sets[i],
                &b.sets[i],
                Ghost(sa[i as int]),
                Ghost(sb[i as int]),
                Ghost((m1, m2)),
            );
        } else {
            match a.accs[i].merge(&b.accs[i]) {
                Ok(()) => {},
                Err(_) => {
                    // Unreachable: the counts fit (`m1 + m2 <= i64::MAX`).
                    proof {
                        assert(false);
                    }
                },
            }
        }
        proof {
            cur = cur.update(i as int, mg[i as int]);
            assert forall|j: int| 0 <= j < cs.len() implies #[trigger] call_rep(
                cs[j],
                a.accs@[j],
                a.sets@,
                j,
                cur[j],
            ) by {
                if j != i {
                    assert(call_rep(cs[j], a0.accs@[j], a0.sets@, j, prev[j]));
                    assert(a.accs@[j] == a0.accs@[j]);
                    if cs[j].distinct {
                        assert(a.sets@[j] == a0.sets@[j]);
                    }
                }
            }
        }
        i += 1;
    }
    assert(cur =~= mg);
}

// ===================================================================
// Executable: the group table
// ===================================================================


/// A single COUNT(*) needs only its counter. Keep this choice local
/// to the accumulator, after all grouping and argument evaluation.
enum Grp {
    Count(i64),
    General(GeneralGrp),
}

spec fn count_only(cs: Seq<AggCall>) -> bool {
    cs.len() == 1 && cs[0].f == AggFn::CountStar && !cs[0].distinct
}

spec fn counter_calls(n: i64) -> Seq<CallAbs> {
    seq![CallAbs { st: counted(n as int), seen: Seq::empty() }]
}

spec fn grp_rep(cs: Seq<AggCall>, g: Grp, s: Seq<CallAbs>, nsets: usize) -> bool {
    match g {
        Grp::Count(n) => count_only(cs) && n >= 0 && s == counter_calls(n) && nsets_ok(cs, nsets),
        Grp::General(v) => !count_only(cs) && general_rep(cs, v, s, nsets),
    }
}

fn grp_new(calls: &Vec<AggCall>, nsets: usize) -> (g: Grp)
    requires
        nsets_ok(calls@, nsets),
    ensures
        grp_rep(calls@, g, grp_init(calls@), nsets),
{
    if calls.len() == 1 && matches!(calls[0].f, AggFn::CountStar) && !calls[0].distinct {
        assert(grp_init(calls@) =~= counter_calls(0));
        Grp::Count(0)
    } else {
        Grp::General(general_new(calls, nsets))
    }
}

fn grp_merge_exec(
    calls: &Vec<AggCall>,
    a: &mut Grp,
    b: &Grp,
    Ghost(sa): Ghost<Seq<CallAbs>>,
    Ghost(sb): Ghost<Seq<CallAbs>>,
    Ghost(m): Ghost<(int, int)>,
    Ghost(nsets): Ghost<usize>,
)
    requires
        grp_rep(calls@, *old(a), sa, nsets),
        grp_rep(calls@, *b, sb, nsets),
        grp_inv(calls@, sa, m.0),
        grp_inv(calls@, sb, m.1),
        0 <= m.0,
        0 <= m.1,
        m.0 + m.1 <= i64::MAX,
    ensures
        grp_rep(calls@, *final(a), grp_merge(calls@, sa, sb), nsets),
{
    match (a, b) {
        (Grp::Count(x), Grp::Count(y)) => {
            assert(call_inv(calls@[0], sa[0], m.0));
            assert(call_inv(calls@[0], sb[0], m.1));
            *x = *x + *y;
            assert(grp_merge(calls@, sa, sb) =~= counter_calls(*x));
        },
        (Grp::General(x), Grp::General(y)) => {
            general_merge_exec(calls, x, y, Ghost(sa), Ghost(sb), Ghost(m), Ghost(nsets));
        },
        _ => { assert(false); },
    }
}

fn grp_finish_exec(
    calls: &Vec<AggCall>,
    g: &Grp,
    row: Vec<Value>,
    Ghost(s): Ghost<Seq<CallAbs>>,
    Ghost(nsets): Ghost<usize>,
) -> (r: Result<Vec<Value>, EvalError>)
    requires
        grp_rep(calls@, *g, s, nsets),
    ensures
        match grp_finish(calls@, s) {
            Ok(o) => r is Ok && r->Ok_0.deep_view() == row.deep_view() + o,
            Err(e) => r == Err::<Vec<Value>, EvalError>(e),
        },
{
    match g {
        Grp::General(v) => general_finish_exec(calls, v, row, Ghost(s), Ghost(nsets)),
        Grp::Count(n) => {
            let ghost st = s.map_values(|c: CallAbs| c.st);
            assert(st[0] == s[0].st);
            assert(calls_finish(calls@, st, 0) == Ok::<Seq<Val>, EvalError>(Seq::<Val>::empty()));
            let mut row = row;
            let ghost before = row.deep_view();
            row.push(Value::Int(*n));
            assert(row.deep_view() =~= before + seq![Val::Int(*n)]);
            Ok(row)
        },
    }
}

#[inline(always)]
fn grp_step_exec(calls: &Vec<AggCall>, g: &mut Grp, buf: &Vec<Value>, Ghost(s0): Ghost<Seq<CallAbs>>, Ghost(
    nsets,
): Ghost<usize>) -> (r: Result<(), EvalError>)
    requires
        grp_rep(calls@, *old(g), s0, nsets),
        forall|i: int| 0 <= i < calls@.len() ==> call_wf(#[trigger] calls@[i], buf@.len() as int),
    ensures
        match grp_step(calls@, s0, buf.deep_view(), calls@.len() as int) {
            Ok(s1) => r is Ok && grp_rep(calls@, *final(g), s1, nsets),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    match g {
        Grp::General(v) => general_step_exec(calls, v, buf, Ghost(s0), Ghost(nsets)),
        Grp::Count(x) => {
            let ghost args = buf.deep_view();
            assert(grp_step(calls@, s0, args, 0) == Ok::<Seq<CallAbs>, EvalError>(Seq::<CallAbs>::empty()));
            if *x == i64::MAX {
                return Err(EvalError::Overflow);
            }
            *x = *x + 1;
            assert(grp_step(calls@, s0, args, 1)->Ok_0 =~= counter_calls(*x));
            Ok(())
        },
    }
}

#[inline(always)]
fn grp_step_lanes<'a, const DISTINCT: bool>(
    calls: &Vec<AggCall>,
    g: &mut Grp,
    vs: &Vec<Vect<'a>>,
    i: usize,
    Ghost(n): Ghost<usize>,
    Ghost(s0): Ghost<Seq<CallAbs>>,
    Ghost(nsets): Ghost<usize>,
) -> (r: Result<(), EvalError>)
    requires
        DISTINCT || nsets == 0,
        grp_rep(calls@, *old(g), s0, nsets),
        forall|c: int| 0 <= c < calls@.len() ==> call_wf(#[trigger] calls@[c], vs@.len() as int),
        i < n <= BATCH,
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
    ensures
        match grp_step(calls@, s0, lane_row(vs@, i as int), calls@.len() as int) {
            Ok(s1) => r is Ok && grp_rep(calls@, *final(g), s1, nsets),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    match g {
        Grp::General(v) => general_step_lanes::<DISTINCT>(calls, v, vs, i, Ghost(n), Ghost(s0), Ghost(nsets)),
        Grp::Count(x) => {
            let ghost args = lane_row(vs@, i as int);
            assert(grp_step(calls@, s0, args, 0) == Ok::<Seq<CallAbs>, EvalError>(Seq::<CallAbs>::empty()));
            if *x == i64::MAX {
                return Err(EvalError::Overflow);
            }
            *x = *x + 1;
            assert(grp_step(calls@, s0, args, 1)->Ok_0 =~= counter_calls(*x));
            Ok(())
        },
    }
}

/// The groups. With GROUP BY: the keys in first-occurrence order (indexed),
/// and the aggregates of each, at the same position. Without: the one group
/// (key `[]`) in `one`, and `idx` and `groups` stay empty, so a query
/// allocates no index and hashes nothing.
struct GroupTable {
    idx: KeyIndex<Vec<Value>>,
    groups: Vec<Grp>,
    one: Grp,
}

spec fn tbl_rep(q: GroupQ, t: GroupTable, a: TblAbs, nsets: usize) -> bool {
    &&& forall|k: Seq<Val>|
        #![trigger a.grp.dom().contains(k)]
        #![trigger a.keys.contains(k)]
        a.grp.dom().contains(k) <==> a.keys.contains(k)
    &&& nsets_ok(q.cs, nsets)
    &&& if q.nkeys == 0 {
        &&& a.keys == seq![Seq::<Val>::empty()]
        &&& grp_rep(q.cs, t.one, a.grp[Seq::<Val>::empty()], nsets)
    } else {
        &&& t.idx.wf()
        &&& t.idx.kv() == a.keys
        &&& t.groups@.len() == a.keys.len()
        &&& forall|i: int| 0 <= i < a.keys.len() ==> grp_rep(q.cs, #[trigger] t.groups@[i], a.grp[a.keys[i]], nsets)
    }
}

fn tbl_new(plan: &GroupAgg, nsets: usize) -> (t: GroupTable)
    requires
        nsets_ok(plan.calls@, nsets),
    ensures
        tbl_rep(plan.q(), t, tbl_init(plan.q()), nsets),
{
    let ghost q = plan.q();
    let idx: KeyIndex<Vec<Value>> = KeyIndex::new();
    let groups: Vec<Grp> = Vec::new();
    if plan.nkeys == 0 {
        let one = grp_new(&plan.calls, nsets);
        proof {
            let e = Seq::<Val>::empty();
            let a = tbl_init(q);
            assert(a.keys[0] == e);
            assert forall|k: Seq<Val>| #[trigger] a.grp.dom().contains(k) <==> a.keys.contains(k) by {
                if a.keys.contains(k) {
                    let i = choose|i: int| 0 <= i < a.keys.len() && a.keys[i] == k;
                    assert(i == 0);
                }
            }
        }
        GroupTable { idx, groups, one }
    } else {
        proof {
            assert(idx.kv() =~= tbl_init(q).keys);
        }
        // Unused with GROUP BY; allocates nothing.
        GroupTable { idx, groups, one: Grp::Count(0) }
    }
}

/// Fold one row into the table. `buf` is scratch space for the argument
/// values, reused across rows. One index lookup; the key is copied only
/// for a new group.
fn tbl_row_exec<R: RowView>(
    plan: &GroupAgg,
    nsets: usize,
    t: &mut GroupTable,
    row: &R,
    buf: &mut Vec<Value>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        row.wf(),
        tbl_rep(plan.q(), *old(t), a0, nsets),
    ensures
        match tbl_row(plan.q(), a0, row.row()) {
            Ok(a1) => r is Ok && tbl_rep(plan.q(), *final(t), a1, nsets),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    match pred_exec(&plan.pred, row) {
        Err(e) => {
            return Err(e);
        },
        Ok(false) => {
            return Ok(());
        },
        Ok(true) => {},
    }
    buf.clear();
    let mut k: usize = 0;
    assert(plan.args@.take(0) =~= Seq::<Expr>::empty());
    assert(buf.deep_view() =~= Seq::<Val>::empty());
    while k < plan.args.len()
        invariant
            k <= plan.args@.len(),
            row.wf(),
            plan.wf(),
            *t == *old(t),
            pred_holds(plan.pred, row.row()) == Ok::<bool, EvalError>(true),
            buf@.len() == k,
            eval_list(plan.args@.take(k as int), row.row()) == Ok::<Seq<Val>, EvalError>(buf.deep_view()),
        decreases plan.args.len() - k,
    {
        assert(plan.args@.take(k + 1).drop_last() =~= plan.args@.take(k as int));
        assert(plan.args@.take(k + 1).last() == plan.args@[k as int]);
        match eval_in(&plan.args[k], row) {
            Ok(v) => {
                let ghost old_buf = buf.deep_view();
                buf.push(to_value(v));
                assert(buf.deep_view() =~= old_buf.push(v@));
            },
            Err(x) => {
                proof {
                    assert(eval(plan.args@[k as int], row.row()) == Err::<Val, EvalError>(x));
                    assert(eval_list(plan.args@.take(k + 1), row.row()) == Err::<Seq<Val>, EvalError>(x));
                    lemma_eval_list_err_extends(plan.args@, k + 1, row.row());
                }
                return Err(x);
            },
        }
        k += 1;
    }
    assert(plan.args@.take(k as int) =~= plan.args@);
    let ghost q = plan.q();
    let ghost cs = plan.calls@;
    let ghost vs = buf.deep_view();
    let ghost key = vs.take(plan.nkeys as int);
    proof {
        assert forall|i: int| 0 <= i < cs.len() implies call_wf(#[trigger] cs[i], buf@.len() as int) by {
            assert(call_wf(plan.calls@[i], plan.args@.len() as int));
        }
    }
    if plan.nkeys == 0 {
        // The one group, without a lookup.
        proof {
            assert(key =~= Seq::<Val>::empty());
            assert(a0.keys[0] == key);
            assert(a0.keys.contains(key));
        }
        let ghost g0 = a0.grp[key];
        grp_step_exec(&plan.calls, &mut t.one, buf, Ghost(g0), Ghost(nsets))?;
        proof {
            let g1 = grp_step(cs, g0, vs, cs.len() as int)->Ok_0;
            let a1 = TblAbs { keys: push_key(a0.keys, key), grp: a0.grp.insert(key, g1) };
            assert(a1.keys == a0.keys);
            assert forall|k: Seq<Val>| #[trigger] a1.grp.dom().contains(k) <==> a1.keys.contains(k) by {
                assert(a0.grp.dom().contains(k) <==> a0.keys.contains(k));
            }
        }
        return Ok(());
    }
    let nk = plan.nkeys;
    let ks = vstd::slice::slice_subrange(buf.as_slice(), 0, nk);
    let h = row_hash(ks);
    proof {
        assert(values_view(ks@) =~= key);
    }
    match t.idx.find(&ValuesRow { vals: ks }, h) {
        Some(i) => {
            let ghost t0 = *t;
            proof {
                assert(a0.keys[i as int] == key);
                assert(a0.keys.contains(key));
                assert(a0.grp.dom().contains(key));
                assert(grp_rep(cs, t0.groups@[i as int], a0.grp[a0.keys[i as int]], nsets));
            }
            let ghost g0 = a0.grp[key];
            grp_step_exec(&plan.calls, &mut t.groups[i], buf, Ghost(g0), Ghost(nsets))?;
            proof {
                let g1 = grp_step(cs, g0, vs, cs.len() as int)->Ok_0;
                let a1 = TblAbs { keys: push_key(a0.keys, key), grp: a0.grp.insert(key, g1) };
                assert(a1.keys == a0.keys);
                assert forall|k: Seq<Val>| #[trigger] a1.grp.dom().contains(k) <==> a1.keys.contains(k) by {
                    assert(a0.grp.dom().contains(k) <==> a0.keys.contains(k));
                }
                assert forall|j: int| 0 <= j < a1.keys.len() implies grp_rep(
                    cs,
                    #[trigger] t.groups@[j],
                    a1.grp[a1.keys[j]],
                    nsets,
                ) by {
                    if j != i {
                        assert(t.groups@[j] == t0.groups@[j]);
                        assert(a0.keys[j] != key);
                        assert(grp_rep(cs, t0.groups@[j], a0.grp[a0.keys[j]], nsets));
                    }
                }
            }
        },
        None => {
            let ghost t0 = *t;
            proof {
                assert(!a0.keys.contains(key));
                assert(!a0.grp.dom().contains(key));
            }
            let mut g = grp_new(&plan.calls, nsets);
            grp_step_exec(&plan.calls, &mut g, buf, Ghost(grp_init(cs)), Ghost(nsets))?;
            let kv = clone_vals(ks);
            t.idx.push(kv, h);
            t.groups.push(g);
            proof {
                let g1 = grp_step(cs, grp_init(cs), vs, cs.len() as int)->Ok_0;
                let a1 = TblAbs { keys: push_key(a0.keys, key), grp: a0.grp.insert(key, g1) };
                let n0 = a0.keys.len();
                assert(a1.keys == a0.keys.push(key));
                lemma_push_key(a0.keys, key);
                assert forall|k: Seq<Val>| #[trigger] a1.grp.dom().contains(k) <==> a1.keys.contains(k) by {
                    assert(a0.grp.dom().contains(k) <==> a0.keys.contains(k));
                    assert(a1.keys.contains(k) <==> (a0.keys.contains(k) || k == key));
                }
                assert forall|j: int| 0 <= j < a1.keys.len() implies grp_rep(
                    cs,
                    #[trigger] t.groups@[j],
                    a1.grp[a1.keys[j]],
                    nsets,
                ) by {
                    if j < n0 {
                        assert(t.groups@[j] == t0.groups@[j]);
                        assert(a1.keys[j] == a0.keys[j]);
                        assert(a0.keys[j] != key);
                        assert(grp_rep(cs, t0.groups@[j], a0.grp[a0.keys[j]], nsets));
                    } else {
                        assert(j == n0);
                        assert(a1.keys[j] == key);
                    }
                }
            }
        },
    }
    Ok(())
}

// ===================================================================
// Executable: the vector path (a batch of leaf rows at a time)
// ===================================================================

/// A one-column integer key in `0 .. DMAP_MAX` finds its group by direct
/// indexing (`dmap`) instead of hashing.
const DMAP_MAX: usize = 4096;

/// `dmap[x]` is 0 or one plus the position of the key `[x]`.
spec fn dmap_ok(dmap: Seq<usize>, keys: Seq<Seq<Val>>) -> bool {
    forall|x: int|
        0 <= x < dmap.len() && #[trigger] dmap[x] > 0 ==> dmap[x] - 1 < keys.len() && keys[dmap[x] - 1]
            == seq![Val::Int(x as i64)]
}

/// The keys only grow.
proof fn lemma_dmap_keys(dmap: Seq<usize>, k0: Seq<Seq<Val>>, k1: Seq<Seq<Val>>)
    requires
        dmap_ok(dmap, k0),
        k0.len() <= k1.len(),
        forall|j: int| 0 <= j < k0.len() ==> k1[j] == k0[j],
    ensures
        dmap_ok(dmap, k1),
{
    assert forall|x: int| 0 <= x < dmap.len() && #[trigger] dmap[x] > 0 implies dmap[x] - 1 < k1.len()
        && k1[dmap[x] - 1] == seq![Val::Int(x as i64)] by {
        assert(k1[dmap[x] - 1] == k0[dmap[x] - 1]);
    }
}

/// A row only adds its key.
proof fn lemma_tbl_row_keys(q: GroupQ, t: TblAbs, row: Seq<Val>)
    ensures
        tbl_row(q, t, row) is Ok ==> t.keys.len() <= tbl_row(q, t, row)->Ok_0.keys.len() && forall|j: int|
            0 <= j < t.keys.len() ==> #[trigger] tbl_row(q, t, row)->Ok_0.keys[j] == t.keys[j],
{
}

/// A row whose WHERE held and whose arguments evaluated to `vs`.
spec fn tbl_vals(q: GroupQ, t: TblAbs, vs: Seq<Val>) -> Result<TblAbs, EvalError> {
    let key = vs.take(q.nkeys);
    match grp_step(q.cs, tbl_get(q.cs, t, key), vs, q.cs.len() as int) {
        Err(e) => Err(e),
        Ok(g) => Ok(TblAbs { keys: push_key(t.keys, key), grp: t.grp.insert(key, g) }),
    }
}

/// The rows of a batch.
spec fn batch_rows<'a>(b: Batch<'a>) -> Seq<Seq<Val>> {
    ents_rows(b.leaf.entries().subrange(b.lo as int, b.lo + b.n))
}

/// A copy of a row read through a view.
fn view_vals<R: RowView>(r: &R, extra: usize) -> (o: Vec<Value>)
    requires
        r.wf(),
    ensures
        o.deep_view() == r.row(),
{
    let n = r.ncols();
    // The fold moves this key into its output row. Reserve result
    // columns alongside the key, bounded by the key width so wide
    // aggregate lists cannot dominate transient morsel memory.
    let cap = if extra <= n && extra <= usize::MAX - n { n + extra } else { n };
    let mut o: Vec<Value> = Vec::with_capacity(cap);
    let mut k: usize = 0;
    while k < n
        invariant
            r.wf(),
            n == r.row().len(),
            0 <= k <= n,
            o@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] o@[j]@ == r.row()[j],
        decreases n - k,
    {
        o.push(ref_value(&r.col(k)));
        k += 1;
    }
    assert(o.deep_view() =~= r.row());
    o
}

/// One argument of a DISTINCT call, borrowed until a probe misses.
struct LaneArg<'a> {
    v: ValRef<'a>,
}

impl<'a> RowView for LaneArg<'a> {
    closed spec fn wf(&self) -> bool { true }

    closed spec fn row(&self) -> Seq<Val> { seq![self.v@] }

    fn ncols(&self) -> (n: usize) { 1 }

    #[inline(always)]
    fn col(&self, _c: usize) -> (v: ValRef<'_>) {
        match &self.v {
            ValRef::Null => ValRef::Null,
            ValRef::Int(x) => ValRef::Int(*x),
            ValRef::Bool(x) => ValRef::Bool(*x),
            ValRef::Bytes(x) => ValRef::Bytes(x),
            ValRef::Owned(x) => ValRef::Bytes(x.as_slice()),
        }
    }
}

/// `general_step_exec` on lane `i` of the argument batch `vs`. Keep the
/// plain loop specialized so it never probes the sets or inspects flags.
#[inline(always)]
fn general_step_lanes<'a, const DISTINCT: bool>(
    calls: &Vec<AggCall>,
    g: &mut GeneralGrp,
    vs: &Vec<Vect<'a>>,
    i: usize,
    Ghost(n): Ghost<usize>,
    Ghost(s0): Ghost<Seq<CallAbs>>,
    Ghost(nsets): Ghost<usize>,
) -> (r: Result<(), EvalError>)
    requires
        DISTINCT || nsets == 0,
        general_rep(calls@, *old(g), s0, nsets),
        forall|c: int| 0 <= c < calls@.len() ==> call_wf(#[trigger] calls@[c], vs@.len() as int),
        i < n <= BATCH,
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
    ensures
        match grp_step(calls@, s0, lane_row(vs@, i as int), calls@.len() as int) {
            Ok(s1) => r is Ok && general_rep(calls@, *final(g), s1, nsets),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost cs = calls@;
    let ghost row = lane_row(vs@, i as int);
    let ghost mut cur = s0;
    let mut c: usize = 0;
    assert(cur.take(0) =~= Seq::<CallAbs>::empty());
    while c < calls.len()
        invariant
            cs == calls@,
            row == lane_row(vs@, i as int),
            DISTINCT || nsets == 0,
            c <= cs.len(),
            i < n <= BATCH,
            forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
            forall|q: int| 0 <= q < cs.len() ==> call_wf(#[trigger] cs[q], vs@.len() as int),
            general_rep(cs, *g, cur, nsets),
            s0.len() == cs.len(),
            forall|j: int| c <= j < cs.len() ==> #[trigger] cur[j] == s0[j],
            grp_step(cs, s0, row, c as int) == Ok::<Seq<CallAbs>, EvalError>(cur.take(c as int)),
        decreases cs.len() - c,
    {
        let call = calls[c];
        let ghost ci = cur[c as int];
        let ghost arg = call_arg(call, row);
        let ghost g0 = *g;
        assert(call == cs[c as int]);
        assert(call_wf(cs[c as int], vs@.len() as int));
        assert(call_rep(cs[c as int], g0.accs@[c as int], g0.sets@, c as int, ci));
        let res = if DISTINCT && call.distinct {
            match call.arg {
                None => Ok(()),
                Some(k) => {
                    let one = LaneArg { v: lane_ref(&vs[k], i, Ghost(n)) };
                    assert(one.row()[0] == arg);
                    let h = view_hash(&one);
                    distinct_step(Ghost(call), &mut g.accs[c], &mut g.sets[c], &one, h, Ghost(ci))
                },
            }
        } else {
            assert(!call.distinct);
            let v: ValRef<'a> = match call.arg {
                Some(k) => lane_ref(&vs[k], i, Ghost(n)),
                None => ValRef::Null,
            };
            assert(v@ == arg);
            g.accs[c].update_ref(&v)
        };
        if let Err(e) = res {
            proof {
                assert(call_step(cs[c as int], s0[c as int], arg) == Err::<CallAbs, EvalError>(e));
                assert(grp_step(cs, s0, row, c + 1) == Err::<Seq<CallAbs>, EvalError>(e));
                lemma_grp_step_err(cs, s0, row, c + 1, cs.len() as int);
            }
            return Err(e);
        }
        proof {
            let s = call_step(cs[c as int], ci, arg)->Ok_0;
            let prev = cur;
            cur = cur.update(c as int, s);
            assert(cur.take(c + 1) =~= prev.take(c as int).push(s));
            assert(g.accs@.len() == cs.len());
            assert forall|j: int| 0 <= j < cs.len() implies #[trigger] call_rep(
                cs[j],
                g.accs@[j],
                g.sets@,
                j,
                cur[j],
            ) by {
                if j != c {
                    assert(call_rep(cs[j], g0.accs@[j], g0.sets@, j, prev[j]));
                    assert(g.accs@[j] == g0.accs@[j]);
                    if cs[j].distinct {
                        assert(g.sets@[j] == g0.sets@[j]);
                    }
                }
            }
        }
        c += 1;
    }
    assert(cur.take(cs.len() as int) =~= cur);
    Ok(())
}

/// Fold lane `i` into the existing group at position `gi`.
#[inline(always)]
fn tbl_lane_at<'a>(
    plan: &GroupAgg,
    t: &mut GroupTable,
    gi: usize,
    vs: &Vec<Vect<'a>>,
    i: usize,
    Ghost(n): Ghost<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        tbl_rep(plan.q(), *old(t), a0, 0),
        vs@.len() == plan.args@.len(),
        i < n <= BATCH,
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
        gi < a0.keys.len(),
        a0.keys[gi as int] == lane_row(vs@, i as int).take(plan.nkeys as int),
    ensures
        match tbl_vals(plan.q(), a0, lane_row(vs@, i as int)) {
            Ok(a1) => r is Ok && tbl_rep(plan.q(), *final(t), a1, 0) && a1.keys == a0.keys,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost cs = plan.calls@;
    let ghost vrow = lane_row(vs@, i as int);
    let ghost key = vrow.take(plan.nkeys as int);
    let ghost t0 = *t;
    proof {
        assert forall|c: int| 0 <= c < cs.len() implies call_wf(#[trigger] cs[c], vs@.len() as int) by {
            assert(call_wf(plan.calls@[c], plan.args@.len() as int));
        }
        assert(a0.keys.contains(key));
        assert(a0.grp.dom().contains(key));
        assert(grp_rep(cs, t0.groups@[gi as int], a0.grp[a0.keys[gi as int]], 0));
    }
    let ghost g0 = a0.grp[key];
    grp_step_lanes::<false>(&plan.calls, &mut t.groups[gi], vs, i, Ghost(n), Ghost(g0), Ghost(0))?;
    proof {
        let g1 = grp_step(cs, g0, vrow, cs.len() as int)->Ok_0;
        let a1 = TblAbs { keys: push_key(a0.keys, key), grp: a0.grp.insert(key, g1) };
        assert(a1.keys == a0.keys);
        assert forall|k: Seq<Val>| #[trigger] a1.grp.dom().contains(k) <==> a1.keys.contains(k) by {
            assert(a0.grp.dom().contains(k) <==> a0.keys.contains(k));
        }
        assert forall|j: int| 0 <= j < a1.keys.len() implies grp_rep(
            cs,
            #[trigger] t.groups@[j],
            a1.grp[a1.keys[j]],
            0,
        ) by {
            if j != gi {
                assert(t.groups@[j] == t0.groups@[j]);
                assert(a0.keys[j] != key);
                assert(grp_rep(cs, t0.groups@[j], a0.grp[a0.keys[j]], 0));
            }
        }
    }
    Ok(())
}

/// Record that the key `[slot]` is at position `gi`.
fn dmap_set(dmap: &mut Vec<usize>, slot: usize, gi: usize, Ghost(keys): Ghost<Seq<Seq<Val>>>)
    requires
        dmap_ok(old(dmap)@, keys),
        slot < DMAP_MAX,
        gi < keys.len(),
        keys[gi as int] == seq![Val::Int(slot as i64)],
    ensures
        dmap_ok(final(dmap)@, keys),
{
    if dmap.is_empty() {
        *dmap = vec![0usize; DMAP_MAX];
        assert forall|x: int| 0 <= x < dmap@.len() implies #[trigger] dmap@[x] == 0 by {}
    }
    if slot < dmap.len() && gi < usize::MAX {
        let ghost d0 = dmap@;
        dmap.set(slot, gi + 1);
        assert forall|x: int| 0 <= x < dmap@.len() && #[trigger] dmap@[x] > 0 implies dmap@[x] - 1 < keys.len()
            && keys[dmap@[x] - 1] == seq![Val::Int(x as i64)] by {
            if x != slot {
                assert(d0[x] == dmap@[x]);
            }
        }
    }
}

/// `tbl_row_exec` without GROUP BY on lane `i` of the argument batch `vs`,
/// once WHERE has kept the row: the one group, without a lookup.
#[inline(always)]
fn tbl_lane_one<'a, const DISTINCT: bool>(
    plan: &GroupAgg,
    t: &mut GroupTable,
    vs: &Vec<Vect<'a>>,
    i: usize,
    Ghost(n): Ghost<usize>,
    Ghost(a0): Ghost<TblAbs>,
    Ghost(nsets): Ghost<usize>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys == 0,
        DISTINCT || nsets == 0,
        tbl_rep(plan.q(), *old(t), a0, nsets),
        vs@.len() == plan.args@.len(),
        i < n <= BATCH,
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
    ensures
        match tbl_vals(plan.q(), a0, lane_row(vs@, i as int)) {
            Ok(a1) => r is Ok && tbl_rep(plan.q(), *final(t), a1, nsets) && a1.keys == a0.keys,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost cs = plan.calls@;
    let ghost vrow = lane_row(vs@, i as int);
    let ghost key = vrow.take(plan.nkeys as int);
    proof {
        assert forall|c: int| 0 <= c < cs.len() implies call_wf(#[trigger] cs[c], vs@.len() as int) by {
            assert(call_wf(plan.calls@[c], plan.args@.len() as int));
        }
        assert(key =~= Seq::<Val>::empty());
        assert(a0.keys[0] == key);
        assert(a0.keys.contains(key));
    }
    let ghost g0 = a0.grp[key];
    grp_step_lanes::<DISTINCT>(&plan.calls, &mut t.one, vs, i, Ghost(n), Ghost(g0), Ghost(nsets))?;
    proof {
        let g1 = grp_step(cs, g0, vrow, cs.len() as int)->Ok_0;
        let a1 = TblAbs { keys: push_key(a0.keys, key), grp: a0.grp.insert(key, g1) };
        assert(a1.keys == a0.keys);
        assert forall|k: Seq<Val>| #[trigger] a1.grp.dom().contains(k) <==> a1.keys.contains(k) by {
            assert(a0.grp.dom().contains(k) <==> a0.keys.contains(k));
        }
    }
    Ok(())
}

/// `tbl_row_exec` with GROUP BY on lane `i` of the argument batch `vs`,
/// once WHERE has kept the row. With `SMALL`, a one-column key that is a
/// small integer finds its group through `dmap`, and the hash path is out
/// of line.
#[inline(always)]
fn tbl_lane_exec<'a, const SMALL: bool>(
    plan: &GroupAgg,
    t: &mut GroupTable,
    vs: &Vec<Vect<'a>>,
    i: usize,
    Ghost(n): Ghost<usize>,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        tbl_rep(plan.q(), *old(t), a0, 0),
        vs@.len() == plan.args@.len(),
        i < n <= BATCH,
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
        dmap_ok(old(dmap)@, a0.keys),
    ensures
        match tbl_vals(plan.q(), a0, lane_row(vs@, i as int)) {
            Ok(a1) => r is Ok && tbl_rep(plan.q(), *final(t), a1, 0) && dmap_ok(final(dmap)@, a1.keys),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost cs = plan.calls@;
    let ghost vrow = lane_row(vs@, i as int);
    let ghost key = vrow.take(plan.nkeys as int);
    proof {
        assert forall|c: int| 0 <= c < cs.len() implies call_wf(#[trigger] cs[c], vs@.len() as int) by {
            assert(call_wf(plan.calls@[c], plan.args@.len() as int));
        }
    }
    // A one-column key that is a small non-negative integer: its slot.
    let mut slot: usize = DMAP_MAX;
    if SMALL && plan.nkeys == 1 {
        if let ValRef::Int(x) = lane_ref(&vs[0], i, Ghost(n)) {
            if 0 <= x && x < DMAP_MAX as i64 {
                slot = x as usize;
                assert(key =~= seq![Val::Int(slot as i64)]);
            }
        }
    }
    if slot < DMAP_MAX && slot < dmap.len() && dmap[slot] > 0 {
        let gi = dmap[slot] - 1;
        assert(dmap@[slot as int] > 0);
        tbl_lane_at(plan, t, gi, vs, i, Ghost(n), Ghost(a0))?;
        return Ok(());
    }
    let kr = LaneRow { vs, i, n: Ghost(n), nk: plan.nkeys };
    if SMALL {
        tbl_lane_cold(plan, t, &kr, slot, dmap, Ghost(a0))
    } else {
        tbl_lane_new(plan, t, &kr, slot, dmap, Ghost(a0))
    }
}

/// `tbl_lane_exec` past the small-key map: the key's hash, then its group
/// (found, or new) and, for a small key, its `dmap` slot.
#[inline(always)]
fn tbl_lane_new<'a>(
    plan: &GroupAgg,
    t: &mut GroupTable,
    kr: &LaneRow<'a, '_>,
    slot: usize,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        tbl_rep(plan.q(), *old(t), a0, 0),
        kr.wf(),
        kr.nk == plan.nkeys,
        kr.vs@.len() == plan.args@.len(),
        dmap_ok(old(dmap)@, a0.keys),
        slot < DMAP_MAX ==> kr.row() == seq![Val::Int(slot as i64)],
    ensures
        match tbl_vals(plan.q(), a0, lane_row(kr.vs@, kr.i as int)) {
            Ok(a1) => r is Ok && tbl_rep(plan.q(), *final(t), a1, 0) && dmap_ok(final(dmap)@, a1.keys),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let vs = kr.vs;
    let i = kr.i;
    let ghost cs = plan.calls@;
    let ghost vrow = lane_row(vs@, i as int);
    let ghost key = vrow.take(plan.nkeys as int);
    proof {
        assert forall|c: int| 0 <= c < cs.len() implies call_wf(#[trigger] cs[c], vs@.len() as int) by {
            assert(call_wf(plan.calls@[c], plan.args@.len() as int));
        }
    }
    let h = view_hash(kr);
    match t.idx.find(kr, h) {
        Some(gi) => {
            tbl_lane_at(plan, t, gi, vs, i, kr.n, Ghost(a0))?;
            if slot < DMAP_MAX {
                dmap_set(dmap, slot, gi, Ghost(a0.keys));
            }
        },
        None => {
            let ghost t0 = *t;
            proof {
                assert(!a0.keys.contains(key));
                assert(!a0.grp.dom().contains(key));
            }
            let mut g = grp_new(&plan.calls, 0);
            grp_step_lanes::<false>(&plan.calls, &mut g, vs, i, kr.n, Ghost(grp_init(cs)), Ghost(0))?;
            let kv = view_vals(kr, plan.calls.len());
            let gi = t.groups.len();
            t.idx.push(kv, h);
            t.groups.push(g);
            let ghost a1 = TblAbs {
                keys: push_key(a0.keys, key),
                grp: a0.grp.insert(key, grp_step(cs, grp_init(cs), vrow, cs.len() as int)->Ok_0),
            };
            proof {
                let n0 = a0.keys.len();
                assert(a1.keys == a0.keys.push(key));
                lemma_push_key(a0.keys, key);
                assert forall|k: Seq<Val>| #[trigger] a1.grp.dom().contains(k) <==> a1.keys.contains(k) by {
                    assert(a0.grp.dom().contains(k) <==> a0.keys.contains(k));
                    assert(a1.keys.contains(k) <==> (a0.keys.contains(k) || k == key));
                }
                assert forall|j: int| 0 <= j < a1.keys.len() implies grp_rep(
                    cs,
                    #[trigger] t.groups@[j],
                    a1.grp[a1.keys[j]],
                    0,
                ) by {
                    if j < n0 {
                        assert(t.groups@[j] == t0.groups@[j]);
                        assert(a1.keys[j] == a0.keys[j]);
                        assert(a0.keys[j] != key);
                        assert(grp_rep(cs, t0.groups@[j], a0.grp[a0.keys[j]], 0));
                    } else {
                        assert(j == n0);
                        assert(a1.keys[j] == key);
                    }
                }
                lemma_dmap_keys(dmap@, a0.keys, a1.keys);
            }
            if slot < DMAP_MAX {
                dmap_set(dmap, slot, gi, Ghost(a1.keys));
            }
        },
    }
    Ok(())
}

/// `tbl_lane_new` out of line, for the loop over a one-column key, where
/// `dmap` finds most groups: inlined there, the hash's constants were
/// loaded on every lane.
#[inline(never)]
fn tbl_lane_cold<'a>(
    plan: &GroupAgg,
    t: &mut GroupTable,
    kr: &LaneRow<'a, '_>,
    slot: usize,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        tbl_rep(plan.q(), *old(t), a0, 0),
        kr.wf(),
        kr.nk == plan.nkeys,
        kr.vs@.len() == plan.args@.len(),
        dmap_ok(old(dmap)@, a0.keys),
        slot < DMAP_MAX ==> kr.row() == seq![Val::Int(slot as i64)],
    ensures
        match tbl_vals(plan.q(), a0, lane_row(kr.vs@, kr.i as int)) {
            Ok(a1) => r is Ok && tbl_rep(plan.q(), *final(t), a1, 0) && dmap_ok(final(dmap)@, a1.keys),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    tbl_lane_new(plan, t, kr, slot, dmap, Ghost(a0))
}

/// The lane loop of `tbl_batch_vec` without GROUP BY: each kept lane into
/// the one group. Out of line, so that its code is its own: beside the
/// keyed loop, any change to that loop moved the registers of this one.
#[inline(never)]
fn tbl_lanes_one<'a, const DISTINCT: bool>(
    plan: &'a GroupAgg,
    t: &mut GroupTable,
    b: &Batch<'a>,
    keep: &[bool; BATCH],
    vs: &Vec<Vect<'a>>,
    Ghost(a0): Ghost<TblAbs>,
    Ghost(nsets): Ghost<usize>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys == 0,
        DISTINCT || nsets == 0,
        b.wf(),
        tbl_rep(plan.q(), *old(t), a0, nsets),
        vs@.len() == plan.args@.len(),
        forall|k: int| 0 <= k < plan.args@.len() ==> #[trigger] holds(plan.args@[k], *b, *keep, vs@[k]),
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], b.n as int),
        forall|j: int| 0 <= j < b.n ==> pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(#[trigger] keep[j]),
    ensures
        match tbl_rows_from(plan.q(), a0, batch_rows(*b)) {
            Ok(a1) => r == Ok::<(), EvalError>(()) && tbl_rep(plan.q(), *final(t), a1, nsets) && a1.keys == a0.keys,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost q = plan.q();
    let ghost rows = batch_rows(*b);
    let n = clamp(b.n);
    assert(rows.take(0) =~= Seq::<Seq<Val>>::empty());
    let ghost mut cur = a0;
    let mut i: usize = 0;
    while i < n
        invariant
            plan.wf(),
            plan.nkeys == 0,
            DISTINCT || nsets == 0,
            b.wf(),
            n == b.n,
            q == plan.q(),
            rows == batch_rows(*b),
            i <= n,
            vs@.len() == plan.args@.len(),
            forall|k: int| 0 <= k < plan.args@.len() ==> #[trigger] holds(plan.args@[k], *b, *keep, vs@[k]),
            forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
            forall|j: int| 0 <= j < b.n ==> pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(
                #[trigger] keep[j],
            ),
            tbl_rep(q, *t, cur, nsets),
            cur.keys == a0.keys,
            tbl_rows_from(q, a0, rows.take(i as int)) == Ok::<TblAbs, EvalError>(cur),
        decreases n - i,
    {
        let ghost row = b.row(i as int);
        proof {
            assert(rows.take(i + 1).drop_last() =~= rows.take(i as int));
            assert(rows.take(i + 1).last() == row);
            assert(pred_holds(plan.pred, row) == Ok::<bool, EvalError>(keep[i as int]));
        }
        if keep[i] {
            proof {
                lemma_eval_list_lanes(plan.args@, vs@, *b, *keep, i as int);
                assert(tbl_row(q, cur, row) == tbl_vals(q, cur, lane_row(vs@, i as int)));
            }
            match tbl_lane_one::<DISTINCT>(plan, t, vs, i, Ghost(n), Ghost(cur), Ghost(nsets)) {
                Ok(()) => {
                    proof {
                        cur = tbl_row(q, cur, row)->Ok_0;
                    }
                },
                Err(e) => {
                    proof {
                        assert(tbl_rows_from(q, a0, rows.take(i + 1)) == Err::<TblAbs, EvalError>(e));
                        assert(rows.take(i + 1) + rows.skip(i + 1) =~= rows);
                        lemma_tbl_rows_concat(q, a0, rows.take(i + 1), rows.skip(i + 1));
                    }
                    return Err(e);
                },
            }
        } else {
            assert(tbl_row(q, cur, row) == Ok::<TblAbs, EvalError>(cur));
        }
        i += 1;
    }
    assert(rows.take(n as int) =~= rows);
    Ok(())
}

/// The lane loop of `tbl_batch_vec` with GROUP BY: each kept lane into its
/// group. Each value of `SMALL` has its own copy out of line
/// (`tbl_lanes_small`, `tbl_lanes_keyed`), as `tbl_lanes_one` is.
#[inline(always)]
fn tbl_lanes_in<'a, const SMALL: bool>(
    plan: &'a GroupAgg,
    t: &mut GroupTable,
    b: &Batch<'a>,
    keep: &[bool; BATCH],
    vs: &Vec<Vect<'a>>,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        b.wf(),
        tbl_rep(plan.q(), *old(t), a0, 0),
        dmap_ok(old(dmap)@, a0.keys),
        vs@.len() == plan.args@.len(),
        forall|k: int| 0 <= k < plan.args@.len() ==> #[trigger] holds(plan.args@[k], *b, *keep, vs@[k]),
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], b.n as int),
        forall|j: int| 0 <= j < b.n ==> pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(#[trigger] keep[j]),
    ensures
        match tbl_rows_from(plan.q(), a0, batch_rows(*b)) {
            Ok(a1) => r == Ok::<(), EvalError>(()) && tbl_rep(plan.q(), *final(t), a1, 0) && dmap_ok(final(dmap)@, a1.keys),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost q = plan.q();
    let ghost rows = batch_rows(*b);
    let n = clamp(b.n);
    assert(rows.take(0) =~= Seq::<Seq<Val>>::empty());
    let ghost mut cur = a0;
    let mut i: usize = 0;
    while i < n
        invariant
            plan.wf(),
            plan.nkeys > 0,
            b.wf(),
            n == b.n,
            q == plan.q(),
            rows == batch_rows(*b),
            i <= n,
            vs@.len() == plan.args@.len(),
            forall|k: int| 0 <= k < plan.args@.len() ==> #[trigger] holds(plan.args@[k], *b, *keep, vs@[k]),
            forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], n as int),
            forall|j: int| 0 <= j < b.n ==> pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(
                #[trigger] keep[j],
            ),
            tbl_rep(q, *t, cur, 0),
            dmap_ok(dmap@, cur.keys),
            tbl_rows_from(q, a0, rows.take(i as int)) == Ok::<TblAbs, EvalError>(cur),
        decreases n - i,
    {
        let ghost row = b.row(i as int);
        proof {
            assert(rows.take(i + 1).drop_last() =~= rows.take(i as int));
            assert(rows.take(i + 1).last() == row);
            assert(pred_holds(plan.pred, row) == Ok::<bool, EvalError>(keep[i as int]));
        }
        if keep[i] {
            proof {
                lemma_eval_list_lanes(plan.args@, vs@, *b, *keep, i as int);
                assert(tbl_row(q, cur, row) == tbl_vals(q, cur, lane_row(vs@, i as int)));
            }
            match tbl_lane_exec::<SMALL>(plan, t, vs, i, Ghost(n), dmap, Ghost(cur)) {
                Ok(()) => {
                    proof {
                        cur = tbl_row(q, cur, row)->Ok_0;
                    }
                },
                Err(e) => {
                    proof {
                        assert(tbl_rows_from(q, a0, rows.take(i + 1)) == Err::<TblAbs, EvalError>(e));
                        assert(rows.take(i + 1) + rows.skip(i + 1) =~= rows);
                        lemma_tbl_rows_concat(q, a0, rows.take(i + 1), rows.skip(i + 1));
                    }
                    return Err(e);
                },
            }
        } else {
            assert(tbl_row(q, cur, row) == Ok::<TblAbs, EvalError>(cur));
        }
        i += 1;
    }
    assert(rows.take(n as int) =~= rows);
    Ok(())
}

/// `tbl_lanes_in` for a one-column key, which may be small.
#[inline(never)]
fn tbl_lanes_small<'a>(
    plan: &'a GroupAgg,
    t: &mut GroupTable,
    b: &Batch<'a>,
    keep: &[bool; BATCH],
    vs: &Vec<Vect<'a>>,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        b.wf(),
        tbl_rep(plan.q(), *old(t), a0, 0),
        dmap_ok(old(dmap)@, a0.keys),
        vs@.len() == plan.args@.len(),
        forall|k: int| 0 <= k < plan.args@.len() ==> #[trigger] holds(plan.args@[k], *b, *keep, vs@[k]),
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], b.n as int),
        forall|j: int| 0 <= j < b.n ==> pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(#[trigger] keep[j]),
    ensures
        match tbl_rows_from(plan.q(), a0, batch_rows(*b)) {
            Ok(a1) => r == Ok::<(), EvalError>(()) && tbl_rep(plan.q(), *final(t), a1, 0) && dmap_ok(final(dmap)@, a1.keys),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    tbl_lanes_in::<true>(plan, t, b, keep, vs, dmap, Ghost(a0))
}

/// `tbl_lanes_in` for a key of more than one column.
#[inline(never)]
fn tbl_lanes_keyed<'a>(
    plan: &'a GroupAgg,
    t: &mut GroupTable,
    b: &Batch<'a>,
    keep: &[bool; BATCH],
    vs: &Vec<Vect<'a>>,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
) -> (r: Result<(), EvalError>)
    requires
        plan.wf(),
        plan.nkeys > 0,
        b.wf(),
        tbl_rep(plan.q(), *old(t), a0, 0),
        dmap_ok(old(dmap)@, a0.keys),
        vs@.len() == plan.args@.len(),
        forall|k: int| 0 <= k < plan.args@.len() ==> #[trigger] holds(plan.args@[k], *b, *keep, vs@[k]),
        forall|k: int| 0 <= k < vs@.len() ==> vect_wf(#[trigger] vs@[k], b.n as int),
        forall|j: int| 0 <= j < b.n ==> pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(#[trigger] keep[j]),
    ensures
        match tbl_rows_from(plan.q(), a0, batch_rows(*b)) {
            Ok(a1) => r == Ok::<(), EvalError>(()) && tbl_rep(plan.q(), *final(t), a1, 0) && dmap_ok(final(dmap)@, a1.keys),
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    tbl_lanes_in::<false>(plan, t, b, keep, vs, dmap, Ghost(a0))
}

/// Fold one batch into the table on the vector path: WHERE as a mask, the
/// arguments as lanes, then each kept lane in order. `None` (a kernel
/// declined or a lane would fail) leaves the table as it was, and the
/// caller runs the batch per row.
fn tbl_batch_vec<'a>(
    plan: &'a GroupAgg,
    t: &mut GroupTable,
    b: &Batch<'a>,
    vs: &mut Vec<Vect<'a>>,
    dmap: &mut Vec<usize>,
    Ghost(a0): Ghost<TblAbs>,
    nsets: usize,
) -> (r: Option<Result<(), EvalError>>)
    requires
        plan.wf(),
        nsets == 0 || plan.nkeys == 0,
        b.wf(),
        tbl_rep(plan.q(), *old(t), a0, nsets),
        dmap_ok(old(dmap)@, a0.keys),
    ensures
        r is None ==> *final(t) == *old(t) && final(dmap)@ == old(dmap)@,
        r is Some ==> match tbl_rows_from(plan.q(), a0, batch_rows(*b)) {
            Ok(a1) => r == Some(Ok::<(), EvalError>(())) && tbl_rep(plan.q(), *final(t), a1, nsets) && dmap_ok(
                final(dmap)@,
                a1.keys,
            ),
            Err(e) => r == Some(Err::<(), EvalError>(e)),
        },
{
    let keep: [bool; BATCH] = match &plan.pred {
        Some(p) => match vec_keep(p, b) {
            Some(k) => k,
            None => {
                return None;
            },
        },
        None => [true; BATCH],
    };
    assert forall|j: int| 0 <= j < b.n implies pred_holds(plan.pred, b.row(j)) == Ok::<bool, EvalError>(
        #[trigger] keep[j],
    ) by {}
    if !vec_args(&plan.args, b, &keep, vs) {
        return None;
    }
    assert forall|k: int| 0 <= k < vs@.len() implies vect_wf(#[trigger] vs@[k], b.n as int) by {
        assert(holds(plan.args@[k], *b, keep, vs@[k]));
    }
    if plan.nkeys == 0 {
        if nsets == 0 {
            Some(tbl_lanes_one::<false>(plan, t, b, &keep, vs, Ghost(a0), Ghost(nsets)))
        } else {
            Some(tbl_lanes_one::<true>(plan, t, b, &keep, vs, Ghost(a0), Ghost(nsets)))
        }
    } else if plan.nkeys == 1 {
        Some(tbl_lanes_small(plan, t, b, &keep, vs, dmap, Ghost(a0)))
    } else {
        Some(tbl_lanes_keyed(plan, t, b, &keep, vs, dmap, Ghost(a0)))
    }
}

/// Fold the rows of a scan into a new table. Except for grouped DISTINCT, a scan of
/// at least `VEC_MIN` rows runs a batch at a time (`tbl_batch_vec`); the
/// first batch the vector path declines turns it off for the rest of the
/// scan, and that batch runs per row.
fn tbl_scan_leaves(slices: &[LeafSlice], plan: &GroupAgg, nsets: usize) -> (r: Result<GroupTable, EvalError>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
        plan.wf(),
        nsets_ok(plan.calls@, nsets),
    ensures
        match tbl_rows_from(plan.q(), tbl_init(plan.q()), leaf_rows(slices@)) {
            Ok(a) => r is Ok && tbl_rep(plan.q(), r->Ok_0, a, nsets),
            Err(e) => r == Err::<GroupTable, EvalError>(e),
        },
{
    tbl_continue(slices, plan, nsets, tbl_new(plan, nsets), Ghost(tbl_init(plan.q())))
}

fn tbl_continue(slices: &[LeafSlice], plan: &GroupAgg, nsets: usize, mut t: GroupTable, Ghost(init): Ghost<TblAbs>) -> (r: Result<GroupTable, EvalError>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
        plan.wf(),
        tbl_rep(plan.q(), t, init, nsets),
        nsets_ok(plan.calls@, nsets),
    ensures
        match tbl_rows_from(plan.q(), init, leaf_rows(slices@)) {
            Ok(a) => r is Ok && tbl_rep(plan.q(), r->Ok_0, a, nsets),
            Err(e) => r == Err::<GroupTable, EvalError>(e),
        },
{
    // Nothing here looks inside a predicate; unfolding them tripled the
    // cost of this proof.
    hide(pred_holds);
    let ghost q = plan.q();
    let mut buf: Vec<Value> = Vec::new();
    // The vector path: whether it is on, the argument lanes (allocated at
    // the first batch), and the small-key map.
    let mut vec_on = (nsets == 0 || plan.nkeys == 0) && rows_at_least(slices, VEC_MIN);
    let mut vs: Vec<Vect<'_>> = Vec::new();
    let mut vs_ready = false;
    let mut dmap: Vec<usize> = Vec::new();
    let ghost mut cur = init;
    let mut si: usize = 0;
    assert(slices@.take(0) =~= Seq::<LeafSlice>::empty());
    assert(leaf_rows(slices@.take(0)) =~= Seq::<Seq<Val>>::empty());
    assert(dmap_ok(dmap@, cur.keys));
    while si < slices.len()
        invariant
            si <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            plan.wf(),
            q == plan.q(),
            tbl_rep(plan.q(), t, cur, nsets),
            tbl_rows_from(q, init, leaf_rows(slices@.take(si as int))) == Ok::<TblAbs, EvalError>(cur),
            vec_on ==> nsets == 0 || plan.nkeys == 0,
            vec_on ==> dmap_ok(dmap@, cur.keys),
        decreases slices.len() - si,
    {
        let s = &slices[si];
        let leaf: &Leaf = &s.leaf;
        let end = s.end;
        let mut j = s.start;
        let ghost pre = leaf_rows(slices@.take(si as int));
        let ghost es = leaf.entries();
        assert(es.subrange(s.start as int, s.start as int) =~= Seq::<Entry>::empty());
        assert(pre + ents_rows(es.subrange(s.start as int, s.start as int)) =~= pre);
        while j < end
            invariant
                si < slices@.len(),
                forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
                plan.wf(),
                q == plan.q(),
                    s == slices@[si as int],
                leaf == &*s.leaf,
                es == leaf.entries(),
                end == s.end,
                s.start <= j <= end <= es.len(),
                pre == leaf_rows(slices@.take(si as int)),
                tbl_rep(plan.q(), t, cur, nsets),
                tbl_rows_from(q, init, pre + ents_rows(es.subrange(s.start as int, j as int))) == Ok::<
                    TblAbs,
                    EvalError,
                >(cur),
                vec_on ==> nsets == 0 || plan.nkeys == 0,
                vec_on ==> dmap_ok(dmap@, cur.keys),
            decreases end - j,
        {
            let ghost done = pre + ents_rows(es.subrange(s.start as int, j as int));
            let mut stepped = false;
            if vec_on {
                let m = if end - j < BATCH {
                    end - j
                } else {
                    BATCH
                };
                let b = Batch { leaf, lo: j, n: m };
                if !vs_ready {
                    vs = Vec::with_capacity(plan.args.len());
                    vs_ready = true;
                }
                let ghost next = pre + ents_rows(es.subrange(s.start as int, j + m));
                proof {
                    assert(es.subrange(s.start as int, j + m) =~= es.subrange(s.start as int, j as int)
                        + es.subrange(j as int, j + m));
                    lemma_ents_rows_concat(es.subrange(s.start as int, j as int), es.subrange(j as int, j + m));
                    assert(batch_rows(b) == ents_rows(es.subrange(j as int, j + m)));
                    assert(next =~= done + batch_rows(b));
                    lemma_tbl_rows_concat(q, init, done, batch_rows(b));
                }
                match tbl_batch_vec(plan, &mut t, &b, &mut vs, &mut dmap, Ghost(cur), nsets) {
                    Some(Ok(())) => {
                        proof {
                            cur = tbl_rows_from(q, cur, batch_rows(b))->Ok_0;
                        }
                        j += m;
                        stepped = true;
                    },
                    Some(Err(e)) => {
                        proof {
                            assert(tbl_rows_from(q, init, next) == Err::<TblAbs, EvalError>(e));
                            lemma_leaf_rows_at(slices@, si as int, j + m);
                            lemma_tbl_rows_concat(
                                q,
                                init,
                                next,
                                ents_rows(es.subrange(j + m, end as int)) + leaf_rows(slices@.skip(si + 1)),
                            );
                        }
                        return Err(e);
                    },
                    None => {
                        vec_on = false;
                    },
                }
            }
            if !stepped {
                let ghost next = pre + ents_rows(es.subrange(s.start as int, j + 1));
                assert(next =~= done.push(es[j as int].1));
                assert(next.drop_last() =~= done);
                let lr = LeafRow { leaf, i: j };
                assert(lr.row() == es[j as int].1);
                let ghost c0 = cur;
                match tbl_row_exec(plan, nsets, &mut t, &lr, &mut buf, Ghost(cur)) {
                    Ok(()) => {
                        proof {
                            cur = tbl_row(q, cur, next.last())->Ok_0;
                            if vec_on {
                                lemma_tbl_row_keys(q, c0, next.last());
                                lemma_dmap_keys(dmap@, c0.keys, cur.keys);
                            }
                        }
                    },
                    Err(e) => {
                        proof {
                            assert(tbl_rows_from(q, init, next) == Err::<TblAbs, EvalError>(e));
                            lemma_leaf_rows_at(slices@, si as int, j + 1);
                            lemma_tbl_rows_concat(
                                q,
                                init,
                                next,
                                ents_rows(es.subrange(j + 1, end as int)) + leaf_rows(slices@.skip(si + 1)),
                            );
                        }
                        return Err(e);
                    },
                }
                j += 1;
            }
        }
        proof {
            lemma_leaf_rows_at(slices@, si as int, end as int);
        }
        si += 1;
    }
    assert(slices@.take(si as int) =~= slices@);
    Ok(t)
}

/// A single aggregation across successive scan windows. Only the proof
/// remembers the input. The live state owns groups and DISTINCT sets.
pub struct GroupFold {
    plan: GroupAgg,
    table: GroupTable,
    nsets: usize,
    // None permanently disables parallel merging beyond the theorem's bound.
    count: Option<u64>,
    _input: Ghost<Seq<Seq<Val>>>,
}

impl GroupFold {
    pub closed spec fn rows(&self) -> Seq<Seq<Val>> {
        self._input@
    }

    pub closed spec fn query(&self) -> GroupQ {
        self.plan.q()
    }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        let q = self.query();
        let a = tbl_rows_from(q, tbl_init(q), self.rows());
        &&& self.plan.wf()
        &&& (self.count is Some ==> self.count->0 == self.rows().len() && self.count->0 <= i64::MAX)
        &&& a is Ok
        &&& tbl_rep(q, self.table, a->Ok_0, self.nsets)
    }

    pub fn start(plan: GroupAgg) -> (r: Result<Self, EvalError>)
        ensures
            match r {
                Ok(f) => plan.wf() && f.query() == plan.q() && f.rows().len() == 0,
                Err(e) => !plan.wf() && e == EvalError::BadColumn,
            },
    {
        if !plan.check_wf() {
            return Err(EvalError::BadColumn);
        }
        let nsets = nsets_for(&plan.calls);
        let table = tbl_new(&plan, nsets);
        Ok(GroupFold { plan, table, nsets, count: Some(0), _input: Ghost(Seq::empty()) })
    }

    pub fn feed(self, slices: &[LeafSlice], morsel: usize) -> (r: Result<Self, EvalError>)
        requires
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
        ensures
            match r {
                Ok(f) => f.query() == self.query() && f.rows() == self.rows() + leaf_rows(slices@),
                Err(e) => group_agg_spec(self.query(), self.rows() + leaf_rows(slices@)) == Err::<Seq<Seq<Val>>, EvalError>(e),
            },
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost q = self.query();
        let ghost before = tbl_rows_from(q, tbl_init(q), self.rows())->Ok_0;
        let ghost input = self.rows() + leaf_rows(slices@);
        proof {
            lemma_tbl_rows_concat(q, tbl_init(q), self.rows(), leaf_rows(slices@));
        }
        let plan = self.plan;
        let table = self.table;
        let nsets = self.nsets;
        let count = match (self.count, count_rows(slices)) {
            (Some(n), Some(m)) if n <= i64::MAX as u64 - m => Some(n + m),
            _ => None,
        };
        // Finish only after the last window. A partial SUM can be wider
        // than i64, and DISTINCT values can recur in later windows.
        let table = if count.is_some() && morsel > 0 && morsel < slices.len() {
            // Combine each morsel straight into the preceding fold. For a
            // fresh fold adopt the first worker's table without probing it.
            let seed = if self.count == Some(0) { None } else { Some(table) };
            parallel_leaves(slices, &plan, nsets, morsel, seed, Ghost(self.rows()))?
        } else {
            tbl_continue(slices, &plan, nsets, table, Ghost(before))?
        };
        Ok(GroupFold { plan, table, nsets, count, _input: Ghost(input) })
    }

    /// Consume a batch in input order without building a partial table.
    /// The caller can release the rows after this call. As for leaf
    /// windows, only finish checks final SUM narrowing.
    pub fn feed_rows(self, rows: &[Vec<Value>]) -> (r: Result<Self, EvalError>)
        ensures
            match r {
                Ok(f) => f.query() == self.query() && f.rows() == self.rows() + vals_rows(rows@),
                Err(e) => tbl_rows_from(self.query(), tbl_init(self.query()), self.rows() + vals_rows(rows@))
                    == Err::<TblAbs, EvalError>(e)
                    && group_agg_spec(self.query(), self.rows() + vals_rows(rows@)) == Err::<Seq<Seq<Val>>, EvalError>(e)
                    && forall|suffix: Seq<Seq<Val>>| #[trigger] group_agg_spec(
                        self.query(), self.rows() + vals_rows(rows@) + suffix,
                    ) == Err::<Seq<Seq<Val>>, EvalError>(e),
            },
    {
        proof { use_type_invariant(&self); }
        let ghost q = self.query();
        let ghost before = tbl_rows_from(q, tbl_init(q), self.rows())->Ok_0;
        let ghost input = self.rows() + vals_rows(rows@);
        proof {
            lemma_tbl_rows_concat(q, tbl_init(q), self.rows(), vals_rows(rows@));
        }
        let plan = self.plan;
        let nsets = self.nsets;
        let count = match self.count {
            Some(n) if rows.len() as u64 <= i64::MAX as u64 - n => Some(n + rows.len() as u64),
            _ => None,
        };
        let table = match tbl_continue_rows(rows, &plan, nsets, self.table, Ghost(before)) {
            Ok(t) => t,
            Err(e) => {
                assert forall|suffix: Seq<Seq<Val>>| #[trigger] group_agg_spec(q, input + suffix)
                    == Err::<Seq<Seq<Val>>, EvalError>(e) by {
                    lemma_group_error_suffix(q, input, suffix);
                }
                return Err(e);
            },
        };
        Ok(GroupFold { plan, table, nsets, count, _input: Ghost(input) })
    }

    pub fn finish(self) -> (r: Result<Vec<Vec<Value>>, EvalError>)
        ensures
            rows_view(r) == group_agg_spec(self.query(), self.rows()),
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost q = self.query();
        let ghost a = tbl_rows_from(q, tbl_init(q), self.rows())->Ok_0;
        tbl_finish_exec(&self.plan, Ghost(self.nsets), self.table, Ghost(a))
    }
}

/// Fold materialized rows into a new table.
fn tbl_scan_rows(rows: &[Vec<Value>], plan: &GroupAgg, nsets: usize) -> (r: Result<GroupTable, EvalError>)
    requires
        plan.wf(),
        nsets_ok(plan.calls@, nsets),
    ensures
        match tbl_rows_from(plan.q(), tbl_init(plan.q()), vals_rows(rows@)) {
            Ok(a) => r is Ok && tbl_rep(plan.q(), r->Ok_0, a, nsets),
            Err(e) => r == Err::<GroupTable, EvalError>(e),
        },
{
    tbl_continue_rows(rows, plan, nsets, tbl_new(plan, nsets), Ghost(tbl_init(plan.q())))
}

fn tbl_continue_rows(
    rows: &[Vec<Value>],
    plan: &GroupAgg,
    nsets: usize,
    mut t: GroupTable,
    Ghost(init): Ghost<TblAbs>,
) -> (r: Result<GroupTable, EvalError>)
    requires
        plan.wf(),
        nsets_ok(plan.calls@, nsets),
        tbl_rep(plan.q(), t, init, nsets),
    ensures
        match tbl_rows_from(plan.q(), init, vals_rows(rows@)) {
            Ok(a) => r is Ok && tbl_rep(plan.q(), r->Ok_0, a, nsets),
            Err(e) => r == Err::<GroupTable, EvalError>(e),
        },
{
    let ghost q = plan.q();
    let mut buf: Vec<Value> = Vec::new();
    let ghost mut cur = init;
    let mut i: usize = 0;
    assert(vals_rows(rows@.take(0)) =~= Seq::<Seq<Val>>::empty());
    while i < rows.len()
        invariant
            i <= rows@.len(),
            plan.wf(),
            q == plan.q(),
            tbl_rep(plan.q(), t, cur, nsets),
            tbl_rows_from(q, init, vals_rows(rows@.take(i as int))) == Ok::<TblAbs, EvalError>(cur),
        decreases rows.len() - i,
    {
        let vr = ValuesRow { vals: rows[i].as_slice() };
        let ghost next = vals_rows(rows@.take(i + 1));
        assert(next.drop_last() =~= vals_rows(rows@.take(i as int)));
        assert(next.last() == vr.row());
        match tbl_row_exec(plan, nsets, &mut t, &vr, &mut buf, Ghost(cur)) {
            Ok(()) => {
                proof {
                    cur = tbl_row(q, cur, next.last())->Ok_0;
                }
            },
            Err(e) => {
                proof {
                    assert(tbl_rows_from(q, init, next) == Err::<TblAbs, EvalError>(e));
                    assert(next + vals_rows(rows@.skip(i + 1)) =~= vals_rows(rows@));
                    lemma_tbl_rows_concat(q, init, next, vals_rows(rows@.skip(i + 1)));
                }
                return Err(e);
            },
        }
        i += 1;
    }
    assert(rows@.take(i as int) =~= rows@);
    Ok(t)
}

// ===================================================================
// Executable: merging tables, finishing
// ===================================================================

/// Merge the groups of a later table `b` into `a`, in `b`'s key order: one
/// lookup per group of `b`; a new group moves over with its key.
fn tbl_merge_exec(
    plan: &GroupAgg,
    Ghost(nsets): Ghost<usize>,
    a: &mut GroupTable,
    b: GroupTable,
    Ghost(ta): Ghost<TblAbs>,
    Ghost(tb): Ghost<TblAbs>,
    Ghost(m): Ghost<(int, int)>,
)
    requires
        tbl_rep(plan.q(), *old(a), ta, nsets),
        tbl_rep(plan.q(), b, tb, nsets),
        tbl_wf(plan.q(), ta, m.0),
        tbl_wf(plan.q(), tb, m.1),
        0 <= m.0,
        0 <= m.1,
        m.0 + m.1 <= i64::MAX,
    ensures
        tbl_rep(plan.q(), *final(a), tbl_merge(plan.calls@, ta, tb), nsets),
{
    let ghost m1 = m.0;
    let ghost m2 = m.1;
    let ghost cs = plan.calls@;
    let ghost q = plan.q();
    if plan.nkeys == 0 {
        let ghost e = Seq::<Val>::empty();
        proof {
            assert(ta.keys[0] == e && tb.keys[0] == e);
            assert(ta.keys.contains(e) && tb.keys.contains(e));
            assert(ta.grp.dom().contains(e) && tb.grp.dom().contains(e));
        }
        grp_merge_exec(&plan.calls, &mut a.one, &b.one, Ghost(ta.grp[e]), Ghost(tb.grp[e]), Ghost(m), Ghost(nsets));
        proof {
            let mt = tbl_merge(cs, ta, tb);
            assert(tb.keys.drop_last() =~= Seq::<Seq<Val>>::empty());
            assert(tb.keys.last() == e);
            assert(add_keys(ta.keys, tb.keys.drop_last()) == ta.keys);
            assert(add_keys(ta.keys, tb.keys) == push_key(ta.keys, e));
            assert(mt.keys == ta.keys);
            assert forall|k: Seq<Val>| #[trigger] mt.grp.dom().contains(k) <==> mt.keys.contains(k) by {
                assert(ta.grp.dom().contains(k) <==> ta.keys.contains(k));
                assert(tb.grp.dom().contains(k) <==> tb.keys.contains(k));
            }
        }
        return;
    }
    let GroupTable { idx: bidx, groups: mut bgroups, one: _ } = b;
    let KeyIndex { keys: mut bkeys, hashes: bhashes, heads: _, next: _ } = bidx;
    let n = bkeys.len();
    let ghost mut cur = ta;
    proof {
        lemma_merge_prefix_zero(cs, ta, tb);
        assert forall|i: int| 0 <= i < n implies (#[trigger] bkeys@[i]).deep_view() == tb.keys[i] by {
            assert(bkeys.deep_view()[i] == bkeys@[i].deep_view());
        }
    }
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            n == tb.keys.len(),
            cs == plan.calls@,
            q == plan.q(),
            q.nkeys != 0,
            bkeys@.len() == n,
            bhashes@.len() == n,
            bgroups@.len() == n,
            forall|i: int| j <= i < n ==> (#[trigger] bkeys@[i]).deep_view() == tb.keys[i],
            forall|i: int| 0 <= i < n ==> #[trigger] bhashes@[i] == key_hash(tb.keys[i]),
            forall|i: int| j <= i < n ==> grp_rep(cs, #[trigger] bgroups@[i], tb.grp[tb.keys[i]], nsets),
            tbl_wf(q, ta, m1),
            tbl_wf(q, tb, m2),
            0 <= m1,
            0 <= m2,
            m1 + m2 <= i64::MAX,
            nsets_ok(cs, nsets),
            tbl_rep(q, *a, cur, nsets),
            cur == tbl_merge(cs, ta, tbl_prefix(tb, j as int)),
        decreases n - j,
    {
        let ghost kj = tb.keys[j as int];
        proof {
            lemma_merge_prefix_step(cs, ta, tb, j as int);
            lemma_vv_deep(bkeys@[j as int]);
        }
        let h = bhashes[j];
        let found = a.idx.find(&ValuesRow { vals: bkeys[j].as_slice() }, h);
        let ghost a0 = *a;
        let ghost ng = if cur.grp.dom().contains(kj) {
            grp_merge(cs, cur.grp[kj], tb.grp[kj])
        } else {
            tb.grp[kj]
        };
        let ghost nxt = TblAbs { keys: push_key(cur.keys, kj), grp: cur.grp.insert(kj, ng) };
        proof {
            assert(tb.keys.contains(kj));
            assert(tb.grp.dom().contains(kj));
            assert(grp_rep(cs, bgroups@[j as int], tb.grp[tb.keys[j as int]], nsets));
        }
        match found {
            Some(i) => {
                proof {
                    assert(cur.keys[i as int] == kj);
                    assert(cur.keys.contains(kj));
                    assert(cur.grp.dom().contains(kj));
                    assert(ta.grp.dom().contains(kj));
                    assert(grp_inv(cs, ta.grp[kj], m1));
                    assert(grp_inv(cs, tb.grp[kj], m2));
                    assert(grp_rep(cs, a0.groups@[i as int], cur.grp[cur.keys[i as int]], nsets));
                }
                grp_merge_exec(
                    &plan.calls,
                    &mut a.groups[i],
                    &bgroups[j],
                    Ghost(cur.grp[kj]),
                    Ghost(tb.grp[kj]),
                    Ghost((m1, m2)),
                    Ghost(nsets),
                );
                proof {
                    assert(nxt.keys == cur.keys);
                    assert forall|k: Seq<Val>| #[trigger] nxt.grp.dom().contains(k) <==> nxt.keys.contains(k) by {
                        assert(cur.grp.dom().contains(k) <==> cur.keys.contains(k));
                    }
                    assert forall|x: int| 0 <= x < nxt.keys.len() implies grp_rep(
                        cs,
                        #[trigger] a.groups@[x],
                        nxt.grp[nxt.keys[x]],
                        nsets,
                    ) by {
                        if x != i {
                            assert(a.groups@[x] == a0.groups@[x]);
                            assert(cur.keys[x] != kj);
                            assert(grp_rep(cs, a0.groups@[x], cur.grp[cur.keys[x]], nsets));
                        }
                    }
                }
            },
            None => {
                proof {
                    assert(!cur.keys.contains(kj));
                    assert(!cur.grp.dom().contains(kj));
                }
                let mut key: Vec<Value> = Vec::new();
                std::mem::swap(&mut bkeys[j], &mut key);
                let mut g = Grp::Count(0);
                std::mem::swap(&mut bgroups[j], &mut g);
                a.idx.push(key, h);
                a.groups.push(g);
                proof {
                    let n0 = cur.keys.len();
                    assert(nxt.keys == cur.keys.push(kj));
                    lemma_push_key(cur.keys, kj);
                    assert forall|k: Seq<Val>| #[trigger] nxt.grp.dom().contains(k) <==> nxt.keys.contains(k) by {
                        assert(cur.grp.dom().contains(k) <==> cur.keys.contains(k));
                        assert(nxt.keys.contains(k) <==> (cur.keys.contains(k) || k == kj));
                    }
                    assert forall|x: int| 0 <= x < nxt.keys.len() implies grp_rep(
                        cs,
                        #[trigger] a.groups@[x],
                        nxt.grp[nxt.keys[x]],
                        nsets,
                    ) by {
                        if x < n0 {
                            assert(a.groups@[x] == a0.groups@[x]);
                            assert(nxt.keys[x] == cur.keys[x]);
                            assert(cur.keys[x] != kj);
                            assert(grp_rep(cs, a0.groups@[x], cur.grp[cur.keys[x]], nsets));
                        } else {
                            assert(x == n0);
                            assert(nxt.keys[x] == kj);
                        }
                    }
                }
            },
        }
        proof {
            cur = nxt;
        }
        j += 1;
    }
    proof {
        lemma_prefix_full(tb);
    }
}

/// Append the finished aggregates of one group to `row` (its key).
#[inline(always)]
fn general_finish_exec(
    calls: &Vec<AggCall>,
    g: &GeneralGrp,
    row: Vec<Value>,
    Ghost(s): Ghost<Seq<CallAbs>>,
    Ghost(nsets): Ghost<usize>,
) -> (r: Result<Vec<Value>, EvalError>)
    requires
        general_rep(calls@, *g, s, nsets),
    ensures
        match grp_finish(calls@, s) {
            Ok(o) => r is Ok && r->Ok_0.deep_view() == row.deep_view() + o,
            Err(e) => r == Err::<Vec<Value>, EvalError>(e),
        },
{
    let ghost cs = calls@;
    let ghost st = s.map_values(|c: CallAbs| c.st);
    let ghost key = row.deep_view();
    let mut row = row;
    proof {
        assert(calls_finish(cs, st, 0) == Ok::<Seq<Val>, EvalError>(Seq::<Val>::empty()));
        assert(key + Seq::<Val>::empty() =~= key);
    }
    let mut c: usize = 0;
    while c < calls.len()
        invariant
            c <= cs.len(),
            cs == calls@,
            general_rep(cs, *g, s, nsets),
            st == s.map_values(|c: CallAbs| c.st),
            calls_finish(cs, st, c as int) is Ok,
            row.deep_view() == key + calls_finish(cs, st, c as int)->Ok_0,
        decreases cs.len() - c,
    {
        proof {
            assert(call_rep(cs[c as int], g.accs@[c as int], g.sets@, c as int, s[c as int]));
            assert(st[c as int] == g.accs@[c as int].abs());
        }
        match g.accs[c].finish() {
            Ok(v) => {
                let ghost old_row = row.deep_view();
                row.push(v);
                proof {
                    let p = calls_finish(cs, st, c as int)->Ok_0;
                    assert(calls_finish(cs, st, c + 1) == Ok::<Seq<Val>, EvalError>(p.push(v@)));
                    assert(row.deep_view() =~= old_row.push(v@));
                    assert(key + p.push(v@) =~= (key + p).push(v@));
                }
            },
            Err(e) => {
                proof {
                    assert(agg_finish(cs[c as int].f, st[c as int]) == Err::<Val, EvalError>(e));
                    assert(calls_finish(cs, st, c + 1) == Err::<Seq<Val>, EvalError>(e));
                    lemma_calls_finish_err(cs, st, c + 1, cs.len() as int);
                }
                return Err(e);
            },
        }
        c += 1;
    }
    Ok(row)
}

/// Finish every group, in first-occurrence order: its key, then its
/// aggregates.
fn tbl_finish_exec(plan: &GroupAgg, Ghost(nsets): Ghost<usize>, t: GroupTable, Ghost(a): Ghost<TblAbs>) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    requires
        tbl_rep(plan.q(), t, a, nsets),
    ensures
        rows_view(r) == tbl_finish(plan.calls@, a, a.keys.len() as int),
{
    let ghost cs = plan.calls@;
    if plan.nkeys == 0 {
        let ghost e = Seq::<Val>::empty();
        let row = grp_finish_exec(&plan.calls, &t.one, Vec::new(), Ghost(a.grp[e]), Ghost(nsets));
        proof {
            assert(a.keys[0] == e);
            assert(tbl_finish(cs, a, 0) == Ok::<Seq<Seq<Val>>, EvalError>(Seq::<Seq<Val>>::empty()));
        }
        let out: Vec<Vec<Value>> = vec![row?];
        proof {
            let o = grp_finish(cs, a.grp[e])->Ok_0;
            assert(e + o =~= o);
            assert(out.deep_view() =~= Seq::<Seq<Val>>::empty().push(e + o));
        }
        return Ok(out);
    }
    let GroupTable { idx: tidx, groups: tgroups, one: _ } = t;
    let KeyIndex { keys: tkeys, hashes: _, heads: _, next: _ } = tidx;
    let mut keys = tkeys;
    let groups = tgroups;
    let n = keys.len();
    proof {
        assert forall|i: int| 0 <= i < n implies (#[trigger] keys@[i]).deep_view() == a.keys[i] by {
            assert(keys.deep_view()[i] == keys@[i].deep_view());
        }
    }
    // The index owns these rows in first-occurrence order. Finish the
    // prefix in place instead of allocating a second array of handles.
    assert(keys.deep_view().take(0) =~= Seq::<Seq<Val>>::empty());
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == a.keys.len(),
            cs == plan.calls@,
            keys@.len() == n,
            groups@.len() == n,
            forall|j: int| i <= j < n ==> (#[trigger] keys@[j]).deep_view() == a.keys[j],
            forall|j: int| 0 <= j < n ==> grp_rep(cs, #[trigger] groups@[j], a.grp[a.keys[j]], nsets),
            tbl_finish(cs, a, i as int) == Ok::<Seq<Seq<Val>>, EvalError>(keys.deep_view().take(i as int)),
        decreases n - i,
    {
        let ghost prefix = keys.deep_view().take(i as int);
        let mut key: Vec<Value> = Vec::new();
        std::mem::swap(&mut keys[i], &mut key);
        let ghost s = a.grp[a.keys[i as int]];
        let ghost k = a.keys[i as int];
        let row = grp_finish_exec(&plan.calls, &groups[i], key, Ghost(s), Ghost(nsets));
        proof {
            if let Err(e) = grp_finish(cs, s) {
                assert(tbl_finish(cs, a, i + 1) == Err::<Seq<Seq<Val>>, EvalError>(e));
                lemma_tbl_finish_err(cs, a, i + 1, n as int);
            }
        }
        let row = row?;
        keys.set(i, row);
        proof {
            assert(keys.deep_view().take(i + 1) =~= prefix.push(k + grp_finish(cs, s)->Ok_0));
        }
        i += 1;
    }
    assert(keys.deep_view().take(i as int) =~= keys.deep_view());
    Ok(keys)
}

/// One DISTINCT value set per aggregate if any aggregate is DISTINCT, else
/// none.
fn nsets_for(calls: &Vec<AggCall>) -> (r: usize)
    ensures
        nsets_ok(calls@, r),
{
    let mut i: usize = 0;
    while i < calls.len()
        invariant
            i <= calls@.len(),
            forall|j: int| 0 <= j < i ==> !(#[trigger] calls@[j]).distinct,
        decreases calls@.len() - i,
    {
        if calls[i].distinct {
            return calls.len();
        }
        i += 1;
    }
    0
}

// ===================================================================
// Drivers
// ===================================================================

/// What a morsel produced: its table, or its first error.
spec fn gpart_ok(q: GroupQ, nsets: usize, p: Result<GroupTable, EvalError>, s: Result<TblAbs, EvalError>) -> bool {
    match s {
        Ok(t) => p is Ok && tbl_rep(q, p->Ok_0, t, nsets),
        Err(e) => p is Err && p->Err_0 == e,
    }
}

/// Merge the morsel tables in scan order without finalizing. The first table is
/// the accumulator, so its groups are not looked up again.
fn combine(
    plan: &GroupAgg,
    nsets: usize,
    parts: Vec<Result<GroupTable, EvalError>>,
    Ghost(chunks): Ghost<Seq<Seq<Seq<Val>>>>,
) -> (r: Result<GroupTable, EvalError>)
    requires
        plan.wf(),
        nsets_ok(plan.calls@, nsets),
        parts@.len() == chunks.len(),
        concat_all(chunks).len() <= i64::MAX,
        forall|i: int|
            0 <= i < chunks.len() ==> gpart_ok(
                plan.q(),
                nsets,
                #[trigger] parts@[i],
                tbl_rows_from(plan.q(), tbl_init(plan.q()), chunks[i]),
            ),
    ensures
        gpart_ok(plan.q(), nsets, r, tbl_rows_from(plan.q(), tbl_init(plan.q()), concat_all(chunks))),
{
    let ghost q = plan.q();
    let ghost cs = plan.calls@;
    let ghost init = tbl_init(q);
    let mut parts = parts;
    let n = parts.len();
    if n == 0 {
        let t = tbl_new(plan, nsets);
        proof {
            assert(concat_all(chunks) == Seq::<Seq<Val>>::empty());
        }
        return Ok(t);
    }
    let mut first: Result<GroupTable, EvalError> = Err(EvalError::Overflow);
    std::mem::swap(&mut parts[0], &mut first);
    proof {
        let t1 = chunks.take(1);
        assert(t1.drop_last() =~= Seq::<Seq<Seq<Val>>>::empty());
        assert(concat_all(t1.drop_last()) == Seq::<Seq<Val>>::empty());
        assert(t1.last() == chunks[0]);
        assert(concat_all(t1) == concat_all(t1.drop_last()) + t1.last());
        assert(concat_all(t1) =~= chunks[0]);
        lemma_concat_all_split(chunks, 1);
        lemma_tbl_rows_concat(q, init, chunks[0], concat_all(chunks.skip(1)));
    }
    let mut t = match first {
        Err(e) => {
            return Err(e);
        },
        Ok(t) => t,
    };
    let ghost mut cur = tbl_rows_from(q, init, chunks[0])->Ok_0;
    let mut k: usize = 1;
    while k < n
        invariant
            1 <= k <= n,
            n == parts@.len(),
            parts@.len() == chunks.len(),
            concat_all(chunks).len() <= i64::MAX,
            q == plan.q(),
            cs == plan.calls@,
            init == tbl_init(q),
            plan.wf(),
            nsets_ok(cs, nsets),
            forall|i: int|
                k <= i < chunks.len() ==> gpart_ok(q, nsets, #[trigger] parts@[i], tbl_rows_from(q, init, chunks[i])),
            tbl_rep(q, t, cur, nsets),
            tbl_rows_from(q, init, concat_all(chunks.take(k as int))) == Ok::<TblAbs, EvalError>(cur),
        decreases n - k,
    {
        let ghost r1 = concat_all(chunks.take(k as int));
        let ghost r2 = chunks[k as int];
        let ghost r12 = concat_all(chunks.take(k + 1));
        proof {
            let tk = chunks.take(k + 1);
            assert(tk.drop_last() =~= chunks.take(k as int));
            assert(tk.last() == r2);
            assert(r12 == r1 + r2);
            lemma_concat_all_split(chunks, k + 1);
            lemma_group_merge(q, r1, r2);
            lemma_tbl_rows_concat(q, init, r12, concat_all(chunks.skip(k + 1)));
            assert(gpart_ok(q, nsets, parts@[k as int], tbl_rows_from(q, init, r2)));
        }
        let mut p: Result<GroupTable, EvalError> = Err(EvalError::Overflow);
        std::mem::swap(&mut parts[k], &mut p);
        match p {
            Err(e) => {
                return Err(e);
            },
            Ok(b) => {
                let ghost tb = tbl_rows_from(q, init, r2)->Ok_0;
                tbl_merge_exec(
                    plan,
                    Ghost(nsets),
                    &mut t,
                    b,
                    Ghost(cur),
                    Ghost(tb),
                    Ghost((r1.len() as int, r2.len() as int)),
                );
                proof {
                    cur = tbl_merge(cs, cur, tb);
                }
            },
        }
        k += 1;
    }
    proof {
        assert(chunks.take(k as int) =~= chunks);
    }
    Ok(t)
}

/// Aggregate a scan, with or without GROUP BY: morsels of `morsel` slices
/// run in parallel and merge in scan order. Proven equal to the spec. The
/// rows come in first-occurrence order of their groups. A plan that is not
/// `wf` (an argument index out of range) is refused with `BadColumn`.
pub fn group_agg_leaves(slices: &[LeafSlice], plan: &GroupAgg, morsel: usize) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
    ensures
        plan.wf() ==> rows_view(r) == group_agg_spec(plan.q(), leaf_rows(slices@)),
        !plan.wf() ==> r matches Err(EvalError::BadColumn),
{
    if !plan.check_wf() {
        return Err(EvalError::BadColumn);
    }
    let nsets = nsets_for(&plan.calls);
    let t = if count_rows(slices).is_some() {
        assert(Seq::<Seq<Val>>::empty() + leaf_rows(slices@) =~= leaf_rows(slices@));
        parallel_leaves(slices, plan, nsets, morsel, None, Ghost(Seq::empty()))?
    } else {
        tbl_scan_leaves(slices, plan, nsets)?
    };
    let ghost a = tbl_rows_from(plan.q(), tbl_init(plan.q()), leaf_rows(slices@))->Ok_0;
    tbl_finish_exec(plan, Ghost(nsets), t, Ghost(a))
}

fn parallel_leaves(
    slices: &[LeafSlice],
    plan: &GroupAgg,
    nsets: usize,
    morsel: usize,
    seed: Option<GroupTable>,
    Ghost(prefix): Ghost<Seq<Seq<Val>>>,
)
    -> (r: Result<GroupTable, EvalError>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
        plan.wf(),
        nsets_ok(plan.calls@, nsets),
        prefix.len() + leaf_rows(slices@).len() <= i64::MAX,
        match seed {
            None => prefix.len() == 0,
            Some(t) => gpart_ok(plan.q(), nsets, Ok(t), tbl_rows_from(plan.q(), tbl_init(plan.q()), prefix)),
        },
    ensures
        gpart_ok(plan.q(), nsets, r, tbl_rows_from(plan.q(), tbl_init(plan.q()), prefix + leaf_rows(slices@))),
{
    let bounds = morsel_bounds(slices.len(), morsel);
    let run = |b: (usize, usize)| -> (p: Result<GroupTable, EvalError>)
        requires
            b.0 <= b.1 <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            plan.wf(),
            nsets_ok(plan.calls@, nsets),
        ensures
            gpart_ok(
                plan.q(),
                nsets,
                p,
                tbl_rows_from(plan.q(), tbl_init(plan.q()), leaf_rows(slices@.subrange(b.0 as int, b.1 as int))),
            ),
        {
            let sub = vstd::slice::slice_subrange(slices, b.0, b.1);
            tbl_scan_leaves(sub, plan, nsets)
        };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= slices@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| leaf_rows(slices@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    proof {
        lemma_leaf_chunks(slices@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(slices@.subrange(0, slices@.len() as int) =~= slices@);
        assert forall|i: int| 0 <= i < chunks.len() implies gpart_ok(
            plan.q(),
            nsets,
            #[trigger] parts@[i],
            tbl_rows_from(plan.q(), tbl_init(plan.q()), chunks[i]),
        ) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
    }
    if let Some(t) = seed {
        // A later worker may already have failed. Inspect only the
        // result tags in scan order before growing the prefix table.
        let ghost q = plan.q();
        let ghost init = tbl_init(q);
        let mut i = 0usize;
        assert(prefix + concat_all(chunks.take(0)) =~= prefix);
        while i < parts.len()
            invariant
                i <= parts@.len() == chunks.len(),
                concat_all(chunks) == leaf_rows(slices@),
                prefix.len() + concat_all(chunks).len() <= i64::MAX,
                q == plan.q(), init == tbl_init(q),
                tbl_rows_from(q, init, prefix + concat_all(chunks.take(i as int))) is Ok,
                forall|j: int| i <= j < chunks.len() ==> gpart_ok(
                    q, nsets, #[trigger] parts@[j], tbl_rows_from(q, init, chunks[j])),
            decreases parts.len() - i,
        {
            proof {
                let left = prefix + concat_all(chunks.take(i as int));
                let next = chunks.take(i + 1);
                assert(next.drop_last() =~= chunks.take(i as int));
                assert(next.last() == chunks[i as int]);
                assert(prefix + concat_all(next) =~= left + chunks[i as int]);
                lemma_concat_all_split(chunks, i + 1);
                lemma_group_merge(q, left, chunks[i as int]);
                let rest = concat_all(chunks.skip(i + 1));
                assert(prefix + concat_all(chunks) =~= (left + chunks[i as int]) + rest);
                lemma_tbl_rows_concat(q, init, left + chunks[i as int], rest);
            }
            if let Err(e) = &parts[i] { return Err(*e); }
            i += 1;
        }
        // Treat all earlier windows as the first part. Only the small
        // array of table handles moves here, independent of group count.
        let ghost prior = parts@;
        let mut parts = parts;
        parts.insert(0, Ok(t));
        let ghost all = seq![prefix] + chunks;
        proof {
            lemma_concat_all_split(all, 1);
            assert(all.take(1) =~= seq![prefix]);
            assert(all.skip(1) =~= chunks);
            assert(all.take(1).drop_last() =~= Seq::<Seq<Seq<Val>>>::empty());
            assert(all.take(1).last() == prefix);
            assert(concat_all(all.take(1).drop_last()) == Seq::<Seq<Val>>::empty());
            assert(concat_all(all.take(1)) == concat_all(all.take(1).drop_last()) + prefix);
            assert(concat_all(all.take(1)) =~= prefix);
            assert forall|i: int| 0 <= i < all.len() implies gpart_ok(
                plan.q(), nsets, #[trigger] parts@[i],
                tbl_rows_from(plan.q(), tbl_init(plan.q()), all[i]),
            ) by {
                if i > 0 {
                    assert(parts@[i] == prior[i - 1]);
                    assert(all[i] == chunks[i - 1]);
                }
            }
        }
        combine(plan, nsets, parts, Ghost(all))
    } else {
        assert(prefix + leaf_rows(slices@) =~= leaf_rows(slices@));
        combine(plan, nsets, parts, Ghost(chunks))
    }
}

/// Aggregate materialized rows, with or without GROUP BY: morsels of
/// `morsel` rows run in parallel and merge in order. Proven equal to the
/// spec. A plan that is not `wf` is refused with `BadColumn`.
pub fn group_agg_rows(rows: &[Vec<Value>], plan: &GroupAgg, morsel: usize) -> (r: Result<
    Vec<Vec<Value>>,
    EvalError,
>)
    ensures
        plan.wf() ==> rows_view(r) == group_agg_spec(plan.q(), vals_rows(rows@)),
        !plan.wf() ==> r matches Err(EvalError::BadColumn),
{
    if !plan.check_wf() {
        return Err(EvalError::BadColumn);
    }
    let nsets = nsets_for(&plan.calls);
    if rows.len() as u64 > i64::MAX as u64 {
        let t = match tbl_scan_rows(rows, plan, nsets) {
            Ok(t) => t,
            Err(e) => {
                return Err(e);
            },
        };
        let ghost a = tbl_rows_from(plan.q(), tbl_init(plan.q()), vals_rows(rows@))->Ok_0;
        return tbl_finish_exec(plan, Ghost(nsets), t, Ghost(a));
    }
    let bounds = morsel_bounds(rows.len(), morsel);
    let run = |b: (usize, usize)| -> (p: Result<GroupTable, EvalError>)
        requires
            b.0 <= b.1 <= rows@.len(),
            plan.wf(),
            nsets_ok(plan.calls@, nsets),
        ensures
            gpart_ok(
                plan.q(),
                nsets,
                p,
                tbl_rows_from(plan.q(), tbl_init(plan.q()), vals_rows(rows@.subrange(b.0 as int, b.1 as int))),
            ),
        {
            let sub = vstd::slice::slice_subrange(rows, b.0, b.1);
            tbl_scan_rows(sub, plan, nsets)
        };
    assert forall|i: int| 0 <= i < bounds@.len() implies #[trigger] run.requires((bounds@[i],)) by {
        assert(bounds@[i].0 <= bounds@[i].1 <= rows@.len());
    }
    let parts = par_map(bounds.as_slice(), run);
    let ghost chunks = Seq::new(
        bounds@.len(),
        |i: int| vals_rows(rows@.subrange(bounds@[i].0 as int, bounds@[i].1 as int)),
    );
    proof {
        lemma_vals_chunks(rows@, bounds@, chunks, bounds@.len() as int);
        assert(chunks.take(chunks.len() as int) =~= chunks);
        assert(rows@.subrange(0, rows@.len() as int) =~= rows@);
        assert forall|i: int| 0 <= i < chunks.len() implies gpart_ok(
            plan.q(),
            nsets,
            #[trigger] parts@[i],
            tbl_rows_from(plan.q(), tbl_init(plan.q()), chunks[i]),
        ) by {
            assert(run.ensures((bounds@[i],), parts@[i]));
        }
    }
    let t = combine(plan, nsets, parts, Ghost(chunks))?;
    let ghost a = tbl_rows_from(plan.q(), tbl_init(plan.q()), vals_rows(rows@))->Ok_0;
    tbl_finish_exec(plan, Ghost(nsets), t, Ghost(a))
}

} // verus!
