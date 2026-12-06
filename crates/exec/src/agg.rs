//! Verified aggregate accumulators: COUNT(*), COUNT, SUM, MIN, MAX.
//!
//! The semantics of an aggregate is a left fold of `step` over its argument
//! values in scan order (`fold`), with the first error winning, followed by
//! `finish`:
//! * COUNT(*) counts every row; the other functions skip NULL.
//! * SUM of a non-integer is TypeMismatch. The sum is exact. A result that
//!   does not fit i64 is Overflow (at finish).
//! * MIN/MAX use `val_lt`, a strict total order (NULL < BOOLEAN < INTEGER <
//!   TEXT, text bytewise). Over no values they are NULL, as SUM is.
//! * Counting past i64::MAX inputs is Overflow (capacity bound).
//!
//! `Acc` computes it (`Acc::update` refines `step`, `Acc::finish` refines
//! `finish`). Accumulators are mergeable: `lemma_fold_merge` shows that
//! merging the folds of `a` and `b` gives the fold of `a ++ b`, so
//! morsel-parallel aggregation equals the sequential fold. Within the
//! capacity bound, errors do not depend on the state (`lemma_step_err`), so
//! each morsel's first error is the sequential fold's error at that row.
use crate::expr::*;
use clank_spec::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggFn {
    CountStar,
    Count,
    Sum,
    Min,
    Max,
}

/// Abstract accumulator: inputs counted, exact sum, extreme value so far.
pub ghost struct AggAbs {
    pub n: int,
    pub sum: int,
    pub ext: Option<Val>,
}

// ---------------------------------------------------------------- order

pub open spec fn val_rank(v: Val) -> int {
    match v {
        Val::Null => 0,
        Val::Bool(_) => 1,
        Val::Int(_) => 2,
        Val::Text(_) => 3,
    }
}

pub open spec fn b01(b: bool) -> int {
    if b {
        1
    } else {
        0
    }
}

/// Strict total order on values (see the module doc).
pub open spec fn val_lt(a: Val, b: Val) -> bool {
    match (a, b) {
        (Val::Bool(x), Val::Bool(y)) => b01(x) < b01(y),
        (Val::Int(x), Val::Int(y)) => x < y,
        (Val::Text(x), Val::Text(y)) => bytes_cmp(x, y) < 0,
        _ => val_rank(a) < val_rank(b),
    }
}

proof fn lemma_bytes_cmp_range(a: Seq<u8>, b: Seq<u8>)
    ensures
        -1 <= bytes_cmp(a, b) <= 1,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_bytes_cmp_range(a.drop_first(), b.drop_first());
    }
}

proof fn lemma_bytes_cmp_antisym(a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_cmp(a, b) == -bytes_cmp(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_bytes_cmp_antisym(a.drop_first(), b.drop_first());
    }
}

proof fn lemma_bytes_cmp_eq(a: Seq<u8>, b: Seq<u8>)
    requires
        bytes_cmp(a, b) == 0,
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_bytes_cmp_eq(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

proof fn lemma_bytes_cmp_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        bytes_cmp(a, b) < 0,
        bytes_cmp(b, c) < 0,
    ensures
        bytes_cmp(a, c) < 0,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_bytes_cmp_trans(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

pub proof fn lemma_val_lt_irrefl(a: Val)
    ensures
        !val_lt(a, a),
{
    if let Val::Text(x) = a {
        lemma_bytes_cmp_antisym(x, x);
    }
}

pub proof fn lemma_val_lt_trans(a: Val, b: Val, c: Val)
    requires
        val_lt(a, b),
        val_lt(b, c),
    ensures
        val_lt(a, c),
{
    if let (Val::Text(x), Val::Text(y), Val::Text(z)) = (a, b, c) {
        lemma_bytes_cmp_trans(x, y, z);
    }
}

pub proof fn lemma_val_lt_total(a: Val, b: Val)
    ensures
        val_lt(a, b) || val_lt(b, a) || a == b,
{
    if let (Val::Text(x), Val::Text(y)) = (a, b) {
        lemma_bytes_cmp_range(x, y);
        lemma_bytes_cmp_antisym(x, y);
        if bytes_cmp(x, y) == 0 {
            lemma_bytes_cmp_eq(x, y);
        }
    }
}

pub proof fn lemma_val_lt_asym(a: Val, b: Val)
    requires
        val_lt(a, b),
    ensures
        !val_lt(b, a),
{
    if val_lt(b, a) {
        lemma_val_lt_trans(a, b, a);
        lemma_val_lt_irrefl(a);
    }
}

// ---------------------------------------------------------------- spec

pub open spec fn is_ext(f: AggFn) -> bool {
    f == AggFn::Min || f == AggFn::Max
}

/// `v` replaces the current extreme `c`.
pub open spec fn better(f: AggFn, v: Val, c: Val) -> bool {
    if f == AggFn::Min {
        val_lt(v, c)
    } else {
        val_lt(c, v)
    }
}

/// Fold `v` into the extreme `e`.
pub open spec fn ext_add(f: AggFn, e: Option<Val>, v: Val) -> Option<Val> {
    match e {
        None => Some(v),
        Some(c) => if better(f, v, c) {
            Some(v)
        } else {
            Some(c)
        },
    }
}

/// Merge two extremes; `a` wins ties.
pub open spec fn ext_merge(f: AggFn, a: Option<Val>, b: Option<Val>) -> Option<Val> {
    match b {
        None => a,
        Some(y) => ext_add(f, a, y),
    }
}

pub open spec fn agg_init() -> AggAbs {
    AggAbs { n: 0, sum: 0, ext: None }
}

pub open spec fn agg_bump(s: AggAbs, dsum: int, ext: Option<Val>) -> Result<AggAbs, EvalError> {
    if s.n + 1 > i64::MAX {
        Err(EvalError::Overflow)
    } else {
        Ok(AggAbs { n: s.n + 1, sum: s.sum + dsum, ext })
    }
}

/// One input value. COUNT(*) ignores the value.
pub open spec fn agg_step(f: AggFn, s: AggAbs, v: Val) -> Result<AggAbs, EvalError> {
    if f == AggFn::CountStar {
        agg_bump(s, 0, s.ext)
    } else if v is Null {
        Ok(s)
    } else if f == AggFn::Sum {
        match v {
            Val::Int(x) => agg_bump(s, x as int, s.ext),
            _ => Err(EvalError::TypeMismatch),
        }
    } else if is_ext(f) {
        agg_bump(s, 0, ext_add(f, s.ext, v))
    } else {
        agg_bump(s, 0, s.ext)
    }
}

/// Left fold of `step` from `s`; the first error wins.
pub open spec fn agg_fold_from(f: AggFn, s: AggAbs, vs: Seq<Val>) -> Result<AggAbs, EvalError>
    decreases vs.len(),
{
    if vs.len() == 0 {
        Ok(s)
    } else {
        match agg_fold_from(f, s, vs.drop_last()) {
            Ok(t) => agg_step(f, t, vs.last()),
            Err(e) => Err(e),
        }
    }
}

pub open spec fn agg_fold(f: AggFn, vs: Seq<Val>) -> Result<AggAbs, EvalError> {
    agg_fold_from(f, agg_init(), vs)
}

pub open spec fn agg_finish(f: AggFn, s: AggAbs) -> Result<Val, EvalError> {
    if f == AggFn::CountStar || f == AggFn::Count {
        Ok(Val::Int(s.n as i64))
    } else if f == AggFn::Sum {
        if s.n == 0 {
            Ok(Val::Null)
        } else {
            checked(s.sum)
        }
    } else {
        match s.ext {
            Some(v) => Ok(v),
            None => Ok(Val::Null),
        }
    }
}

/// The aggregate of `vs`.
pub open spec fn agg_spec(f: AggFn, vs: Seq<Val>) -> Result<Val, EvalError> {
    match agg_fold(f, vs) {
        Ok(s) => agg_finish(f, s),
        Err(e) => Err(e),
    }
}

pub open spec fn agg_merge(f: AggFn, a: AggAbs, b: AggAbs) -> Result<AggAbs, EvalError> {
    if a.n + b.n > i64::MAX {
        Err(EvalError::Overflow)
    } else {
        Ok(AggAbs { n: a.n + b.n, sum: a.sum + b.sum, ext: ext_merge(f, a.ext, b.ext) })
    }
}

/// Bounds every reachable state satisfies (they size the executable
/// accumulator).
pub open spec fn agg_wf(f: AggFn, s: AggAbs) -> bool {
    &&& 0 <= s.n <= i64::MAX
    &&& s.n * i64::MIN <= s.sum <= s.n * i64::MAX
    &&& (s.n == 0 ==> s.sum == 0 && s.ext is None)
    &&& (s.ext is Some ==> is_ext(f) && !(s.ext->0 is Null))
    &&& (is_ext(f) && s.n > 0 ==> s.ext is Some)
}

// ---------------------------------------------------------------- theorems

pub proof fn lemma_step_wf(f: AggFn, s: AggAbs, v: Val)
    requires
        agg_wf(f, s),
    ensures
        agg_step(f, s, v) is Ok ==> agg_wf(f, agg_step(f, s, v)->Ok_0),
{
    if agg_step(f, s, v) is Ok {
        let t = agg_step(f, s, v)->Ok_0;
        if t.n == s.n + 1 {
            assert(t.n * i64::MIN == s.n * i64::MIN + i64::MIN) by (nonlinear_arith)
                requires t.n == s.n + 1;
            assert(t.n * i64::MAX == s.n * i64::MAX + i64::MAX) by (nonlinear_arith)
                requires t.n == s.n + 1;
        }
    }
}

pub proof fn lemma_fold_wf(f: AggFn, vs: Seq<Val>)
    ensures
        agg_fold(f, vs) is Ok ==> agg_wf(f, agg_fold(f, vs)->Ok_0),
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_fold_wf(f, vs.drop_last());
        if agg_fold(f, vs.drop_last()) is Ok {
            lemma_step_wf(f, agg_fold(f, vs.drop_last())->Ok_0, vs.last());
        }
    }
}

/// A fold over `vs` counts at most `vs.len()` inputs.
pub proof fn lemma_fold_count(f: AggFn, vs: Seq<Val>)
    ensures
        agg_fold(f, vs) is Ok ==> agg_fold(f, vs)->Ok_0.n <= vs.len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        lemma_fold_count(f, vs.drop_last());
    }
}

/// Within the capacity bound, whether `step` fails (and how) does not depend
/// on the state.
pub proof fn lemma_step_err(f: AggFn, s: AggAbs, t: AggAbs, v: Val)
    requires
        s.n < i64::MAX,
        t.n < i64::MAX,
    ensures
        agg_step(f, s, v) is Err <==> agg_step(f, t, v) is Err,
        agg_step(f, s, v) is Err ==> agg_step(f, s, v) == agg_step(f, t, v),
{
}

/// Merging with the initial state is the identity.
pub proof fn lemma_merge_init(f: AggFn, a: AggAbs)
    requires
        agg_wf(f, a),
    ensures
        agg_merge(f, a, agg_init()) == Ok::<AggAbs, EvalError>(a),
{
}

/// One step commutes with merging a prefix state in front: stepping the
/// merged state equals merging the stepped state, and an error is the same
/// error.
pub proof fn lemma_step_merge(f: AggFn, a: AggAbs, s: AggAbs, v: Val)
    requires
        agg_wf(f, a),
        agg_wf(f, s),
        a.n + s.n + 1 <= i64::MAX,
    ensures
        agg_merge(f, a, s) is Ok,
        agg_step(f, s, v) is Ok ==> agg_step(f, agg_merge(f, a, s)->Ok_0, v) == agg_merge(
            f,
            a,
            agg_step(f, s, v)->Ok_0,
        ),
        agg_step(f, s, v) is Err ==> agg_step(f, agg_merge(f, a, s)->Ok_0, v) == agg_step(f, s, v),
{
    let t = agg_merge(f, a, s)->Ok_0;
    lemma_ext_add_assoc(f, a.ext, s.ext, v);
    lemma_step_err(f, t, s, v);
}

proof fn lemma_ext_add_assoc(f: AggFn, e: Option<Val>, y: Option<Val>, v: Val)
    requires
        e is Some ==> !(e->0 is Null),
        y is Some ==> !(y->0 is Null),
    ensures
        ext_add(f, ext_merge(f, e, y), v) == ext_merge(f, e, ext_add(f, y, v)),
{
    if let (Some(a), Some(b)) = (e, y) {
        lemma_val_lt_total(a, b);
        lemma_val_lt_total(a, v);
        lemma_val_lt_total(b, v);
        lemma_val_lt_irrefl(a);
        lemma_val_lt_irrefl(b);
        lemma_val_lt_irrefl(v);
        if val_lt(b, a) && val_lt(v, b) {
            lemma_val_lt_trans(v, b, a);
        }
        if val_lt(a, b) && val_lt(b, v) {
            lemma_val_lt_trans(a, b, v);
        }
        if val_lt(b, a) {
            lemma_val_lt_asym(b, a);
        }
        if val_lt(a, b) {
            lemma_val_lt_asym(a, b);
        }
        if val_lt(v, b) {
            lemma_val_lt_asym(v, b);
        }
        if val_lt(a, v) {
            lemma_val_lt_asym(a, v);
        }
    }
}

/// Continuing a fold from `a` equals merging `a` with a fold from `init`.
proof fn lemma_fold_from_merge(f: AggFn, a: AggAbs, vs: Seq<Val>)
    requires
        agg_wf(f, a),
        a.n + vs.len() <= i64::MAX,
        agg_fold(f, vs) is Ok,
    ensures
        agg_merge(f, a, agg_fold(f, vs)->Ok_0) == agg_fold_from(f, a, vs),
    decreases vs.len(),
{
    if vs.len() == 0 {
        assert(agg_merge(f, a, agg_init())->Ok_0 == a);
    } else {
        let p = vs.drop_last();
        let v = vs.last();
        assert(agg_fold(f, p) is Ok);
        lemma_fold_from_merge(f, a, p);
        lemma_fold_count(f, p);
        lemma_fold_wf(f, p);
        let s = agg_fold(f, p)->Ok_0;
        let t = agg_fold_from(f, a, p)->Ok_0;
        assert(t == agg_merge(f, a, s)->Ok_0);
        lemma_ext_add_assoc(f, a.ext, s.ext, v);
        assert(agg_fold_from(f, a, vs) == agg_step(f, t, v));
        assert(agg_fold(f, vs) == agg_step(f, s, v));
    }
}

/// Folding `a ++ b` equals merging the folds of `a` and `b` (morsel
/// parallelism), within the capacity bound.
pub proof fn lemma_fold_merge(f: AggFn, a: Seq<Val>, b: Seq<Val>)
    requires
        agg_fold(f, a) is Ok,
        a.len() + b.len() <= i64::MAX,
    ensures
        agg_fold(f, b) is Ok ==> agg_merge(f, agg_fold(f, a)->Ok_0, agg_fold(f, b)->Ok_0) == agg_fold(f, a + b),
        agg_fold(f, b) is Err ==> agg_fold(f, a + b) == agg_fold(f, b),
{
    lemma_fold_wf(f, a);
    lemma_fold_count(f, a);
    let s = agg_fold(f, a)->Ok_0;
    lemma_fold_from_a(f, a, b);
    if agg_fold(f, b) is Ok {
        lemma_fold_from_merge(f, s, b);
    } else {
        lemma_fold_err(f, s, b);
    }
}

/// `agg_fold(a ++ b)` continues `agg_fold(a)` with `b`.
proof fn lemma_fold_from_a(f: AggFn, a: Seq<Val>, b: Seq<Val>)
    requires
        agg_fold(f, a) is Ok,
    ensures
        agg_fold(f, a + b) == agg_fold_from(f, agg_fold(f, a)->Ok_0, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_fold_from_a(f, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// Within the capacity bound, a fold from `s` fails exactly where the fold
/// from `init` fails, with the same error.
proof fn lemma_fold_err(f: AggFn, s: AggAbs, vs: Seq<Val>)
    requires
        agg_wf(f, s),
        s.n + vs.len() <= i64::MAX,
        agg_fold(f, vs) is Err,
    ensures
        agg_fold_from(f, s, vs) == agg_fold(f, vs),
    decreases vs.len(),
{
    let p = vs.drop_last();
    let v = vs.last();
    lemma_fold_count(f, p);
    if agg_fold(f, p) is Err {
        lemma_fold_err(f, s, p);
    } else {
        lemma_fold_from_merge(f, s, p);
        lemma_fold_wf(f, p);
        let t = agg_fold_from(f, s, p)->Ok_0;
        let u = agg_fold(f, p)->Ok_0;
        lemma_step_err(f, t, u, v);
    }
}

/// Merging is commutative on reachable states (so the order in which morsel
/// results, or DISTINCT values, are combined does not matter).
pub proof fn lemma_merge_comm(f: AggFn, a: AggAbs, b: AggAbs)
    requires
        agg_wf(f, a),
        agg_wf(f, b),
    ensures
        agg_merge(f, a, b) == agg_merge(f, b, a),
{
    if let (Some(x), Some(y)) = (a.ext, b.ext) {
        lemma_val_lt_total(x, y);
        if val_lt(x, y) {
            lemma_val_lt_asym(x, y);
        }
        if val_lt(y, x) {
            lemma_val_lt_asym(y, x);
        }
    }
}

/// The MIN (MAX) of `vs` is one of its non-NULL values and no non-NULL value
/// is smaller (larger).
pub proof fn lemma_fold_ext(f: AggFn, vs: Seq<Val>)
    requires
        is_ext(f),
        agg_fold(f, vs) is Ok,
    ensures
        ({
            let e = agg_fold(f, vs)->Ok_0.ext;
            &&& e is Some ==> vs.contains(e->0)
            &&& e is None ==> forall|i: int| 0 <= i < vs.len() ==> vs[i] is Null
            &&& e is Some ==> forall|i: int|
                #![trigger vs[i]]
                0 <= i < vs.len() && !(vs[i] is Null) ==> !better(f, vs[i], e->0)
        }),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let p = vs.drop_last();
        let v = vs.last();
        lemma_fold_ext(f, p);
        let e0 = agg_fold(f, p)->Ok_0.ext;
        let e = agg_fold(f, vs)->Ok_0.ext;
        assert(forall|i: int| 0 <= i < p.len() ==> vs[i] == p[i]);
        lemma_val_lt_irrefl(v);
        if let Some(m) = e {
            assert forall|i: int|
                #![trigger vs[i]]
                0 <= i < vs.len() && !(vs[i] is Null) implies !better(f, vs[i], m) by {
                if i < p.len() && better(f, vs[i], m) {
                    // Then `v` replaced the earlier extreme `c`.
                    let c = e0->0;
                    if f == AggFn::Min {
                        lemma_val_lt_trans(vs[i], m, c);
                    } else {
                        lemma_val_lt_trans(c, m, vs[i]);
                    }
                }
            }
            if e == e0 {
                let j = choose|j: int| 0 <= j < p.len() && p[j] == m;
                assert(vs[j] == m);
            } else {
                assert(vs[vs.len() - 1] == m);
            }
        }
    }
}

// ---------------------------------------------------------------- exec

pub fn val_lt_exec(a: &Value, b: &Value) -> (r: bool)
    ensures
        r == val_lt(a@, b@),
{
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => !*x && *y,
        (Value::Int(x), Value::Int(y)) => *x < *y,
        (Value::Text(x), Value::Text(y)) => bytes_cmp_exec(x.as_slice(), y.as_slice()) < 0,
        _ => rank_exec(a) < rank_exec(b),
    }
}

fn rank_exec(v: &Value) -> (r: u8)
    ensures
        r as int == val_rank(v@),
{
    match v {
        Value::Null => 0,
        Value::Bool(_) => 1,
        Value::Int(_) => 2,
        Value::Text(_) => 3,
    }
}

fn is_min(f: AggFn) -> (b: bool)
    ensures
        b == (f == AggFn::Min),
{
    match f {
        AggFn::Min => true,
        _ => false,
    }
}

/// Executable accumulator. Fields are private: every value is built by
/// `new` and changed by `update`/`merge`, which keep `wf`.
pub struct Acc {
    f: AggFn,
    n: i64,
    sum: i128,
    ext: Option<Value>,
}

impl Acc {
    pub closed spec fn func(&self) -> AggFn {
        self.f
    }

    pub closed spec fn abs(&self) -> AggAbs {
        AggAbs {
            n: self.n as int,
            sum: self.sum as int,
            ext: match self.ext {
                Some(v) => Some(v@),
                None => None,
            },
        }
    }

    pub closed spec fn inv(&self) -> bool {
        agg_wf(self.f, self.abs())
    }

    pub proof fn lemma_inv(&self)
        ensures
            self.inv() == agg_wf(self.func(), self.abs()),
    {
    }

    pub fn new(f: AggFn) -> (r: Acc)
        ensures
            r.func() == f,
            r.abs() == agg_init(),
            r.inv(),
    {
        Acc { f, n: 0, sum: 0, ext: None }
    }

    pub fn func_exec(&self) -> (r: AggFn)
        ensures
            r == self.func(),
    {
        self.f
    }

    fn bump(&mut self) -> (r: Result<(), EvalError>)
        requires
            old(self).inv(),
        ensures
            final(self).f == old(self).f && final(self).sum == old(self).sum && final(self).ext == old(self).ext,
            old(self).n + 1 > i64::MAX ==> r == Err::<(), EvalError>(EvalError::Overflow),
            old(self).n + 1 <= i64::MAX ==> r is Ok && final(self).n == old(self).n + 1,
    {
        if self.n == i64::MAX {
            Err(EvalError::Overflow)
        } else {
            self.n = self.n + 1;
            Ok(())
        }
    }

    /// Fold one input value (any value for COUNT(*)).
    // The per-row hot path: inlined into the scan loop.
    #[inline(always)]
    pub fn update(&mut self, v: &Value) -> (r: Result<(), EvalError>)
        requires
            old(self).inv(),
        ensures
            final(self).func() == old(self).func(),
            match agg_step(old(self).func(), old(self).abs(), v@) {
                Ok(s) => r is Ok && final(self).abs() == s && final(self).inv(),
                Err(e) => r == Err::<(), EvalError>(e),
            },
    {
        proof {
            lemma_step_wf(self.f, self.abs(), v@);
        }
        if let AggFn::CountStar = self.f {
            return self.bump();
        }
        if let Value::Null = v {
            return Ok(());
        }
        match self.f {
            AggFn::Sum => match v {
                Value::Int(x) => {
                    if self.n == i64::MAX {
                        return Err(EvalError::Overflow);
                    }
                    proof {
                        let n = self.n as int;
                        assert((n + 1) * i64::MIN == n * i64::MIN + i64::MIN) by (nonlinear_arith);
                        assert((n + 1) * i64::MAX == n * i64::MAX + i64::MAX) by (nonlinear_arith);
                        assert((n + 1) * i64::MIN >= i64::MAX * i64::MIN) by (nonlinear_arith)
                            requires n + 1 <= i64::MAX;
                        assert((n + 1) * i64::MAX <= i64::MAX * i64::MAX) by (nonlinear_arith)
                            requires n + 1 <= i64::MAX, n >= 0;
                    }
                    self.sum = self.sum + *x as i128;
                    self.n = self.n + 1;
                    Ok(())
                },
                _ => Err(EvalError::TypeMismatch),
            },
            AggFn::Min | AggFn::Max => {
                if self.n == i64::MAX {
                    return Err(EvalError::Overflow);
                }
                let replace = match &self.ext {
                    None => true,
                    Some(c) => if is_min(self.f) {
                        val_lt_exec(v, c)
                    } else {
                        val_lt_exec(c, v)
                    },
                };
                if replace {
                    self.ext = Some(v.clone_value());
                }
                self.n = self.n + 1;
                Ok(())
            },
            _ => self.bump(),
        }
    }

    /// Merge another accumulator of the same function into this one.
    pub fn merge(&mut self, o: &Acc) -> (r: Result<(), EvalError>)
        requires
            old(self).inv(),
            o.inv(),
            o.func() == old(self).func(),
        ensures
            final(self).func() == old(self).func(),
            match agg_merge(old(self).func(), old(self).abs(), o.abs()) {
                Ok(s) => r is Ok && final(self).abs() == s && final(self).inv(),
                Err(e) => r == Err::<(), EvalError>(e),
            },
    {
        if self.n > i64::MAX - o.n {
            return Err(EvalError::Overflow);
        }
        proof {
            let (n, m) = (self.n as int, o.n as int);
            assert(n * i64::MIN + m * i64::MIN == (n + m) * i64::MIN) by (nonlinear_arith);
            assert(n * i64::MAX + m * i64::MAX == (n + m) * i64::MAX) by (nonlinear_arith);
            assert((n + m) * i64::MIN >= i64::MAX * i64::MIN) by (nonlinear_arith)
                requires n + m <= i64::MAX, n >= 0, m >= 0;
            assert((n + m) * i64::MAX <= i64::MAX * i64::MAX) by (nonlinear_arith)
                requires n + m <= i64::MAX, n >= 0, m >= 0;
            assert(o.ext is Some ==> o.abs().ext == Some(o.ext->0@));
        }
        self.n = self.n + o.n;
        self.sum = self.sum + o.sum;
        if let Some(y) = &o.ext {
            let replace = match &self.ext {
                None => true,
                Some(c) => if is_min(self.f) {
                    val_lt_exec(y, c)
                } else {
                    val_lt_exec(c, y)
                },
            };
            if replace {
                self.ext = Some(y.clone_value());
            }
        }
        Ok(())
    }

    pub fn finish(&self) -> (r: Result<Value, EvalError>)
        requires
            self.inv(),
        ensures
            match agg_finish(self.func(), self.abs()) {
                Ok(v) => r is Ok && r->Ok_0@ == v,
                Err(e) => r == Err::<Value, EvalError>(e),
            },
    {
        match self.f {
            AggFn::CountStar | AggFn::Count => Ok(Value::Int(self.n)),
            AggFn::Sum => {
                if self.n == 0 {
                    Ok(Value::Null)
                } else if self.sum < i64::MIN as i128 || self.sum > i64::MAX as i128 {
                    Err(EvalError::Overflow)
                } else {
                    Ok(Value::Int(self.sum as i64))
                }
            },
            _ => match &self.ext {
                Some(v) => Ok(v.clone_value()),
                None => Ok(Value::Null),
            },
        }
    }
}

} // verus!
