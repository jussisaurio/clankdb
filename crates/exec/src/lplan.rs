//! The plan the executor runs (DESIGN.md, Q2): `LPlan`, an exec plan whose
//! view is a spec `Plan` (`clank_spec::plan`), and `Planned`, a plan with
//! the ghost original it means the same as (`equiv`). Only the verified
//! rewrites here change a `Planned`: an optimizer names a `Step` and the
//! path to the node to take it at, and a step that does not apply there
//! leaves the plan as it is. So the optimizer is untrusted; binding SQL to
//! the original plan is glue.
use crate::agg::AggFn;
use crate::expr::*;
#[cfg(verus_keep_ghost)]
use clank_spec::congr::*;
use clank_spec::plan as sp;
#[cfg(verus_keep_ghost)]
use clank_spec::rewrite::*;
use vstd::prelude::*;

verus! {

/// The spec expression of an exec expression.
pub open spec fn lower(e: Expr) -> sp::Expr
    decreases e,
{
    match e {
        Expr::Col(i) => sp::Expr::Col(i as nat),
        Expr::Lit(v) => sp::Expr::Lit(v@),
        Expr::Unary(op, a) => {
            let x = Box::new(lower(*a));
            match op {
                UnOp::Neg => sp::Expr::Neg(x),
                UnOp::Not => sp::Expr::Not(x),
                UnOp::IsNull => sp::Expr::IsNull(x),
                UnOp::IsNotNull => sp::Expr::Not(Box::new(sp::Expr::IsNull(x))),
            }
        },
        Expr::Binary(op, a, b) => {
            let (x, y) = (Box::new(lower(*a)), Box::new(lower(*b)));
            match op {
                BinOp::Add => sp::Expr::Arith(sp::Arith::Add, x, y),
                BinOp::Sub => sp::Expr::Arith(sp::Arith::Sub, x, y),
                BinOp::Mul => sp::Expr::Arith(sp::Arith::Mul, x, y),
                BinOp::Div => sp::Expr::Arith(sp::Arith::Div, x, y),
                BinOp::Rem => sp::Expr::Arith(sp::Arith::Rem, x, y),
                BinOp::Eq => sp::Expr::Cmp(sp::Cmp::Eq, x, y),
                BinOp::Ne => sp::Expr::Cmp(sp::Cmp::Ne, x, y),
                BinOp::Lt => sp::Expr::Cmp(sp::Cmp::Lt, x, y),
                BinOp::Le => sp::Expr::Cmp(sp::Cmp::Le, x, y),
                BinOp::Gt => sp::Expr::Cmp(sp::Cmp::Gt, x, y),
                BinOp::Ge => sp::Expr::Cmp(sp::Cmp::Ge, x, y),
                BinOp::And => sp::Expr::And(x, y),
                BinOp::Or => sp::Expr::Or(x, y),
                BinOp::Concat => sp::Expr::Concat(x, y),
            }
        },
    }
}

pub open spec fn lowers(es: Seq<Expr>) -> Seq<sp::Expr> {
    es.map_values(|e: Expr| lower(e))
}

/// One aggregate of an aggregate node: the function, its argument (which
/// COUNT(*) does not read) and DISTINCT.
pub struct LAgg {
    pub f: AggFn,
    pub arg: Expr,
    pub distinct: bool,
}

pub open spec fn fn_view(f: AggFn) -> sp::AggFn {
    match f {
        AggFn::CountStar => sp::AggFn::CountStar,
        AggFn::Count => sp::AggFn::Count,
        AggFn::Sum => sp::AggFn::Sum,
        AggFn::Min => sp::AggFn::Min,
        AggFn::Max => sp::AggFn::Max,
    }
}

pub open spec fn agg_view(a: LAgg) -> sp::Agg {
    sp::Agg { f: fn_view(a.f), arg: lower(a.arg), distinct: a.distinct }
}

pub open spec fn aggs_view(s: Seq<LAgg>) -> Seq<sp::Agg> {
    s.map_values(|a: LAgg| agg_view(a))
}

/// A plan the executor runs.
pub enum LPlan {
    Scan(usize),
    Filter(Expr, Box<LPlan>),
    Mark(Expr, Box<LPlan>),
    Project(Vec<Expr>, Box<LPlan>),
    Cross(Box<LPlan>, Box<LPlan>),
    /// `Hash(lk, rk, n, build_left, l, r)`: the mark of `lk = rk` over the
    /// cross product of `l` and `r`, where `lk` reads the left row, `rk` the
    /// right row, and `n` is the width of the left row. A hash join, which
    /// builds on `l` when `build_left` and on `r` otherwise.
    Hash(Expr, Expr, usize, bool, Box<LPlan>, Box<LPlan>),
    /// `Join(k, on, l, r)`: the LEFT, semi or anti join of `l` and `r` on
    /// `on`, which reads the left row's columns and then the right row's.
    Join(sp::JoinKind, Expr, Box<LPlan>, Box<LPlan>),
    /// The rows of the plan, each once.
    Distinct(Box<LPlan>),
    /// GROUP BY the key expressions, then the aggregates: one row per
    /// group, its key and then its aggregates.
    Aggregate(Vec<Expr>, Vec<LAgg>, Box<LPlan>),
}

pub open spec fn view_of(p: LPlan) -> sp::Plan
    decreases p,
{
    match p {
        LPlan::Scan(t) => sp::Plan::Scan(t as nat),
        LPlan::Filter(e, q) => filter_of(lower(e), view_of(*q)),
        LPlan::Mark(e, q) => mark_of(lower(e), view_of(*q)),
        LPlan::Project(es, q) => project_of(lowers(es@), view_of(*q)),
        LPlan::Cross(l, r) => cross_of(view_of(*l), view_of(*r)),
        LPlan::Hash(lk, rk, n, _, l, r) => mark_of(
            eq_keys(lower(lk), lower(rk), n as nat),
            cross_of(view_of(*l), view_of(*r)),
        ),
        LPlan::Join(k, on, l, r) => join_of(k, lower(on), view_of(*l), view_of(*r)),
        LPlan::Distinct(q) => sp::Plan::Distinct(Box::new(view_of(*q))),
        LPlan::Aggregate(keys, aggs, q) => sp::Plan::Aggregate(
            lowers(keys@),
            aggs_view(aggs@),
            Box::new(view_of(*q)),
        ),
    }
}

impl View for LPlan {
    type V = sp::Plan;

    open spec fn view(&self) -> sp::Plan {
        view_of(*self)
    }
}

/// The widths of the tables, as `equiv` takes them.
pub open spec fn wmap(ws: Seq<usize>) -> Map<nat, nat> {
    Map::new(Set::range(0, ws.len()), |t: nat| ws[t as int] as nat)
}

/// Where a step is taken: the child of a filter, mark or projection
/// (`Down`), or a side of a cross product, hash join or join.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dir {
    Down,
    Left,
    Right,
}

/// A rewrite at one node. Each is a lemma of `clank_spec::rewrite`.
pub enum Step {
    /// `Filter(q, x)` to `Filter(q, Mark(c, x))`, `c` the conjunct of `q`
    /// the path picks (`true` is the right side of an AND).
    Mark(Vec<bool>),
    /// `Mark(c, l × r)` to `Mark(c, l) × r`, when `c` reads only `l`.
    MarkLeft,
    /// `Mark(c, l × r)` to `l × Mark(c', r)`, when `c` reads only `r`.
    MarkRight,
    /// `l × r` to the columns of `l × r` picked from `r × l`.
    Commute,
    /// `(a × b) × c` to `a × (b × c)`.
    AssocRight,
    /// `a × (b × c)` to `(a × b) × c`.
    AssocLeft,
    /// `Mark(lk = rk, l × r)` to a hash join, building on `l` when true.
    Hash(bool),
}

pub(crate) fn copy_expr(e: &Expr) -> (r: Expr)
    ensures
        lower(r) == lower(*e),
    decreases e,
{
    match e {
        Expr::Col(i) => Expr::Col(*i),
        Expr::Lit(v) => Expr::Lit(v.clone_value()),
        Expr::Unary(op, a) => Expr::Unary(*op, Box::new(copy_expr(a))),
        Expr::Binary(op, a, b) => Expr::Binary(*op, Box::new(copy_expr(a)), Box::new(copy_expr(b))),
    }
}

/// `e` reads only columns below `n`.
pub(crate) fn cols_below(e: &Expr, n: usize) -> (b: bool)
    ensures
        b ==> cols_lt(lower(*e), n as nat),
    decreases e,
{
    match e {
        Expr::Col(i) => {
            let b = *i < n;
            proof {
                if b {
                    assert forall|j: nat| #[trigger] reads(lower(*e), j) implies j < n by {}
                }
            }
            b
        },
        Expr::Lit(_) => true,
        Expr::Unary(_, a) => {
            let b = cols_below(a, n);
            proof {
                if b {
                    assert forall|j: nat| #[trigger] reads(lower(*e), j) implies j < n by {
                        reveal_with_fuel(reads, 3);
                        assert(reads(lower(**a), j));
                    }
                }
            }
            b
        },
        Expr::Binary(_, a, c) => {
            let b = cols_below(a, n) && cols_below(c, n);
            proof {
                if b {
                    assert forall|j: nat| #[trigger] reads(lower(*e), j) implies j < n by {
                        reveal_with_fuel(reads, 2);
                        assert(reads(lower(**a), j) || reads(lower(**c), j));
                    }
                }
            }
            b
        },
    }
}

/// `e` reading column `i - n` where it read column `i`, when it reads no
/// column below `n`.
pub(crate) fn unshift(e: &Expr, n: usize) -> (r: Option<Expr>)
    ensures
        r matches Some(x) ==> shift(lower(x), n as nat) == lower(*e),
    decreases e,
{
    proof {
        reveal_with_fuel(rename, 2);
    }
    match e {
        Expr::Col(i) => if *i >= n {
            Some(Expr::Col(*i - n))
        } else {
            None
        },
        Expr::Lit(v) => Some(Expr::Lit(v.clone_value())),
        Expr::Unary(op, a) => match unshift(a, n) {
            Some(x) => Some(Expr::Unary(*op, Box::new(x))),
            None => None,
        },
        Expr::Binary(op, a, b) => match unshift(a, n) {
            Some(x) => match unshift(b, n) {
                Some(y) => Some(Expr::Binary(*op, Box::new(x), Box::new(y))),
                None => None,
            },
            None => None,
        },
    }
}

/// The conjunct of `q` that `path` picks from position `i`.
fn conj_at<'a>(q: &'a Expr, path: &Vec<bool>, i: usize) -> (r: &'a Expr)
    requires
        i <= path.len(),
    ensures
        conj_of(lower(*r), lower(*q)),
    decreases path.len() - i,
{
    if i < path.len() {
        match q {
            Expr::Binary(BinOp::And, a, b) => if path[i] {
                conj_at(b, path, i + 1)
            } else {
                conj_at(a, path, i + 1)
            },
            _ => q,
        }
    } else {
        q
    }
}

/// The width of the rows of `p`, when it fits.
pub(crate) fn width(p: &LPlan, ws: &Vec<usize>) -> (r: Option<usize>)
    ensures
        r matches Some(n) ==> n == sp::arity(p@, wmap(ws@)),
    decreases p,
{
    proof {
        reveal_with_fuel(sp::arity, 2);
        reveal_with_fuel(view_of, 2);
    }
    match p {
        LPlan::Scan(t) => if *t < ws.len() {
            Some(ws[*t])
        } else {
            Some(0)
        },
        LPlan::Filter(_, q) => width(q, ws),
        LPlan::Mark(_, q) => width(q, ws),
        LPlan::Distinct(q) => width(q, ws),
        LPlan::Project(es, _) => Some(es.len()),
        LPlan::Aggregate(keys, aggs, _) => if keys.len() <= usize::MAX - aggs.len() {
            Some(keys.len() + aggs.len())
        } else {
            None
        },
        LPlan::Cross(l, r) => match (width(l, ws), width(r, ws)) {
            (Some(a), Some(b)) => if a <= usize::MAX - b {
                Some(a + b)
            } else {
                None
            },
            _ => None,
        },
        LPlan::Hash(_, _, _, _, l, r) => match (width(l, ws), width(r, ws)) {
            (Some(a), Some(b)) => if a <= usize::MAX - b {
                Some(a + b)
            } else {
                None
            },
            _ => None,
        },
        LPlan::Join(k, _, l, r) => match k {
            sp::JoinKind::Left => match (width(l, ws), width(r, ws)) {
                (Some(a), Some(b)) => if a <= usize::MAX - b {
                    Some(a + b)
                } else {
                    None
                },
                _ => None,
            },
            _ => width(l, ws),
        },
    }
}

/// The projection that puts the columns of `r × l` back in the order of
/// `l × r`, `n` and `m` the widths of `l` and `r`.
fn swap_cols(n: usize, m: usize) -> (r: Vec<Expr>)
    requires
        n + m <= usize::MAX,
    ensures
        lowers(r@) == swap(n as nat, m as nat),
{
    let mut v: Vec<Expr> = Vec::new();
    let mut i: usize = 0;
    while i < n + m
        invariant
            i <= n + m,
            n + m <= usize::MAX,
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> lower(#[trigger] v@[j]) == swap(n as nat, m as nat)[j],
        decreases n + m - i,
    {
        let c = if i < n {
            i + m
        } else {
            i - n
        };
        v.push(Expr::Col(c));
        i = i + 1;
    }
    assert(lowers(v@) =~= swap(n as nat, m as nat));
    v
}

/// The keys of a hash join for `Mark(c, l × r)`: the width `n` of `l`, `a`
/// and `k`, when `c` is `a = b` with `a` over the left row and `b` the
/// shift of `k` over the right row. Otherwise `c` back.
fn hash_split(c: Expr, l: &LPlan, ws: &Vec<usize>) -> (r: Result<(usize, Expr, Expr), Expr>)
    ensures
        r matches Ok((n, a, k)) ==> (n == sp::arity(l@, wmap(ws@)) && cols_lt(lower(a), n as nat)
            && eq_keys(lower(a), lower(k), n as nat) == lower(c)),
        r matches Err(d) ==> d == c,
{
    let n = match width(l, ws) {
        Some(n) => n,
        None => return Err(c),
    };
    match c {
        Expr::Binary(BinOp::Eq, a, b) => if cols_below(&a, n) {
            match unshift(&b, n) {
                Some(k) => Ok((n, *a, k)),
                None => Err(Expr::Binary(BinOp::Eq, a, b)),
            }
        } else {
            Err(Expr::Binary(BinOp::Eq, a, b))
        },
        other => Err(other),
    }
}

/// One step at the root of `p`.
fn step_root(p: LPlan, step: &Step, ws: &Vec<usize>) -> (r: LPlan)
    ensures
        sp::equiv(p@, r@, wmap(ws@)),
        sp::arity(r@, wmap(ws@)) == sp::arity(p@, wmap(ws@)),
{
    let ghost w = wmap(ws@);
    let ghost p0 = p@;
    proof {
        lemma_equiv_refl(p0, w);
        reveal_with_fuel(view_of, 3);
        reveal_with_fuel(sp::arity, 3);
    }
    match step {
        Step::Mark(path) => match p {
            LPlan::Filter(q, x) => {
                let c = copy_expr(conj_at(&q, path, 0));
                proof {
                    lemma_mark_intro(lower(c), lower(q), (*x)@, w);
                }
                LPlan::Filter(q, Box::new(LPlan::Mark(c, x)))
            },
            other => other,
        },
        Step::MarkLeft => match p {
            LPlan::Mark(c, x) => match *x {
                LPlan::Cross(l, r) => {
                    let ok = match width(&l, ws) {
                        Some(n) => cols_below(&c, n),
                        None => false,
                    };
                    if ok {
                        proof {
                            lemma_mark_cross_left(lower(c), (*l)@, (*r)@, w);
                        }
                        LPlan::Cross(Box::new(LPlan::Mark(c, l)), r)
                    } else {
                        LPlan::Mark(c, Box::new(LPlan::Cross(l, r)))
                    }
                },
                other => LPlan::Mark(c, Box::new(other)),
            },
            other => other,
        },
        Step::MarkRight => match p {
            LPlan::Mark(c, x) => match *x {
                LPlan::Cross(l, r) => match width(&l, ws) {
                    Some(n) => match unshift(&c, n) {
                        Some(k) => {
                            proof {
                                lemma_mark_cross_right(lower(k), (*l)@, (*r)@, w);
                            }
                            LPlan::Cross(l, Box::new(LPlan::Mark(k, r)))
                        },
                        None => LPlan::Mark(c, Box::new(LPlan::Cross(l, r))),
                    },
                    None => LPlan::Mark(c, Box::new(LPlan::Cross(l, r))),
                },
                other => LPlan::Mark(c, Box::new(other)),
            },
            other => other,
        },
        Step::Commute => match p {
            LPlan::Cross(l, r) => match (width(&l, ws), width(&r, ws)) {
                (Some(n), Some(m)) => if n <= usize::MAX - m {
                    let es = swap_cols(n, m);
                    proof {
                        lemma_cross_comm((*l)@, (*r)@, w);
                    }
                    LPlan::Project(es, Box::new(LPlan::Cross(r, l)))
                } else {
                    LPlan::Cross(l, r)
                },
                _ => LPlan::Cross(l, r),
            },
            other => other,
        },
        Step::AssocRight => match p {
            LPlan::Cross(ab, c) => match *ab {
                LPlan::Cross(a, b) => {
                    proof {
                        lemma_cross_assoc((*a)@, (*b)@, (*c)@, w);
                    }
                    LPlan::Cross(a, Box::new(LPlan::Cross(b, c)))
                },
                other => LPlan::Cross(Box::new(other), c),
            },
            other => other,
        },
        Step::AssocLeft => match p {
            LPlan::Cross(a, bc) => match *bc {
                LPlan::Cross(b, c) => {
                    proof {
                        lemma_cross_assoc((*a)@, (*b)@, (*c)@, w);
                        lemma_equiv_sym(
                            cross_of(cross_of((*a)@, (*b)@), (*c)@),
                            cross_of((*a)@, cross_of((*b)@, (*c)@)),
                            w,
                        );
                    }
                    LPlan::Cross(Box::new(LPlan::Cross(a, b)), c)
                },
                other => LPlan::Cross(a, Box::new(other)),
            },
            other => other,
        },
        Step::Hash(build_left) => match p {
            LPlan::Mark(c, x) => match *x {
                LPlan::Cross(l, r) => match hash_split(c, &l, ws) {
                    Ok((n, a, k)) => LPlan::Hash(a, k, n, *build_left, l, r),
                    Err(c) => LPlan::Mark(c, Box::new(LPlan::Cross(l, r))),
                },
                other => LPlan::Mark(c, Box::new(other)),
            },
            other => other,
        },
    }
}

/// A step at the node `path` picks, from position `i`.
fn step_at(p: LPlan, path: &Vec<Dir>, i: usize, step: &Step, ws: &Vec<usize>) -> (r: LPlan)
    requires
        i <= path.len(),
    ensures
        sp::equiv(p@, r@, wmap(ws@)),
        sp::arity(r@, wmap(ws@)) == sp::arity(p@, wmap(ws@)),
    decreases path.len() - i,
{
    let ghost w = wmap(ws@);
    let ghost p0 = p@;
    proof {
        lemma_equiv_refl(p0, w);
        reveal_with_fuel(view_of, 2);
        reveal_with_fuel(sp::arity, 2);
    }
    if i == path.len() {
        return step_root(p, step, ws);
    }
    let d = path[i];
    match p {
        LPlan::Filter(e, x) => if d == Dir::Down {
            let y = step_at(*x, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr((*x)@, y@, y@, lower(e), seq![], w);
            }
            LPlan::Filter(e, Box::new(y))
        } else {
            LPlan::Filter(e, x)
        },
        LPlan::Distinct(x) => if d == Dir::Down {
            let y = step_at(*x, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr((*x)@, y@, y@, sp::Expr::Col(0), seq![], w);
            }
            LPlan::Distinct(Box::new(y))
        } else {
            LPlan::Distinct(x)
        },
        LPlan::Aggregate(keys, aggs, x) => if d == Dir::Down {
            let y = step_at(*x, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr_agg(
                    (*x)@,
                    y@,
                    y@,
                    lowers(keys@),
                    aggs_view(aggs@),
                    sp::JoinKind::Semi,
                    sp::Expr::Col(0),
                    w,
                );
            }
            LPlan::Aggregate(keys, aggs, Box::new(y))
        } else {
            LPlan::Aggregate(keys, aggs, x)
        },
        LPlan::Mark(e, x) => if d == Dir::Down {
            let y = step_at(*x, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr((*x)@, y@, y@, lower(e), seq![], w);
            }
            LPlan::Mark(e, Box::new(y))
        } else {
            LPlan::Mark(e, x)
        },
        LPlan::Project(es, x) => if d == Dir::Down {
            let y = step_at(*x, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr((*x)@, y@, y@, sp::Expr::Col(0), lowers(es@), w);
            }
            LPlan::Project(es, Box::new(y))
        } else {
            LPlan::Project(es, x)
        },
        LPlan::Cross(l, r) => if d == Dir::Left {
            let y = step_at(*l, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr((*l)@, y@, (*r)@, sp::Expr::Col(0), seq![], w);
            }
            LPlan::Cross(Box::new(y), r)
        } else if d == Dir::Right {
            let y = step_at(*r, path, i + 1, step, ws);
            proof {
                lemma_equiv_congr((*r)@, y@, (*l)@, sp::Expr::Col(0), seq![], w);
            }
            LPlan::Cross(l, Box::new(y))
        } else {
            LPlan::Cross(l, r)
        },
        LPlan::Hash(lk, rk, n, b, l, r) => {
            let ghost eq = eq_keys(lower(lk), lower(rk), n as nat);
            if d == Dir::Left {
                let y = step_at(*l, path, i + 1, step, ws);
                proof {
                    lemma_equiv_congr((*l)@, y@, (*r)@, eq, seq![], w);
                    lemma_equiv_congr(
                        cross_of((*l)@, (*r)@),
                        cross_of(y@, (*r)@),
                        (*r)@,
                        eq,
                        seq![],
                        w,
                    );
                }
                LPlan::Hash(lk, rk, n, b, Box::new(y), r)
            } else if d == Dir::Right {
                let y = step_at(*r, path, i + 1, step, ws);
                proof {
                    lemma_equiv_congr((*r)@, y@, (*l)@, eq, seq![], w);
                    lemma_equiv_congr(
                        cross_of((*l)@, (*r)@),
                        cross_of((*l)@, y@),
                        (*r)@,
                        eq,
                        seq![],
                        w,
                    );
                }
                LPlan::Hash(lk, rk, n, b, l, Box::new(y))
            } else {
                LPlan::Hash(lk, rk, n, b, l, r)
            }
        },
        // No step at the root of a join: it does not commute, and does not
        // reassociate across a LEFT join. A step below keeps the width.
        LPlan::Join(k, on, l, r) => {
            let ghost lo = lower(on);
            if d == Dir::Left {
                let y = step_at(*l, path, i + 1, step, ws);
                proof {
                    lemma_equiv_congr_agg((*l)@, y@, (*r)@, seq![], seq![], k, lo, w);
                }
                LPlan::Join(k, on, Box::new(y), r)
            } else if d == Dir::Right {
                let y = step_at(*r, path, i + 1, step, ws);
                proof {
                    lemma_equiv_congr_agg((*r)@, y@, (*l)@, seq![], seq![], k, lo, w);
                }
                LPlan::Join(k, on, l, Box::new(y))
            } else {
                LPlan::Join(k, on, l, r)
            }
        },
        other => other,
    }
}

/// A plan and the original it means the same as on every snapshot whose
/// tables have the widths `widths`.
pub struct Planned {
    plan: LPlan,
    widths: Vec<usize>,
    orig: Ghost<sp::Plan>,
}

impl Planned {
    pub closed spec fn orig(&self) -> sp::Plan {
        self.orig@
    }

    pub closed spec fn w(&self) -> Map<nat, nat> {
        wmap(self.widths@)
    }

    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        sp::equiv(self.plan@, self.orig@, wmap(self.widths@))
    }

    /// The plan as bound, before any rewrite.
    pub fn new(plan: LPlan, widths: Vec<usize>) -> (r: Planned)
        ensures
            r.orig() == plan@,
            r.w() == wmap(widths@),
    {
        proof {
            lemma_equiv_refl(plan@, wmap(widths@));
        }
        let ghost o = plan@;
        Planned { plan, widths, orig: Ghost(o) }
    }

    /// The plan to run: it means the same as the original.
    pub fn plan(&self) -> (r: &LPlan)
        ensures
            sp::equiv(r@, self.orig(), self.w()),
    {
        proof {
            use_type_invariant(self);
        }
        &self.plan
    }

    pub fn widths(&self) -> (r: &Vec<usize>)
        ensures
            wmap(r@) == self.w(),
    {
        &self.widths
    }

    /// Take `step` at the node `path` picks; a step that does not apply
    /// there changes nothing.
    pub fn apply(self, path: &Vec<Dir>, step: &Step) -> (r: Planned)
        ensures
            r.orig() == self.orig(),
            r.w() == self.w(),
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost (p0, w, o) = (self.plan@, wmap(self.widths@), self.orig@);
        let plan = step_at(self.plan, path, 0, step, &self.widths);
        proof {
            lemma_equiv_sym(p0, plan@, w);
            lemma_equiv_trans(plan@, p0, o, w);
        }
        Planned { plan, widths: self.widths, orig: self.orig }
    }
}

} // verus!
