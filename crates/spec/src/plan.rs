//! The meaning of queries (DESIGN.md, The storage and query cores, Q1 and
//! Q2).
//!
//! * An expression gives a value or fails with a set of errors (`ev`). A
//!   strict operator fails with the errors of all its failing operands, so
//!   the order in which an executor evaluates them does not matter. AND and
//!   OR absorb: FALSE AND (an error) is FALSE.
//! * A predicate (WHERE, ON, HAVING) keeps a row, drops it, or fails
//!   (`holds`). A conjunct that drops the row hides the errors of the
//!   others, so a conjunct can move before the others.
//! * A relation (`Rel`) is a bag of good rows and a set of errors. A good
//!   row is in the result whatever the failing evaluations would give; the
//!   order of `good` means nothing (`same` compares bags).
//! * A plan (`Plan`) has a meaning (`meaning`); a rewrite keeps it
//!   (`equiv`). A query (`Query`) adds ORDER BY, OFFSET and LIMIT, and
//!   `allowed` says which outcomes an executor may return.
// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::keyenc::*;
use crate::value::*;
use vstd::prelude::*;

verus! {

pub type Row = Seq<Val>;

/// An error that evaluation reports.
pub enum Fault {
    Overflow,
    DivByZero,
    TypeMismatch,
    BadColumn,
}

/// The result of an expression on a row: a value, or failure with the
/// errors that its evaluation can report (never empty).
pub enum Ev {
    Val(Val),
    Fail(ISet<Fault>),
}

pub enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

pub enum Expr {
    Col(nat),
    Lit(Val),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    IsNull(Box<Expr>),
    Arith(Arith, Box<Expr>, Box<Expr>),
    Cmp(Cmp, Box<Expr>, Box<Expr>),
    Concat(Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    /// CASE WHEN c THEN t ELSE e END: only the branch taken is evaluated.
    Case(Box<Expr>, Box<Expr>, Box<Expr>),
    /// COALESCE(a, b): `b` is evaluated only when `a` is NULL.
    Coalesce(Box<Expr>, Box<Expr>),
}

pub open spec fn one(f: Fault) -> Ev {
    Ev::Fail(ISet::empty().insert(f))
}

pub open spec fn errs_of(a: Ev) -> ISet<Fault> {
    match a {
        Ev::Fail(s) => s,
        Ev::Val(_) => ISet::empty(),
    }
}

pub open spec fn i64_fits(x: int) -> bool {
    i64::MIN <= x <= i64::MAX
}

pub open spec fn checked(x: int) -> Ev {
    if i64_fits(x) {
        Ev::Val(Val::Int(x as i64))
    } else {
        one(Fault::Overflow)
    }
}

/// Division truncating toward zero. `b` is not 0.
pub open spec fn tdiv(a: int, b: int) -> int {
    let q = (if a < 0 { -a } else { a }) / (if b < 0 { -b } else { b });
    if (a < 0) == (b < 0) {
        q
    } else {
        -q
    }
}

pub open spec fn arith(op: Arith, x: i64, y: i64) -> Ev {
    match op {
        Arith::Add => checked(x + y),
        Arith::Sub => checked(x - y),
        Arith::Mul => checked(x * y),
        Arith::Div => if y == 0 {
            one(Fault::DivByZero)
        } else {
            checked(tdiv(x as int, y as int))
        },
        Arith::Rem => if y == 0 {
            one(Fault::DivByZero)
        } else {
            checked(x - y * tdiv(x as int, y as int))
        },
    }
}

/// A comparison of two non-NULL values of one type.
pub open spec fn compare(op: Cmp, a: Val, b: Val) -> Ev {
    let same_type = match (a, b) {
        (Val::Int(_), Val::Int(_)) | (Val::Text(_), Val::Text(_)) | (Val::Bool(_), Val::Bool(
            _,
        )) => true,
        _ => false,
    };
    if !same_type {
        one(Fault::TypeMismatch)
    } else {
        let lt = val_asc_lt(a, b);
        let gt = val_asc_lt(b, a);
        Ev::Val(
            Val::Bool(
                match op {
                    Cmp::Eq => a == b,
                    Cmp::Ne => a != b,
                    Cmp::Lt => lt,
                    Cmp::Le => !gt,
                    Cmp::Gt => gt,
                    Cmp::Ge => !lt,
                },
            ),
        )
    }
}

/// A strict binary operator: if an operand fails, the union of the errors
/// of the operands that fail; else NULL if an operand is NULL.
pub open spec fn strict(a: Ev, b: Ev, f: spec_fn(Val, Val) -> Ev) -> Ev {
    if a is Fail || b is Fail {
        Ev::Fail(errs_of(a).union(errs_of(b)))
    } else if a->Val_0 is Null || b->Val_0 is Null {
        Ev::Val(Val::Null)
    } else {
        f(a->Val_0, b->Val_0)
    }
}

/// A boolean operand: a value other than a boolean or NULL fails.
pub open spec fn as_bool(a: Ev) -> Ev {
    match a {
        Ev::Val(Val::Int(_)) | Ev::Val(Val::Text(_)) => one(Fault::TypeMismatch),
        _ => a,
    }
}

pub open spec fn is_bool(a: Ev, b: bool) -> bool {
    a == Ev::Val(Val::Bool(b))
}

/// AND: FALSE if either side is FALSE, whether or not the other fails;
/// else the errors of the sides that fail; else three-valued logic.
pub open spec fn and(a: Ev, b: Ev) -> Ev {
    let (a, b) = (as_bool(a), as_bool(b));
    if is_bool(a, false) || is_bool(b, false) {
        Ev::Val(Val::Bool(false))
    } else if a is Fail || b is Fail {
        Ev::Fail(errs_of(a).union(errs_of(b)))
    } else if is_bool(a, true) && is_bool(b, true) {
        Ev::Val(Val::Bool(true))
    } else {
        Ev::Val(Val::Null)
    }
}

/// OR: TRUE if either side is TRUE; else as AND.
pub open spec fn or(a: Ev, b: Ev) -> Ev {
    let (a, b) = (as_bool(a), as_bool(b));
    if is_bool(a, true) || is_bool(b, true) {
        Ev::Val(Val::Bool(true))
    } else if a is Fail || b is Fail {
        Ev::Fail(errs_of(a).union(errs_of(b)))
    } else if is_bool(a, false) && is_bool(b, false) {
        Ev::Val(Val::Bool(false))
    } else {
        Ev::Val(Val::Null)
    }
}

/// The meaning of an expression on a row.
pub open spec fn ev(e: Expr, row: Row) -> Ev
    decreases e,
{
    match e {
        Expr::Col(i) => if i < row.len() {
            Ev::Val(row[i as int])
        } else {
            one(Fault::BadColumn)
        },
        Expr::Lit(v) => Ev::Val(v),
        Expr::Neg(a) => match ev(*a, row) {
            Ev::Val(Val::Null) => Ev::Val(Val::Null),
            Ev::Val(Val::Int(x)) => checked(-(x as int)),
            Ev::Val(_) => one(Fault::TypeMismatch),
            Ev::Fail(s) => Ev::Fail(s),
        },
        Expr::Not(a) => match as_bool(ev(*a, row)) {
            Ev::Val(Val::Bool(x)) => Ev::Val(Val::Bool(!x)),
            r => r,
        },
        Expr::IsNull(a) => match ev(*a, row) {
            Ev::Val(v) => Ev::Val(Val::Bool(v is Null)),
            r => r,
        },
        Expr::Arith(op, a, b) => strict(
            ev(*a, row),
            ev(*b, row),
            |x: Val, y: Val|
                match (x, y) {
                    (Val::Int(x), Val::Int(y)) => arith(op, x, y),
                    _ => one(Fault::TypeMismatch),
                },
        ),
        Expr::Cmp(op, a, b) => strict(ev(*a, row), ev(*b, row), |x: Val, y: Val| compare(op, x, y)),
        Expr::Concat(a, b) => strict(
            ev(*a, row),
            ev(*b, row),
            |x: Val, y: Val|
                match (x, y) {
                    (Val::Text(x), Val::Text(y)) => Ev::Val(Val::Text(x + y)),
                    _ => one(Fault::TypeMismatch),
                },
        ),
        Expr::And(a, b) => and(ev(*a, row), ev(*b, row)),
        Expr::Or(a, b) => or(ev(*a, row), ev(*b, row)),
        Expr::Case(c, t, f) => match as_bool(ev(*c, row)) {
            Ev::Val(Val::Bool(true)) => ev(*t, row),
            Ev::Val(_) => ev(*f, row),
            r => r,
        },
        Expr::Coalesce(a, b) => match ev(*a, row) {
            Ev::Val(Val::Null) => ev(*b, row),
            r => r,
        },
    }
}

/// What a predicate does with a row.
pub enum Out {
    Keep,
    Drop,
    Fail(ISet<Fault>),
}

pub open spec fn out_errs(o: Out) -> ISet<Fault> {
    match o {
        Out::Fail(s) => s,
        _ => ISet::empty(),
    }
}

/// Both: Drop if either drops, whether or not the other fails.
pub open spec fn out_all(a: Out, b: Out) -> Out {
    if a is Drop || b is Drop {
        Out::Drop
    } else if a is Fail || b is Fail {
        Out::Fail(out_errs(a).union(out_errs(b)))
    } else {
        Out::Keep
    }
}

/// Either: Keep if either keeps, whether or not the other fails.
pub open spec fn out_any(a: Out, b: Out) -> Out {
    if a is Keep || b is Keep {
        Out::Keep
    } else if a is Fail || b is Fail {
        Out::Fail(out_errs(a).union(out_errs(b)))
    } else {
        Out::Drop
    }
}

/// Whether `p` is `t` on `row`: TRUE (for `t`) or FALSE (for `!t`). AND,
/// OR and NOT are taken apart, so that FALSE and NULL both drop: a
/// conjunct that drops the row hides the errors of the others. Any other
/// expression is evaluated with `ev`.
pub open spec fn test(p: Expr, row: Row, t: bool) -> Out
    decreases p,
{
    match p {
        Expr::And(a, b) => if t {
            out_all(test(*a, row, t), test(*b, row, t))
        } else {
            out_any(test(*a, row, t), test(*b, row, t))
        },
        Expr::Or(a, b) => if t {
            out_any(test(*a, row, t), test(*b, row, t))
        } else {
            out_all(test(*a, row, t), test(*b, row, t))
        },
        Expr::Not(a) => test(*a, row, !t),
        _ => match as_bool(ev(p, row)) {
            Ev::Val(Val::Bool(x)) => if x == t {
                Out::Keep
            } else {
                Out::Drop
            },
            Ev::Val(_) => Out::Drop,
            Ev::Fail(s) => Out::Fail(s),
        },
    }
}

/// What the predicate `p` of a WHERE, ON or HAVING does with `row`.
pub open spec fn holds(p: Expr, row: Row) -> Out {
    test(p, row, true)
}

/// A relation: the good rows, as a bag, and the errors.
pub struct Rel {
    pub good: Seq<Row>,
    pub errs: ISet<Fault>,
}

/// Two relations are the same: the same bag of good rows, the same errors.
pub open spec fn same(a: Rel, b: Rel) -> bool {
    a.good.to_multiset() == b.good.to_multiset() && a.errs == b.errs
}

/// The union over `rows` of the errors `f` gives for each.
pub open spec fn errs_over(rows: Seq<Row>, f: spec_fn(Row) -> ISet<Fault>) -> ISet<Fault> {
    ISet::new(|x: Fault| exists|i: int| 0 <= i < rows.len() && #[trigger] f(rows[i]).contains(x))
}

pub enum JoinKind {
    Left,
    Semi,
    Anti,
}

pub enum AggFn {
    CountStar,
    Count,
    Sum,
    Min,
    Max,
}

pub struct Agg {
    pub f: AggFn,
    pub arg: Expr,
    pub distinct: bool,
}

/// A logical plan. An inner join is a filter over a cross product; the
/// rewrites turn it into a hash join, choose the order and push the
/// predicate down.
pub enum Plan {
    /// Every row of a table in the snapshot.
    Scan(nat),
    Filter(Expr, Box<Plan>),
    /// The rows where the predicate does not drop: a conjunct that can fail
    /// moves below a join this way, and stays in the filter above it.
    Mark(Expr, Box<Plan>),
    Project(Seq<Expr>, Box<Plan>),
    Cross(Box<Plan>, Box<Plan>),
    /// A LEFT, semi or anti join with its ON predicate.
    Join(JoinKind, Expr, Box<Plan>, Box<Plan>),
    /// GROUP BY the key expressions, then the aggregates. With no key there
    /// is one group, also over no rows.
    Aggregate(Seq<Expr>, Seq<Agg>, Box<Plan>),
    Distinct(Box<Plan>),
}

/// The tables of a snapshot: the rows of each, and the number of columns.
pub struct Db {
    pub rows: Map<nat, Seq<Row>>,
    pub widths: Map<nat, nat>,
}

pub open spec fn db_wf(db: Db) -> bool {
    db.rows.dom() == db.widths.dom() && forall|t: nat, i: int|
        db.rows.contains_key(t) && 0 <= i < db.rows[t].len() ==> (#[trigger] db.rows[t][i]).len()
            == db.widths[t]
}

pub open spec fn table(db: Db, t: nat) -> Seq<Row> {
    if db.rows.contains_key(t) {
        db.rows[t]
    } else {
        seq![]
    }
}

/// The number of columns of a plan's rows, given the number of columns of
/// each table.
pub open spec fn arity(p: Plan, w: Map<nat, nat>) -> nat
    decreases p,
{
    match p {
        Plan::Scan(t) => if w.contains_key(t) {
            w[t]
        } else {
            0
        },
        Plan::Filter(_, q) | Plan::Mark(_, q) | Plan::Distinct(q) => arity(*q, w),
        Plan::Project(es, _) => es.len(),
        Plan::Cross(l, r) => arity(*l, w) + arity(*r, w),
        Plan::Join(k, _, l, r) => match k {
            JoinKind::Left => arity(*l, w) + arity(*r, w),
            _ => arity(*l, w),
        },
        Plan::Aggregate(keys, aggs, _) => keys.len() + aggs.len(),
    }
}

/// The rows `p` keeps.
pub open spec fn keeps(p: Expr) -> spec_fn(Row) -> bool {
    |row: Row| holds(p, row) is Keep
}

/// The rows `p` does not drop.
pub open spec fn passes(p: Expr) -> spec_fn(Row) -> bool {
    |row: Row| !(holds(p, row) is Drop)
}

/// The errors of `p` on a row.
pub open spec fn fails(p: Expr) -> spec_fn(Row) -> ISet<Fault> {
    |row: Row| out_errs(holds(p, row))
}

pub open spec fn filter(p: Expr, r: Rel) -> Rel {
    Rel { good: r.good.filter(keeps(p)), errs: r.errs.union(errs_over(r.good, fails(p))) }
}

pub open spec fn mark(p: Expr, r: Rel) -> Rel {
    Rel { good: r.good.filter(passes(p)), errs: r.errs }
}

pub open spec fn evs(es: Seq<Expr>, row: Row) -> Seq<Ev> {
    es.map_values(|e: Expr| ev(e, row))
}

pub open spec fn evs_ok(v: Seq<Ev>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] is Val
}

pub open spec fn evs_vals(v: Seq<Ev>) -> Row {
    v.map_values(|x: Ev| x->Val_0)
}

pub open spec fn evs_errs(v: Seq<Ev>) -> ISet<Fault> {
    ISet::new(|x: Fault| exists|i: int| 0 <= i < v.len() && errs_of(#[trigger] v[i]).contains(x))
}

/// The rows on which each of `es` gives a value.
pub open spec fn proj_ok(es: Seq<Expr>) -> spec_fn(Row) -> bool {
    |row: Row| evs_ok(evs(es, row))
}

/// The values of `es` on a row.
pub open spec fn proj_row(es: Seq<Expr>) -> spec_fn(Row) -> Row {
    |row: Row| evs_vals(evs(es, row))
}

/// The errors of `es` on a row.
pub open spec fn proj_errs(es: Seq<Expr>) -> spec_fn(Row) -> ISet<Fault> {
    |row: Row| evs_errs(evs(es, row))
}

pub open spec fn project(es: Seq<Expr>, r: Rel) -> Rel {
    Rel {
        good: r.good.filter(proj_ok(es)).map_values(proj_row(es)),
        errs: r.errs.union(errs_over(r.good, proj_errs(es))),
    }
}

/// The row `a`, then a row.
pub open spec fn after(a: Row) -> spec_fn(Row) -> Row {
    |b: Row| a + b
}

/// A row, then each of `r`.
pub open spec fn pairs(r: Seq<Row>) -> spec_fn(Row) -> Seq<Row> {
    |a: Row| r.map_values(after(a))
}

pub open spec fn cross(l: Rel, r: Rel) -> Rel {
    Rel { good: l.good.flat_map(pairs(r.good)), errs: l.errs.union(r.errs) }
}

pub open spec fn nulls(n: nat) -> Row {
    Seq::new(n, |i: int| Val::Null)
}

/// The rows a LEFT, semi or anti join gives for the left row `a`. A row
/// that depends on a failing evaluation is not good: a padded or anti row
/// when an ON evaluation or the right input fails.
pub open spec fn join_rows(k: JoinKind, on: Expr, a: Row, r: Rel, width: nat) -> Seq<Row> {
    let matched = r.good.filter(|b: Row| holds(on, a + b) is Keep);
    let unsure = !r.errs.is_empty() || exists|i: int|
        0 <= i < r.good.len() && #[trigger] holds(on, a + r.good[i]) is Fail;
    match k {
        JoinKind::Left => if matched.len() > 0 {
            matched.map_values(|b: Row| a + b)
        } else if unsure {
            seq![]
        } else {
            seq![a + nulls(width)]
        },
        JoinKind::Semi => if matched.len() > 0 {
            seq![a]
        } else {
            seq![]
        },
        JoinKind::Anti => if matched.len() == 0 && !unsure {
            seq![a]
        } else {
            seq![]
        },
    }
}

pub open spec fn join(k: JoinKind, on: Expr, l: Rel, r: Rel, width: nat) -> Rel {
    Rel {
        good: l.good.flat_map(|a: Row| join_rows(k, on, a, r, width)),
        errs: l.errs.union(r.errs).union(
            errs_over(l.good, |a: Row| errs_over(r.good, |b: Row| out_errs(holds(on, a + b)))),
        ),
    }
}

/// The first occurrence of each element, in order.
pub open spec fn dedup<A>(s: Seq<A>) -> Seq<A>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else {
        let d = dedup(s.drop_last());
        if d.contains(s.last()) {
            d
        } else {
            d.push(s.last())
        }
    }
}

pub open spec fn distinct(r: Rel) -> Rel {
    Rel { good: dedup(r.good), errs: r.errs }
}

pub open spec fn non_null(vs: Seq<Val>) -> Seq<Val> {
    vs.filter(|v: Val| !(v is Null))
}

pub open spec fn sum_ints(vs: Seq<Val>) -> Option<int>
    decreases vs.len(),
{
    if vs.len() == 0 {
        Some(0)
    } else {
        match (vs.last(), sum_ints(vs.drop_last())) {
            (Val::Int(x), Some(s)) => Some(s + x),
            _ => None,
        }
    }
}

/// The least (`max` false) or greatest value of a non-empty sequence.
pub open spec fn extreme(vs: Seq<Val>, max: bool) -> Val
    decreases vs.len(),
{
    if vs.len() <= 1 {
        vs[0]
    } else {
        let m = extreme(vs.drop_last(), max);
        let v = vs.last();
        if (max && val_asc_lt(m, v)) || (!max && val_asc_lt(v, m)) {
            v
        } else {
            m
        }
    }
}

/// An aggregate over the rows of one group. SUM is exact; only its result
/// must fit.
pub open spec fn agg_ev(ag: Agg, rows: Seq<Row>) -> Ev {
    let vs0 = non_null(rows.map_values(|row: Row| ev(ag.arg, row)->Val_0));
    let vs = if ag.distinct {
        dedup(vs0)
    } else {
        vs0
    };
    match ag.f {
        AggFn::CountStar => checked(rows.len() as int),
        AggFn::Count => checked(vs.len() as int),
        AggFn::Sum => if vs.len() == 0 {
            Ev::Val(Val::Null)
        } else {
            match sum_ints(vs) {
                Some(s) => checked(s),
                None => one(Fault::TypeMismatch),
            }
        },
        AggFn::Min => if vs.len() == 0 {
            Ev::Val(Val::Null)
        } else {
            Ev::Val(extreme(vs, false))
        },
        AggFn::Max => if vs.len() == 0 {
            Ev::Val(Val::Null)
        } else {
            Ev::Val(extreme(vs, true))
        },
    }
}

/// The errors of the argument of `ag` on `row`: those of its evaluation,
/// and for SUM a value that is neither NULL nor an integer. COUNT(*) reads
/// no argument.
pub open spec fn agg_errs(ag: Agg, row: Row) -> ISet<Fault> {
    if ag.f is CountStar {
        ISet::empty()
    } else {
        match ev(ag.arg, row) {
            Ev::Fail(s) => s,
            Ev::Val(v) => if ag.f is Sum && !(v is Null) && !(v is Int) {
                ISet::empty().insert(Fault::TypeMismatch)
            } else {
                ISet::empty()
            },
        }
    }
}

/// The errors of the arguments of `aggs` on `row`.
pub open spec fn arg_errs(aggs: Seq<Agg>, row: Row) -> ISet<Fault> {
    ISet::new(
        |x: Fault| exists|j: int| 0 <= j < aggs.len() && #[trigger] agg_errs(aggs[j], row).contains(x),
    )
}

/// The group keys: each distinct key, in order of first occurrence; one
/// empty key when there is no key expression.
pub open spec fn group_keys(keys: Seq<Expr>, rows: Seq<Row>) -> Seq<Row> {
    if keys.len() == 0 {
        seq![seq![]]
    } else {
        dedup(rows.map_values(|row: Row| evs_vals(evs(keys, row))))
    }
}

pub open spec fn group_of(keys: Seq<Expr>, rows: Seq<Row>, k: Row) -> Seq<Row> {
    rows.filter(|row: Row| evs_vals(evs(keys, row)) == k)
}

pub open spec fn group_evs(keys: Seq<Expr>, aggs: Seq<Agg>, rows: Seq<Row>, k: Row) -> Seq<Ev> {
    aggs.map_values(|ag: Agg| agg_ev(ag, group_of(keys, rows, k)))
}

/// Aggregation reads every row, so any error makes it fail: no row is
/// good then.
pub open spec fn aggregate(keys: Seq<Expr>, aggs: Seq<Agg>, r: Rel) -> Rel {
    let in_errs = r.errs.union(
        errs_over(r.good, |row: Row| evs_errs(evs(keys, row)).union(arg_errs(aggs, row))),
    );
    let groups = group_keys(keys, r.good);
    let errs = in_errs.union(
        if in_errs.is_empty() {
            errs_over(groups, |k: Row| evs_errs(group_evs(keys, aggs, r.good, k)))
        } else {
            ISet::empty()
        },
    );
    Rel {
        good: if errs.is_empty() {
            groups.map_values(|k: Row| k + evs_vals(group_evs(keys, aggs, r.good, k)))
        } else {
            seq![]
        },
        errs,
    }
}

/// The meaning of a plan over a snapshot.
pub open spec fn meaning(p: Plan, db: Db) -> Rel
    decreases p,
{
    match p {
        Plan::Scan(t) => Rel { good: table(db, t), errs: ISet::empty() },
        Plan::Filter(e, q) => filter(e, meaning(*q, db)),
        Plan::Mark(e, q) => mark(e, meaning(*q, db)),
        Plan::Project(es, q) => project(es, meaning(*q, db)),
        Plan::Cross(l, r) => cross(meaning(*l, db), meaning(*r, db)),
        Plan::Join(k, on, l, r) => join(k, on, meaning(*l, db), meaning(*r, db), arity(*r, db.widths)),
        Plan::Aggregate(keys, aggs, q) => aggregate(keys, aggs, meaning(*q, db)),
        Plan::Distinct(q) => distinct(meaning(*q, db)),
    }
}

/// The obligation of a rewrite of `p` into `q`: the same meaning on every
/// snapshot whose tables have the widths `w`. A rewrite names columns by
/// position, and the positions of a cross product's right side depend on
/// the width of its left side, so a rewrite holds for one schema.
pub open spec fn equiv(p: Plan, q: Plan, w: Map<nat, nat>) -> bool {
    forall|db: Db| db_wf(db) && db.widths == w ==> #[trigger] same(meaning(p, db), meaning(q, db))
}

/// One ORDER BY key: a column of the body's rows.
pub struct SortKey {
    pub col: nat,
    pub desc: bool,
    pub nulls_first: bool,
}

pub open spec fn sort_lt1(k: SortKey, a: Val, b: Val) -> bool {
    if a is Null && b is Null {
        false
    } else if a is Null {
        k.nulls_first
    } else if b is Null {
        !k.nulls_first
    } else if k.desc {
        val_asc_lt(b, a)
    } else {
        val_asc_lt(a, b)
    }
}

pub open spec fn col_of(row: Row, i: nat) -> Val {
    if i < row.len() {
        row[i as int]
    } else {
        Val::Null
    }
}

/// `a` comes before `b`: the first key on which they differ decides.
pub open spec fn sort_lt(keys: Seq<SortKey>, a: Row, b: Row) -> bool
    decreases keys.len(),
{
    if keys.len() == 0 {
        false
    } else {
        let k = keys[0];
        let (x, y) = (col_of(a, k.col), col_of(b, k.col));
        if sort_lt1(k, x, y) {
            true
        } else if sort_lt1(k, y, x) {
            false
        } else {
            sort_lt(keys.drop_first(), a, b)
        }
    }
}

pub open spec fn sorted(keys: Seq<SortKey>, s: Seq<Row>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> !sort_lt(keys, #[trigger] s[j], #[trigger] s[i])
}

/// A query: a plan, then ORDER BY, OFFSET and LIMIT, then the first
/// `width` columns of each row (ORDER BY may use more).
pub struct Query {
    pub body: Plan,
    pub order: Seq<SortKey>,
    pub offset: nat,
    pub limit: Option<nat>,
    pub width: nat,
}

/// The error a query returns.
pub enum QueryError {
    Fault(Fault),
    OutOfMemory,
    Io,
    Corrupt,
}

/// The number of rows a query returns from `n` good rows.
pub open spec fn wanted(q: Query, n: nat) -> nat {
    let after = if n > q.offset {
        (n - q.offset) as nat
    } else {
        0
    };
    match q.limit {
        Some(k) => if k < after {
            k
        } else {
            after
        },
        None => after,
    }
}

pub open spec fn trunc(rows: Seq<Row>, width: nat) -> Seq<Row> {
    rows.map_values(|row: Row| row.take(width as int))
}

/// The outcomes an executor may return for `q` on `db`:
///
/// * an error of the meaning, or a resource error;
/// * with ORDER BY, and only if no evaluation fails: the good rows sorted
///   (ties in any order), from OFFSET, at most LIMIT;
/// * without ORDER BY: any `wanted` good rows. If an evaluation fails,
///   only when LIMIT is reached anyway: an executor that stops at the
///   limit need not have evaluated the failing rows.
pub open spec fn allowed(q: Query, db: Db, out: Result<Seq<Row>, QueryError>) -> bool {
    let r = meaning(q.body, db);
    match out {
        Err(QueryError::Fault(f)) => r.errs.contains(f),
        Err(_) => true,
        Ok(rows) => if q.order.len() > 0 {
            r.errs.is_empty() && exists|p: Seq<Row>|
                p.to_multiset() == r.good.to_multiset() && sorted(q.order, p) && rows == trunc(
                    #[trigger] p.skip(q.offset as int).take(wanted(q, r.good.len()) as int),
                    q.width,
                )
        } else {
            (r.errs.is_empty() || (q.limit is Some && r.good.len() >= q.offset + q.limit->0))
                && exists|p: Seq<Row>|
                #![trigger p.to_multiset()]
                p.to_multiset().subset_of(r.good.to_multiset()) && p.len() == wanted(
                    q,
                    r.good.len(),
                ) && rows == trunc(p, q.width)
        },
    }
}

} // verus!
