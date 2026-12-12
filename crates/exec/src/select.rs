use crate::expr::*;
use crate::vector::*;
use clank_spec::*;
use clank_store::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

/// Filter + project + limit over one table scan.
pub struct SelectPlan {
    pub pred: Option<Expr>,
    pub proj: Vec<Expr>,
    pub limit: Option<u64>,
}

/// Whether a value is `t` (TRUE for `t`, FALSE for `!t`): NULL is neither,
/// and a value that is not a boolean is a type error.
pub open spec fn truth(r: Result<Val, EvalError>, t: bool) -> Result<bool, EvalError> {
    match r {
        Ok(Val::Bool(b)) => Ok(b == t),
        Ok(Val::Null) => Ok(false),
        Ok(_) => Err(EvalError::TypeMismatch),
        Err(e) => Err(e),
    }
}

/// Two tests, where `d` decides: `d` if either test gives `d`, whether or
/// not the other fails; else the first error; else the second test. With
/// `d` false it is "both" (the spec's `out_all`), with `d` true "either"
/// (`out_any`).
pub open spec fn decide(d: bool, x: Result<bool, EvalError>, y: Result<bool, EvalError>) -> Result<
    bool,
    EvalError,
> {
    match x {
        Ok(v) => if v == d {
            Ok(d)
        } else {
            y
        },
        Err(e) => match y {
            Ok(w) => if w == d {
                Ok(d)
            } else {
                Err(e)
            },
            Err(_) => Err(e),
        },
    }
}

/// Whether `p` is `t` on `row` (the spec's `test`): AND, OR and NOT are
/// taken apart, so that FALSE and NULL both drop and a conjunct that drops
/// the row hides the errors of the others. Any other expression is
/// evaluated (`truth` of `eval`).
pub open spec fn ptest(p: Expr, row: Seq<Val>, t: bool) -> Result<bool, EvalError>
    decreases p,
{
    match p {
        Expr::Binary(op, a, b) => if op == BinOp::And || op == BinOp::Or {
            decide((op == BinOp::And) != t, ptest(*a, row, t), ptest(*b, row, t))
        } else {
            truth(eval(p, row), t)
        },
        Expr::Unary(op, a) => if op == UnOp::Not {
            ptest(*a, row, !t)
        } else {
            truth(eval(p, row), t)
        },
        _ => truth(eval(p, row), t),
    }
}

/// WHERE semantics: only TRUE keeps a row (`ptest`).
pub open spec fn pred_holds(pred: Option<Expr>, row: Seq<Val>) -> Result<bool, EvalError> {
    match pred {
        None => Ok(true),
        Some(p) => ptest(p, row, true),
    }
}

/// Where the evaluation gives a boolean or NULL, the test reads it.
pub proof fn lemma_ptest_eval(e: Expr, row: Seq<Val>, t: bool)
    requires
        eval(e, row) matches Ok(v) && (v is Bool || v is Null),
    ensures
        ptest(e, row, t) == truth(eval(e, row), t),
    decreases e,
{
    match e {
        Expr::Binary(op, a, b) => {
            if op == BinOp::And || op == BinOp::Or {
                if eval(*a, row) matches Ok(v) && (v is Bool || v is Null) {
                    lemma_ptest_eval(*a, row, t);
                }
                if eval(*b, row) matches Ok(v) && (v is Bool || v is Null) {
                    lemma_ptest_eval(*b, row, t);
                }
            }
        },
        Expr::Unary(op, a) => {
            if op == UnOp::Not {
                lemma_ptest_eval(*a, row, !t);
            }
        },
        _ => {},
    }
}

/// A test that passes is an evaluation to `t`.
pub proof fn lemma_ptest_true(e: Expr, row: Seq<Val>, t: bool)
    requires
        ptest(e, row, t) == Ok::<bool, EvalError>(true),
    ensures
        eval(e, row) == Ok::<Val, EvalError>(Val::Bool(t)),
    decreases e,
{
    match e {
        Expr::Binary(op, a, b) => {
            if op == BinOp::And || op == BinOp::Or {
                if ptest(*a, row, t) == Ok::<bool, EvalError>(true) {
                    lemma_ptest_true(*a, row, t);
                }
                if ptest(*b, row, t) == Ok::<bool, EvalError>(true) {
                    lemma_ptest_true(*b, row, t);
                }
            }
        },
        Expr::Unary(op, a) => {
            if op == UnOp::Not {
                lemma_ptest_true(*a, row, !t);
            }
        },
        _ => {},
    }
}

/// Evaluate a projection list left to right; first error wins.
pub open spec fn eval_list(es: Seq<Expr>, row: Seq<Val>) -> Result<Seq<Val>, EvalError>
    decreases es.len(),
{
    if es.len() == 0 {
        Ok(Seq::empty())
    } else {
        match eval_list(es.drop_last(), row) {
            Err(e) => Err(e),
            Ok(vs) => match eval(es.last(), row) {
                Err(e) => Err(e),
                Ok(v) => Ok(vs.push(v)),
            },
        }
    }
}

/// THE semantics of a single-table SELECT: a left-to-right fold over the
/// scanned rows that stops once `limit` rows have been produced; the first
/// error encountered (in row order) is the result.
pub open spec fn select_spec(
    rows: Seq<Entry>,
    pred: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
) -> Result<Seq<Seq<Val>>, EvalError>
    decreases rows.len(),
{
    if rows.len() == 0 || limit == Some(0nat) {
        Ok(Seq::empty())
    } else {
        match pred_holds(pred, rows[0].1) {
            Err(e) => Err(e),
            Ok(false) => select_spec(rows.drop_first(), pred, proj, limit),
            Ok(true) => match eval_list(proj, rows[0].1) {
                Err(e) => Err(e),
                Ok(out) => match select_spec(
                    rows.drop_first(),
                    pred,
                    proj,
                    match limit {
                        Some(n) => Some((n - 1) as nat),
                        None => None,
                    },
                ) {
                    Err(e) => Err(e),
                    Ok(rest) => Ok(seq![out] + rest),
                },
            },
        }
    }
}

pub open spec fn limit_view(l: Option<u64>) -> Option<nat> {
    match l {
        Some(n) => Some(n as nat),
        None => None,
    }
}

/// An executor's result `r` against the spec's `s`: equal, or the memory
/// budget refused an allocation (the spec never fails that way).
pub open spec fn or_oom<T>(r: Result<T, EvalError>, s: Result<T, EvalError>) -> bool {
    r == s || r == Err::<T, EvalError>(EvalError::OutOfMemory)
}

pub open spec fn rows_view<A: Allocator>(r: Result<Vec<Vec<Value>, A>, EvalError>) -> Result<
    Seq<Seq<Val>>,
    EvalError,
> {
    match r {
        Ok(v) => Ok(v.deep_view()),
        Err(e) => Err(e),
    }
}

// ===================================================================
// Row access straight from columnar leaves
// ===================================================================

/// Row `i` of column `c`, borrowing text from the column's byte heap.
#[inline(never)]
pub fn column_ref<'a>(c: &'a Column, i: usize) -> (v: ValRef<'a>)
    requires
        c.wf(),
        i < c.spec_len(),
    ensures
        v@ == c.val(i as int),
{
    column_lane(c, i)
}

// In a vector loop the compiler can read an integer column directly
// into an accumulator. Keep the scalar row reader out of line above
// to avoid expanding the same match through expression evaluators.
#[inline(always)]
pub(crate) fn column_lane<'a>(c: &'a Column, i: usize) -> (v: ValRef<'a>)
    requires
        c.wf(),
        i < c.spec_len(),
    ensures
        v@ == c.val(i as int),
{
    match c {
        Column::Int { vals, valid } => {
            if valid[i] {
                ValRef::Int(vals[i])
            } else {
                ValRef::Null
            }
        },
        Column::Text { offsets, data, valid } => {
            if valid[i] {
                assert(offsets[i as int] <= offsets[i + 1]);
                assert(offsets[i + 1] <= offsets[valid.len() as int]);
                let s = offsets[i];
                let e = offsets[i + 1];
                ValRef::Bytes(vstd::slice::slice_subrange(data.as_slice(), s, e))
            } else {
                ValRef::Null
            }
        },
    }
}

/// Row `i` of a leaf, read column by column without materializing it.
pub struct LeafRow<'a> {
    pub leaf: &'a Leaf,
    pub i: usize,
}

pub(crate) proof fn lemma_leaf_row_len(l: &Leaf, i: int)
    requires
        0 <= i < l.entries().len(),
    ensures
        l.entries()[i].1.len() == l.schema().len(),
{
    l.lemma_wf();
    assert(row_fits(l.entries()[i].1, l.schema()));
}

impl<'a> RowView for LeafRow<'a> {
    open spec fn wf(&self) -> bool {
        self.i < self.leaf.entries().len()
    }

    open spec fn row(&self) -> Seq<Val> {
        self.leaf.entries()[self.i as int].1
    }

    fn ncols(&self) -> (n: usize) {
        proof {
            lemma_leaf_row_len(self.leaf, self.i as int);
        }
        self.leaf.ncols()
    }

    fn col(&self, c: usize) -> (v: ValRef<'_>) {
        proof {
            lemma_leaf_row_len(self.leaf, self.i as int);
        }
        let column = self.leaf.column(c);
        column_ref(column, self.i)
    }
}

// ===================================================================
// WHERE and the projection list over a RowView
// ===================================================================

/// `truth` of `eval`.
fn truth_in<R: RowView>(p: &Expr, r: &R, t: bool) -> (res: Result<bool, EvalError>)
    requires
        r.wf(),
    ensures
        res == truth(eval(*p, r.row()), t),
{
    match eval_in(p, r) {
        Ok(ValRef::Bool(b)) => Ok(b == t),
        Ok(ValRef::Null) => Ok(false),
        Ok(_) => Err(EvalError::TypeMismatch),
        Err(e) => Err(e),
    }
}

/// `ptest`: evaluates the right side of AND or OR only when the left side
/// does not decide. Out of line, as `eval_in` is, which its callers' loops
/// need to stay as they are.
#[inline(never)]
pub fn test_in<R: RowView>(p: &Expr, r: &R, t: bool) -> (res: Result<bool, EvalError>)
    requires
        r.wf(),
    ensures
        res == ptest(*p, r.row(), t),
    decreases p,
{
    match p {
        Expr::Binary(op, a, b) => {
            let d = match op {
                BinOp::And => !t,
                BinOp::Or => t,
                _ => return truth_in(p, r, t),
            };
            match test_in(a, r, t) {
                Ok(v) => if v == d {
                    Ok(d)
                } else {
                    test_in(b, r, t)
                },
                Err(e) => match test_in(b, r, t) {
                    Ok(w) => if w == d {
                        Ok(d)
                    } else {
                        Err(e)
                    },
                    Err(_) => Err(e),
                },
            }
        },
        Expr::Unary(op, a) => match op {
            UnOp::Not => test_in(a, r, !t),
            _ => truth_in(p, r, t),
        },
        _ => truth_in(p, r, t),
    }
}

pub fn pred_exec<R: RowView>(pred: &Option<Expr>, r: &R) -> (res: Result<bool, EvalError>)
    requires
        r.wf(),
    ensures
        res == pred_holds(*pred, r.row()),
{
    match pred {
        None => Ok(true),
        Some(p) => test_in(p, r, true),
    }
}

pub proof fn lemma_eval_list_err_extends(es: Seq<Expr>, k: int, row: Seq<Val>)
    requires
        0 <= k <= es.len(),
        eval_list(es.take(k), row) is Err,
    ensures
        eval_list(es, row) == eval_list(es.take(k), row),
    decreases es.len() - k,
{
    if k == es.len() {
        assert(es.take(k) =~= es);
    } else {
        assert(es.drop_last().take(k) =~= es.take(k));
        lemma_eval_list_err_extends(es.drop_last(), k, row);
    }
}

pub open spec fn row_result_view(r: Result<Vec<Value>, EvalError>) -> Result<Seq<Val>, EvalError> {
    match r {
        Ok(v) => Ok(v.deep_view()),
        Err(e) => Err(e),
    }
}

/// Evaluate one projected row into reusable callback storage. Plain
/// columns borrow text from the pinned leaf. Expressions can create
/// temporary strings, so detach their bytes from the temporary RowView.
pub fn project_refs<'a, A: Allocator>(
    leaf: &'a Leaf,
    row: usize,
    es: &Vec<Expr>,
    out: &mut Vec<ValRef<'a>, A>,
) -> (res: Result<(), EvalError>)
    requires row < leaf.entries().len(),
    ensures
        res is Ok ==> eval_list(es@, leaf.entries()[row as int].1)
            == Ok::<Seq<Val>,EvalError>(final(out)@.map_values(|v: ValRef<'a>| v@)),
        res matches Err(e) ==> e == EvalError::OutOfMemory
            || eval_list(es@, leaf.entries()[row as int].1) == Err::<Seq<Val>,EvalError>(e),
{
    let r = LeafRow { leaf, i: row };
    proof { lemma_leaf_row_len(leaf, row as int); }
    out.clear();
    if out.try_reserve_exact(es.len()).is_err() { return Err(EvalError::OutOfMemory); }
    let mut k: usize = 0;
    assert(es@.take(0) =~= Seq::<Expr>::empty());
    assert(out@.map_values(|v: ValRef<'a>| v@) =~= Seq::<Val>::empty());
    while k < es.len()
        invariant
            k <= es@.len(),
            row < leaf.entries().len(),
            r == (LeafRow { leaf, i:row }),
            r.wf(),
            r.row().len() == leaf.schema().len(),
            eval_list(es@.take(k as int), r.row())
                == Ok::<Seq<Val>, EvalError>(out@.map_values(|v: ValRef<'a>| v@)),
        decreases es.len() - k,
    {
        assert(es@.take(k + 1).drop_last() =~= es@.take(k as int));
        assert(es@.take(k + 1).last() == es@[k as int]);
        let cell = match &es[k] {
            Expr::Col(i) if *i < leaf.ncols() => Ok(column_lane(leaf.column(*i),row)),
            e => match eval_in(e, &r) {
                Ok(v) => Ok(match to_value(v) {
                    Value::Int(i) => ValRef::Int(i),
                    Value::Null => ValRef::Null,
                    Value::Bool(b) => ValRef::Bool(b),
                    Value::Text(t) => ValRef::Owned(t),
                }),
                Err(e) => Err(e),
            },
        };
        match cell {
            Ok(v) => {
                let ghost prev = out@.map_values(|x: ValRef<'a>| x@);
                out.push(v);
                assert(out@.map_values(|x: ValRef<'a>| x@) =~= prev.push(v@));
            },
            Err(x) => {
                proof { lemma_eval_list_err_extends(es@, k + 1, r.row()); }
                return Err(x);
            },
        }
        k += 1;
    }
    assert(es@.take(k as int) =~= es@);
    Ok(())
}

/// A column may affect a scalar, including whether the scalar raises an
/// error. Conservatively include both operands even under short-circuiting.
pub open spec fn mentions(e: Expr, col: int) -> bool
    decreases e,
{
    match e {
        Expr::Col(i) => i == col,
        Expr::Lit(_) => false,
        Expr::Unary(_, a) => mentions(*a, col),
        Expr::Binary(_, a, b) => mentions(*a, col) || mentions(*b, col),
    }
}

/// Accumulate dependencies without changing any column ordinals.
pub fn mark_live(e: &Expr, live: &mut [bool])
    ensures
        final(live)@.len() == old(live)@.len(),
        forall|i: int| 0 <= i < old(live)@.len() ==>
            #[trigger] final(live)@[i] == (old(live)@[i] || mentions(*e, i)),
    decreases e,
{
    match e {
        Expr::Col(i) => if *i < live.len() { live[*i] = true; },
        Expr::Lit(_) => {},
        Expr::Unary(_, a) => mark_live(a, live),
        Expr::Binary(_, a, b) => {
            mark_live(a, live);
            mark_live(b, live);
        },
    }
}

/// Keep positional references valid, including hidden projection slots.
pub open spec fn masked(row: Seq<Val>, live: Seq<bool>) -> Seq<Val> {
    Seq::new(row.len(), |i: int| if live[i] { row[i] } else { Val::Null })
}

/// The selected cells in separate join inputs have the same ordinals
/// after concatenation. Null extension of an unmatched side is unchanged.
pub proof fn lemma_mask_append(a: Seq<Val>, b: Seq<Val>, x: Seq<bool>, y: Seq<bool>)
    requires a.len() == x.len(), b.len() == y.len(),
    ensures
        masked(a + b, x + y) == masked(a, x) + masked(b, y),
        (forall|i: int| 0 <= i < b.len() ==> #[trigger] b[i] == Val::Null) ==> masked(b, y) == b,
{
    assert(masked(a + b, x + y) =~= masked(a, x) + masked(b, y));
    if forall|i: int| 0 <= i < b.len() ==> #[trigger] b[i] == Val::Null {
        assert(masked(b, y) =~= b);
    }
}

/// Retaining an expression's dependencies preserves both its value and
/// every failure, including the first error under SQL's boolean operators.
pub proof fn lemma_mask_eval(e: Expr, row: Seq<Val>, live: Seq<bool>, t: bool)
    requires
        row.len() == live.len(),
        forall|i: int| 0 <= i < live.len() && mentions(e, i) ==> #[trigger] live[i],
    ensures
        eval(e, row) == eval(e, masked(row, live)),
        ptest(e, row, t) == ptest(e, masked(row, live), t),
    decreases e,
{
    match e {
        Expr::Col(i) => if i < live.len() { assert(live[i as int]); },
        Expr::Lit(_) => {},
        Expr::Unary(_, a) => lemma_mask_eval(*a, row, live, !t),
        Expr::Binary(_, a, b) => {
            lemma_mask_eval(*a, row, live, t);
            lemma_mask_eval(*b, row, live, t);
        },
    }
}

/// Build a scan projection with no copies of unobserved values.
pub fn join_projection(live: &[bool]) -> (r: Result<Vec<Expr>, EvalError>)
    ensures
        r matches Err(e) ==> e == EvalError::OutOfMemory,
        r matches Ok(es) ==> forall|row: Seq<Val>| row.len() == live@.len() ==>
            #[trigger] eval_list(es@, row) == Ok::<Seq<Val>,EvalError>(masked(row, live@)),
{
    let mut es: Vec<Expr> = Vec::new();
    if es.try_reserve_exact(live.len()).is_err() { return Err(EvalError::OutOfMemory); }
    let mut i = 0usize;
    proof {
        assert forall|row: Seq<Val>| row.len() == live@.len() implies
            #[trigger] eval_list(es@, row) == Ok::<Seq<Val>, EvalError>(masked(row, live@).take(0)) by {
            assert(masked(row, live@).take(0) =~= Seq::<Val>::empty());
        }
    }
    while i < live.len()
        invariant
            i <= live@.len(),
            es@.len() == i,
            forall|row: Seq<Val>| row.len() == live@.len() ==>
                #[trigger] eval_list(es@, row) == Ok::<Seq<Val>, EvalError>(masked(row, live@).take(i as int)),
        decreases live.len() - i,
    {
        let ghost prev = es@;
        let item = if live[i] { Expr::Col(i) } else { Expr::Lit(Value::Null) };
        es.push(item);
        proof {
            assert(es@.drop_last() =~= prev);
            assert forall|row: Seq<Val>| row.len() == live@.len() implies
                #[trigger] eval_list(es@, row) == Ok::<Seq<Val>, EvalError>(masked(row, live@).take(i + 1)) by {
                assert(eval_list(prev, row) == Ok::<Seq<Val>, EvalError>(masked(row, live@).take(i as int)));
                let m = masked(row, live@);
                assert(m.take(i + 1) =~= m.take(i as int).push(m[i as int]));
                assert(es@.last() == item);
            }
        }
        i += 1;
    }
    proof {
        assert forall|row: Seq<Val>| row.len() == live@.len() implies
            #[trigger] eval_list(es@, row) == Ok::<Seq<Val>,EvalError>(masked(row, live@)) by {
            assert(masked(row, live@).take(i as int) =~= masked(row, live@));
        }
    }
    Ok(es)
}

/// Evaluate the projection list, left to right, materializing the output row.
pub fn eval_list_exec<R: RowView>(es: &Vec<Expr>, r: &R) -> (res: Result<Vec<Value>, EvalError>)
    requires
        r.wf(),
    ensures
        or_oom(row_result_view(res), eval_list(es@, r.row())),
{
    let mut out: Vec<Value> = Vec::new();
    if out.try_reserve_exact(es.len()).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut k: usize = 0;
    assert(es@.take(0) =~= Seq::<Expr>::empty());
    assert(out.deep_view() =~= Seq::<Val>::empty());
    while k < es.len()
        invariant
            k <= es@.len(),
            r.wf(),
            eval_list(es@.take(k as int), r.row()) == Ok::<Seq<Val>, EvalError>(out.deep_view()),
        decreases es.len() - k,
    {
        assert(es@.take(k + 1).drop_last() =~= es@.take(k as int));
        assert(es@.take(k + 1).last() == es@[k as int]);
        // Plain column projections need neither recursive expression
        // dispatch nor an intermediate owned value. Keep bad references
        // on the evaluator path so it supplies the same error.
        let cell = match &es[k] {
            Expr::Col(i) if *i < r.ncols() => Ok(r.col(*i)),
            e => eval_in(e, r),
        };
        match cell {
            Ok(v) => {
                let ghost old_out = out.deep_view();
                if try_push(&mut out, to_value(v)).is_err() {
                    return Err(EvalError::OutOfMemory);
                }
                assert(out.deep_view() =~= old_out.push(v@));
            },
            Err(x) => {
                proof {
                    lemma_eval_list_err_extends(es@, k + 1, r.row());
                }
                return Err(x);
            },
        }
        k += 1;
    }
    assert(es@.take(k as int) =~= es@);
    Ok(out)
}

// ===================================================================
// The scan
// ===================================================================

/// The result of the whole SELECT, given the rows already produced (`out`),
/// the rows still to scan (`rest`) and the remaining limit.
pub open spec fn select_cont(
    out: Seq<Seq<Val>>,
    rest: Seq<Entry>,
    pred: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
) -> Result<Seq<Seq<Val>>, EvalError> {
    match select_spec(rest, pred, proj, limit) {
        Err(e) => Err(e),
        Ok(r) => Ok(out + r),
    }
}

pub open spec fn dec_limit(limit: Option<nat>) -> Option<nat> {
    match limit {
        Some(n) => Some((n - 1) as nat),
        None => None,
    }
}

/// One scan step: the continuation of a non-empty rest, before the limit is
/// exhausted.
proof fn lemma_cont_step(
    out: Seq<Seq<Val>>,
    rest: Seq<Entry>,
    pred: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
)
    requires
        rest.len() > 0,
        limit != Some(0nat),
    ensures
        pred_holds(pred, rest[0].1) is Err ==> select_cont(out, rest, pred, proj, limit) == Err::<
            Seq<Seq<Val>>,
            EvalError,
        >(pred_holds(pred, rest[0].1)->Err_0),
        pred_holds(pred, rest[0].1) == Ok::<bool, EvalError>(false) ==> select_cont(
            out,
            rest,
            pred,
            proj,
            limit,
        ) == select_cont(out, rest.drop_first(), pred, proj, limit),
        pred_holds(pred, rest[0].1) == Ok::<bool, EvalError>(true) ==> (eval_list(proj, rest[0].1) is Err ==> select_cont(
            out,
            rest,
            pred,
            proj,
            limit,
        ) == Err::<Seq<Seq<Val>>, EvalError>(eval_list(proj, rest[0].1)->Err_0)),
        pred_holds(pred, rest[0].1) == Ok::<bool, EvalError>(true) ==> (eval_list(proj, rest[0].1) is Ok ==> select_cont(
            out,
            rest,
            pred,
            proj,
            limit,
        ) == select_cont(
            out.push(eval_list(proj, rest[0].1)->Ok_0),
            rest.drop_first(),
            pred,
            proj,
            dec_limit(limit),
        )),
{
    if pred_holds(pred, rest[0].1) == Ok::<bool, EvalError>(true) {
        if let Ok(o) = eval_list(proj, rest[0].1) {
            if let Ok(r) = select_spec(rest.drop_first(), pred, proj, dec_limit(limit)) {
                assert(out + (seq![o] + r) =~= out.push(o) + r);
            }
        }
    }
}

proof fn lemma_cont_exhausted(
    out: Seq<Seq<Val>>,
    rest: Seq<Entry>,
    pred: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
)
    requires
        rest.len() == 0 || limit == Some(0nat),
    ensures
        select_cont(out, rest, pred, proj, limit) == Ok::<Seq<Seq<Val>>, EvalError>(out),
{
    assert(out + Seq::<Seq<Val>>::empty() =~= out);
}

proof fn lemma_cont_empty(
    rest: Seq<Entry>,
    pred: Option<Expr>,
    proj: Seq<Expr>,
    limit: Option<nat>,
)
    ensures
        select_cont(Seq::empty(), rest, pred, proj, limit) == select_spec(rest, pred, proj, limit),
{
    if let Ok(r) = select_spec(rest, pred, proj, limit) {
        assert(Seq::<Seq<Val>>::empty() + r =~= r);
    }
}

pub proof fn lemma_slices_entries_concat(a: Seq<LeafSlice>, b: Seq<LeafSlice>)
    ensures
        slices_entries(a + b) == slices_entries(a) + slices_entries(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(slices_entries(a) + slices_entries(b) =~= slices_entries(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_slices_entries_concat(a, b.drop_last());
        assert(slices_entries(a + b) =~= slices_entries(a) + slices_entries(b));
    }
}

/// Unfolding the scan from the front: slices `i..` = slice `i` ++ slices `i+1..`.
proof fn lemma_slices_entries_skip(s: Seq<LeafSlice>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        slices_entries(s.skip(i)) == s[i].entries() + slices_entries(s.skip(i + 1)),
{
    let one = seq![s[i]];
    assert(s.skip(i) =~= one + s.skip(i + 1));
    lemma_slices_entries_concat(one, s.skip(i + 1));
    assert(one.drop_last() =~= Seq::<LeafSlice>::empty());
    assert(slices_entries(one.drop_last()) == Seq::<Entry>::empty());
    assert(slices_entries(one) =~= s[i].entries());
}

fn limit_exhausted(l: Option<u64>) -> (b: bool)
    ensures
        b == (limit_view(l) == Some(0nat)),
{
    match l {
        Some(n) => n == 0,
        None => false,
    }
}

/// Execute a SELECT over a scan.
///
/// Rows are read straight from the leaves' column vectors: the predicate
/// reads only the columns it references (text is borrowed, not copied), the
/// projection is materialized only for rows that pass, and the scan stops as
/// soon as the limit is reached or an error occurs. The output vector is
/// drawn from `alloc`. In a scan of at least `VEC_MIN` rows, WHERE runs a
/// batch at a time (`vec_keep`) into a mask; the projection and LIMIT stay
/// per row. The first batch the vector path declines turns it off for the
/// rest of the scan, and that batch runs per row.
pub fn select<A: Allocator>(slices: &[LeafSlice], plan: &SelectPlan, alloc: A) -> (r: Result<
    Vec<Vec<Value>, A>,
    EvalError,
>)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
    ensures
        or_oom(
            rows_view(r),
            select_spec(slices_entries(slices@), plan.pred, plan.proj@, limit_view(plan.limit)),
        ),
{
    let ghost goal = select_spec(
        slices_entries(slices@),
        plan.pred,
        plan.proj@,
        limit_view(plan.limit),
    );
    let mut out: Vec<Vec<Value>, A> = Vec::new_in(alloc);
    let mut left: Option<u64> = plan.limit;
    assert(slices@.skip(0) =~= slices@);
    assert(out.deep_view() =~= Seq::<Seq<Val>>::empty());
    proof {
        lemma_cont_empty(slices_entries(slices@), plan.pred, plan.proj@, limit_view(plan.limit));
    }
    if limit_exhausted(left) {
        return Ok(out);
    }
    // With no residual filter, at least this prefix of the first
    // slice will be emitted on success. Use a small, reusable allocation
    // class for the row handles, independent of the SQL limit's size.
    if plan.pred.is_none() && !slices.is_empty() {
        if let Some(n) = left {
            let count = slices[0].end - slices[0].start;
            let want = if n < count as u64 { n as usize } else { count };
            let initial = if want < 16 { want } else { 16 };
            if out.try_reserve_exact(initial).is_err() { return Err(EvalError::OutOfMemory); }
        }
    }
    let mut vec_on = plan.pred.is_some() && rows_at_least(slices, VEC_MIN);
    let mut si: usize = 0;
    while si < slices.len()
        invariant
            si <= slices@.len(),
            forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
            goal == select_spec(
                slices_entries(slices@),
                plan.pred,
                plan.proj@,
                limit_view(plan.limit),
            ),
            limit_view(left) != Some(0nat),
            goal == select_cont(
                out.deep_view(),
                slices_entries(slices@.skip(si as int)),
                plan.pred,
                plan.proj@,
                limit_view(left),
            ),
        decreases slices.len() - si,
    {
        let s = &slices[si];
        let leaf: &Leaf = &s.leaf;
        let end = s.end;
        let mut j = s.start;
        let ghost tail = slices_entries(slices@.skip(si + 1));
        proof {
            lemma_slices_entries_skip(slices@, si as int);
        }
        // The WHERE mask of rows `mlo .. mhi` (`None` until the first
        // batch, so a scan off the vector path does not fill it).
        let mut mask: Option<[bool; BATCH]> = None;
        let mut mlo = j;
        let mut mhi = j;
        while j < end
            invariant
                mlo <= mhi <= end,
                mhi - mlo <= BATCH,
                mlo < mhi ==> mask is Some,
                forall|x: int|
                    mlo <= x < mhi ==> pred_holds(plan.pred, #[trigger] leaf.entries()[x].1) == Ok::<
                        bool,
                        EvalError,
                    >(mask->Some_0[x - mlo]),
                si < slices@.len(),
                forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
                goal == select_spec(
                    slices_entries(slices@),
                    plan.pred,
                    plan.proj@,
                    limit_view(plan.limit),
                ),
                s == slices@[si as int],
                leaf == &*s.leaf,
                end == s.end,
                s.start <= j <= end <= leaf.entries().len(),
                tail == slices_entries(slices@.skip(si + 1)),
                limit_view(left) != Some(0nat),
                goal == select_cont(
                    out.deep_view(),
                    leaf.entries().subrange(j as int, end as int) + tail,
                    plan.pred,
                    plan.proj@,
                    limit_view(left),
                ),
            decreases end - j,
        {
            let ghost rest = leaf.entries().subrange(j as int, end as int) + tail;
            assert(rest[0] == leaf.entries()[j as int]);
            assert(rest.drop_first() =~= leaf.entries().subrange(j + 1, end as int) + tail);
            proof {
                lemma_cont_step(out.deep_view(), rest, plan.pred, plan.proj@, limit_view(left));
            }
            if vec_on && j >= mhi {
                if let Some(p) = &plan.pred {
                    let m = if end - j < BATCH {
                        end - j
                    } else {
                        BATCH
                    };
                    let b = Batch { leaf, lo: j, n: m };
                    match vec_keep(p, &b) {
                        Some(k) => {
                            proof {
                                assert forall|x: int| j <= x < j + m implies pred_holds(
                                    plan.pred,
                                    #[trigger] leaf.entries()[x].1,
                                ) == Ok::<bool, EvalError>(k[x - j]) by {
                                    assert(b.row(x - j) == leaf.entries()[x].1);
                                }
                            }
                            mask = Some(k);
                            mlo = j;
                            mhi = j + m;
                        },
                        None => {
                            vec_on = false;
                        },
                    }
                }
            }
            let row = LeafRow { leaf, i: j };
            let kept = if mlo <= j && j < mhi {
                match &mask {
                    Some(k) => Ok(k[j - mlo]),
                    None => Ok(false),
                }
            } else {
                pred_exec(&plan.pred, &row)
            };
            match kept {
                Err(x) => {
                    return Err(x);
                },
                Ok(false) => {},
                Ok(true) => {
                    match eval_list_exec(&plan.proj, &row) {
                        Err(x) => {
                            return Err(x);
                        },
                        Ok(o) => {
                            let ghost old_out = out.deep_view();
                            let ghost ov = o.deep_view();
                            if try_push(&mut out, o).is_err() {
                                return Err(EvalError::OutOfMemory);
                            }
                            assert(out.deep_view() =~= old_out.push(ov));
                            if let Some(n) = left {
                                left = Some(n - 1);
                                if n == 1 {
                                    proof {
                                        lemma_cont_exhausted(
                                            out.deep_view(),
                                            rest.drop_first(),
                                            plan.pred,
                                            plan.proj@,
                                            limit_view(left),
                                        );
                                    }
                                    return Ok(out);
                                }
                            }
                        },
                    }
                },
            }
            j += 1;
        }
        assert(leaf.entries().subrange(j as int, end as int) + tail =~= tail);
        si += 1;
    }
    assert(slices@.skip(si as int) =~= Seq::<LeafSlice>::empty());
    proof {
        lemma_cont_exhausted(
            out.deep_view(),
            slices_entries(slices@.skip(si as int)),
            plan.pred,
            plan.proj@,
            limit_view(left),
        );
    }
    Ok(out)
}

} // verus!
