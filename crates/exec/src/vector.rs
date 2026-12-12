//! Vectorized expression evaluation over the columns of a leaf.
//!
//! A batch is up to `BATCH` consecutive rows of one leaf. `vec_eval`
//! evaluates an expression for all of them at once: a column is read in
//! place, literals stay scalar, and each operator is a plain loop over
//! fixed-size lane arrays. The contract (`holds`) is the per-row semantics
//! lane by lane: for every *active* lane `i`, `eval(e, row i)` is
//! `Ok(lane i)`. A kernel returns `None` when any active lane would fail
//! (overflow, division by zero, a type error) or when it does not handle
//! the operand types; the caller then runs the batch on the per-row path,
//! which finds the first error in row order. AND and OR pass to their right
//! side only the lanes the left side leaves open, which is what makes a
//! guard like `x <> 0 AND y / x > 1` exact.
use crate::expr::*;
use crate::select::*;
use clank_spec::*;
use clank_store::*;
use vstd::prelude::*;

verus! {

/// Rows per batch.
pub const BATCH: usize = 256;

/// A scan of fewer rows than this runs per row.
pub const VEC_MIN: usize = 16;

/// Recursion bound of `vec_eval` (each level holds a few lane arrays on
/// the stack); a deeper expression runs per row.
pub const VEC_DEPTH: u32 = 24;

/// Rows `lo .. lo + n` of a leaf.
pub struct Batch<'a> {
    pub leaf: &'a Leaf,
    pub lo: usize,
    pub n: usize,
}

impl<'a> Batch<'a> {
    pub open spec fn wf(&self) -> bool {
        self.n <= BATCH && self.lo + self.n <= self.leaf.entries().len()
    }

    /// Lane `i`'s row.
    pub open spec fn row(&self, i: int) -> Seq<Val> {
        self.leaf.entries()[self.lo + i].1
    }
}

/// Computed lanes: integers in `vals` (a `Vect::Ints`) or booleans in
/// `bits` (a `Vect::Bools`), as the variant says; an invalid lane is NULL.
/// A boolean is a byte, so the boolean kernels work on 16 lanes at a time.
/// Both variants hold this one type, so that they have one size.
pub struct Arr {
    pub vals: [i64; BATCH],
    pub bits: [bool; BATCH],
    pub valid: [bool; BATCH],
}

/// Integer lanes.
pub type Ints = Arr;

/// Boolean lanes.
pub type Bools = Arr;

/// The value of an expression over a batch.
pub enum Vect<'a> {
    Ints(Ints),
    Bools(Bools),
    /// A leaf column, read from row `lo`.
    Col(&'a Column, usize),
    /// The same value in every lane.
    Lit(&'a Value),
    /// NULL in every lane.
    Null,
}

pub open spec fn ilane(x: Ints, i: int) -> Val {
    if x.valid[i] {
        Val::Int(x.vals[i])
    } else {
        Val::Null
    }
}

pub open spec fn blane(x: Bools, i: int) -> Val {
    if x.valid[i] {
        Val::Bool(x.bits[i])
    } else {
        Val::Null
    }
}

/// The value in lane `i`.
pub open spec fn lane<'a>(v: Vect<'a>, i: int) -> Val {
    match v {
        Vect::Ints(x) => ilane(x, i),
        Vect::Bools(x) => blane(x, i),
        Vect::Col(c, lo) => c.val(lo + i),
        Vect::Lit(x) => x@,
        Vect::Null => Val::Null,
    }
}

/// A column operand covers lanes `0 .. n`.
pub open spec fn vect_wf<'a>(v: Vect<'a>, n: int) -> bool {
    match v {
        Vect::Col(c, lo) => c.wf() && lo + n <= c.spec_len(),
        _ => true,
    }
}

/// `v` is the value of `e` on every active lane of `b`.
pub open spec fn holds<'a>(e: Expr, b: Batch<'a>, act: [bool; BATCH], v: Vect<'a>) -> bool {
    &&& vect_wf(v, b.n as int)
    &&& forall|i: int| 0 <= i < b.n && act[i] ==> #[trigger] eval(e, b.row(i)) == Ok(lane(v, i))
}

/// Text or NULL in every lane.
pub open spec fn texty<'a>(v: Vect<'a>) -> bool {
    match v {
        Vect::Col(c, _) => c is Text,
        Vect::Lit(x) => x is Text || x is Null,
        Vect::Null => true,
        _ => false,
    }
}

pub open spec fn and_lane(x: Val, y: Val) -> Val {
    if x == Val::Bool(false) || y == Val::Bool(false) {
        Val::Bool(false)
    } else if x == Val::Bool(true) && y == Val::Bool(true) {
        Val::Bool(true)
    } else {
        Val::Null
    }
}

pub open spec fn or_lane(x: Val, y: Val) -> Val {
    if x == Val::Bool(true) || y == Val::Bool(true) {
        Val::Bool(true)
    } else if x == Val::Bool(false) && y == Val::Bool(false) {
        Val::Bool(false)
    } else {
        Val::Null
    }
}

/// `n` itself; the comparison tells the compiler that `n <= BATCH`, which
/// removes the bounds checks of the lane loops.
#[inline(always)]
pub fn clamp(n: usize) -> (r: usize)
    requires
        n <= BATCH,
    ensures
        r == n,
{
    if n < BATCH {
        n
    } else {
        BATCH
    }
}

fn no_bools() -> (r: Bools)
    ensures
        forall|i: int| 0 <= i < BATCH ==> #[trigger] blane(r, i) == Val::Null,
{
    Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] }
}

fn all_null<'a>(v: &Vect<'a>) -> (r: bool)
    ensures
        r ==> forall|i: int| #[trigger] lane(*v, i) == Val::Null,
{
    match v {
        Vect::Null => true,
        Vect::Lit(x) => match x {
            Value::Null => true,
            _ => false,
        },
        _ => false,
    }
}

fn is_texty<'a>(v: &Vect<'a>) -> (r: bool)
    ensures
        r == texty(*v),
{
    match v {
        Vect::Col(c, _) => match c {
            Column::Text { .. } => true,
            _ => false,
        },
        Vect::Lit(x) => match x {
            Value::Text(_) => true,
            Value::Null => true,
            _ => false,
        },
        Vect::Null => true,
        _ => false,
    }
}

/// Integer lanes `0 .. n`, borrowed in place: a leaf column's arrays from
/// its row `lo`, or an `Ints`. An invalid lane is NULL.
pub struct Lanes<'x> {
    pub vals: &'x [i64],
    pub valid: &'x [bool],
}

pub open spec fn lanes_wf<'x>(l: Lanes<'x>, n: int) -> bool {
    l.vals@.len() == n && l.valid@.len() == n
}

pub open spec fn llane<'x>(l: Lanes<'x>, i: int) -> Val {
    if l.valid@[i] {
        Val::Int(l.vals@[i])
    } else {
        Val::Null
    }
}

/// An integer operand: lanes, or one value in every lane.
pub enum IntOpd<'x> {
    Lanes(Lanes<'x>),
    Scalar(i64),
}

pub open spec fn opd_wf<'x>(o: IntOpd<'x>, n: int) -> bool {
    match o {
        IntOpd::Lanes(l) => lanes_wf(l, n),
        IntOpd::Scalar(_) => true,
    }
}

pub open spec fn opd_lane<'x>(o: IntOpd<'x>, i: int) -> Val {
    match o {
        IntOpd::Lanes(l) => llane(l, i),
        IntOpd::Scalar(k) => Val::Int(k),
    }
}

/// The lanes of `v` as an integer operand, without a copy; `None` if they
/// are not integers (an all-NULL operand is the caller's case).
fn int_opd<'x, 'a>(v: &'x Vect<'a>, n: usize) -> (r: Option<IntOpd<'x>>)
    requires
        n <= BATCH,
        vect_wf(*v, n as int),
    ensures
        r is Some ==> opd_wf(r->Some_0, n as int),
        r is Some ==> forall|i: int|
            0 <= i < n ==> #[trigger] opd_lane(r->Some_0, i) == lane(*v, i),
{
    match v {
        Vect::Ints(x) => {
            let l = Lanes {
                vals: vstd::slice::slice_subrange(x.vals.as_slice(), 0, n),
                valid: vstd::slice::slice_subrange(x.valid.as_slice(), 0, n),
            };
            let r = IntOpd::Lanes(l);
            assert forall|i: int| 0 <= i < n implies #[trigger] opd_lane(r, i) == lane(*v, i) by {
                assert(l.vals@[i] == x.vals[i]);
                assert(l.valid@[i] == x.valid[i]);
            }
            Some(r)
        },
        Vect::Col(c, lo) => match c {
            Column::Int { vals, valid } => {
                let l = Lanes {
                    vals: vstd::slice::slice_subrange(vals.as_slice(), *lo, *lo + n),
                    valid: vstd::slice::slice_subrange(valid.as_slice(), *lo, *lo + n),
                };
                let r = IntOpd::Lanes(l);
                assert forall|i: int| 0 <= i < n implies #[trigger] opd_lane(r, i) == lane(*v, i) by {
                    assert(l.vals@[i] == vals[*lo + i]);
                    assert(l.valid@[i] == valid[*lo + i]);
                }
                Some(r)
            },
            _ => None,
        },
        Vect::Lit(x) => match x {
            Value::Int(k) => Some(IntOpd::Scalar(*k)),
            _ => None,
        },
        _ => None,
    }
}

/// The lanes of `v` as booleans, borrowed when they are a `Bools`.
fn bools_ref<'x, 'a>(v: &'x Vect<'a>) -> (r: Option<&'x Bools>)
    ensures
        r is Some ==> forall|i: int| 0 <= i < BATCH ==> #[trigger] blane(*r->Some_0, i) == lane(*v, i),
{
    match v {
        Vect::Bools(x) => Some(x),
        _ => None,
    }
}

/// The lanes as booleans; `None` if they are not booleans or NULL.
fn bools<'a>(v: &Vect<'a>) -> (r: Option<Bools>)
    ensures
        r is Some ==> forall|i: int| 0 <= i < BATCH ==> #[trigger] blane(r->Some_0, i) == lane(*v, i),
{
    match v {
        Vect::Bools(x) => Some(Arr { vals: x.vals, bits: x.bits, valid: x.valid }),
        Vect::Lit(x) => match x {
            Value::Bool(t) => Some(Arr { vals: [0i64; BATCH], bits: [*t; BATCH], valid: [true; BATCH] }),
            Value::Null => Some(no_bools()),
            _ => None,
        },
        Vect::Null => Some(no_bools()),
        _ => None,
    }
}

/// Lane `i` of a text-or-NULL operand, borrowed: `None` is NULL.
fn text_lane<'a>(v: &Vect<'a>, i: usize, Ghost(n): Ghost<usize>) -> (r: Option<&'a [u8]>)
    requires
        texty(*v),
        vect_wf(*v, n as int),
        i < n,
    ensures
        match r {
            Some(s) => lane(*v, i as int) == Val::Text(s@),
            None => lane(*v, i as int) == Val::Null,
        },
{
    match v {
        Vect::Col(c, lo) => {
            let c: &'a Column = c;
            match c {
                Column::Text { offsets, data, valid } => {
                    let j = *lo + i;
                    if valid[j] {
                        assert(offsets[j as int] <= offsets[j + 1]);
                        assert(offsets[j + 1] <= offsets[valid.len() as int]);
                        Some(vstd::slice::slice_subrange(data.as_slice(), offsets[j], offsets[j + 1]))
                    } else {
                        None
                    }
                },
                _ => None,
            }
        },
        Vect::Lit(x) => {
            let x: &'a Value = x;
            match x {
                Value::Text(t) => Some(t.as_slice()),
                _ => None,
            }
        },
        _ => None,
    }
}

/// Lane `i` as a value, borrowing text.
#[inline(always)]
pub fn lane_ref<'a>(v: &Vect<'a>, i: usize, Ghost(n): Ghost<usize>) -> (r: ValRef<'a>)
    requires
        vect_wf(*v, n as int),
        i < n,
        n <= BATCH,
    ensures
        r@ == lane(*v, i as int),
{
    match v {
        Vect::Ints(x) => if x.valid[i] {
            ValRef::Int(x.vals[i])
        } else {
            ValRef::Null
        },
        Vect::Bools(x) => if x.valid[i] {
            ValRef::Bool(x.bits[i])
        } else {
            ValRef::Null
        },
        Vect::Col(c, lo) => {
            let c: &'a Column = c;
            column_lane(c, *lo + i)
        },
        Vect::Lit(x) => {
            let x: &'a Value = x;
            value_ref(x)
        },
        Vect::Null => ValRef::Null,
    }
}

// ---- kernels ----
#[inline(always)]
fn arith_lane(op: BinOp, x: i64, y: i64) -> (r: (i64, bool))
    ensures
        r.1 ==> arith(op, x, y) == Ok(Val::Int(r.0)),
        !r.1 ==> arith(op, x, y) is Err,
{
    match arith_exec(op, x, y) {
        Ok(v) => (v, true),
        Err(_) => (0, false),
    }
}

/// `a op b` over two lane operands; `None` if an active lane fails.
/// Inlined once per operator by `arith_ll`, so that the operator's `match`
/// folds away inside each loop.
#[inline(always)]
fn arith_ll_k(op: BinOp, a: &Lanes, b: &Lanes, act: &[bool; BATCH], n: usize) -> (r: Option<Ints>)
    requires
        n <= BATCH,
        is_arith(op),
        lanes_wf(*a, n as int),
        lanes_wf(*b, n as int),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_binary(op, llane(*a, i), llane(*b, i)) == Ok(
                #[trigger] ilane(r->Some_0, i),
            ),
{
    let n = clamp(n);
    let av = vstd::slice::slice_subrange(a.vals, 0, n);
    let ao = vstd::slice::slice_subrange(a.valid, 0, n);
    let bv = vstd::slice::slice_subrange(b.vals, 0, n);
    let bo = vstd::slice::slice_subrange(b.valid, 0, n);
    assert(av@ =~= a.vals@ && ao@ =~= a.valid@ && bv@ =~= b.vals@ && bo@ =~= b.valid@);
    let mut r = Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] };
    let mut bad = false;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            av@ == a.vals@,
            ao@ == a.valid@,
            bv@ == b.vals@,
            bo@ == b.valid@,
            lanes_wf(*a, n as int),
            lanes_wf(*b, n as int),
            forall|i: int| 0 <= i < k ==> r.valid[i] == (a.valid@[i] && b.valid@[i]),
            !bad ==> forall|i: int|
                0 <= i < k && act[i] && r.valid[i] ==> arith(op, a.vals@[i], b.vals@[i]) == Ok(
                    Val::Int(r.vals[i]),
                ),
        decreases n - k,
    {
        let v = ao[k] & bo[k];
        let (x, ok) = arith_lane(op, av[k], bv[k]);
        r.vals[k] = x;
        r.valid[k] = v;
        bad = bad | (act[k] & v & !ok);
        k = k + 1;
    }
    if bad {
        None
    } else {
        assert forall|i: int| 0 <= i < n && act[i] implies eval_binary(
            op,
            llane(*a, i),
            llane(*b, i),
        ) == Ok(#[trigger] ilane(r, i)) by {}
        Some(r)
    }
}

/// `a op y` over a lane operand and a scalar; as `arith_ll_k`.
#[inline(always)]
fn arith_ls_k(op: BinOp, a: &Lanes, y: i64, act: &[bool; BATCH], n: usize) -> (r: Option<Ints>)
    requires
        n <= BATCH,
        is_arith(op),
        lanes_wf(*a, n as int),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_binary(op, llane(*a, i), Val::Int(y)) == Ok(
                #[trigger] ilane(r->Some_0, i),
            ),
{
    let n = clamp(n);
    let av = vstd::slice::slice_subrange(a.vals, 0, n);
    let ao = vstd::slice::slice_subrange(a.valid, 0, n);
    assert(av@ =~= a.vals@ && ao@ =~= a.valid@);
    let mut r = Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] };
    let mut bad = false;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            av@ == a.vals@,
            ao@ == a.valid@,
            lanes_wf(*a, n as int),
            forall|i: int| 0 <= i < k ==> r.valid[i] == a.valid@[i],
            !bad ==> forall|i: int|
                0 <= i < k && act[i] && r.valid[i] ==> arith(op, a.vals@[i], y) == Ok(
                    Val::Int(r.vals[i]),
                ),
        decreases n - k,
    {
        let v = ao[k];
        let (x, ok) = arith_lane(op, av[k], y);
        r.vals[k] = x;
        r.valid[k] = v;
        bad = bad | (act[k] & v & !ok);
        k = k + 1;
    }
    if bad {
        None
    } else {
        assert forall|i: int| 0 <= i < n && act[i] implies eval_binary(
            op,
            llane(*a, i),
            Val::Int(y),
        ) == Ok(#[trigger] ilane(r, i)) by {}
        Some(r)
    }
}

/// `a op b` over two lane operands, one loop per operator.
fn arith_ll(op: BinOp, a: &Lanes, b: &Lanes, act: &[bool; BATCH], n: usize) -> (r: Option<Ints>)
    requires
        n <= BATCH,
        is_arith(op),
        lanes_wf(*a, n as int),
        lanes_wf(*b, n as int),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_binary(op, llane(*a, i), llane(*b, i)) == Ok(
                #[trigger] ilane(r->Some_0, i),
            ),
{
    match op {
        BinOp::Add => arith_ll_k(BinOp::Add, a, b, act, n),
        BinOp::Sub => arith_ll_k(BinOp::Sub, a, b, act, n),
        BinOp::Mul => arith_ll_k(BinOp::Mul, a, b, act, n),
        BinOp::Div => arith_ll_k(BinOp::Div, a, b, act, n),
        _ => arith_ll_k(BinOp::Rem, a, b, act, n),
    }
}

/// `a op y` over a lane operand and a scalar, one loop per operator.
fn arith_ls(op: BinOp, a: &Lanes, y: i64, act: &[bool; BATCH], n: usize) -> (r: Option<Ints>)
    requires
        n <= BATCH,
        is_arith(op),
        lanes_wf(*a, n as int),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_binary(op, llane(*a, i), Val::Int(y)) == Ok(
                #[trigger] ilane(r->Some_0, i),
            ),
{
    match op {
        BinOp::Add => arith_ls_k(BinOp::Add, a, y, act, n),
        BinOp::Sub => arith_ls_k(BinOp::Sub, a, y, act, n),
        BinOp::Mul => arith_ls_k(BinOp::Mul, a, y, act, n),
        BinOp::Div => arith_ls_k(BinOp::Div, a, y, act, n),
        _ => arith_ls_k(BinOp::Rem, a, y, act, n),
    }
}

/// `a op b` over two integer operands; a scalar on the left is spread over
/// the lanes first.
fn arith_opd(op: BinOp, a: &IntOpd, b: &IntOpd, act: &[bool; BATCH], n: usize) -> (r: Option<
    Ints,
>)
    requires
        n <= BATCH,
        is_arith(op),
        opd_wf(*a, n as int),
        opd_wf(*b, n as int),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_binary(op, opd_lane(*a, i), opd_lane(*b, i)) == Ok(
                #[trigger] ilane(r->Some_0, i),
            ),
{
    match a {
        IntOpd::Lanes(x) => match b {
            IntOpd::Lanes(y) => arith_ll(op, x, y, act, n),
            IntOpd::Scalar(y) => arith_ls(op, x, *y, act, n),
        },
        IntOpd::Scalar(k) => {
            let sv = [*k; BATCH];
            let so = [true; BATCH];
            let x = Lanes {
                vals: vstd::slice::slice_subrange(sv.as_slice(), 0, n),
                valid: vstd::slice::slice_subrange(so.as_slice(), 0, n),
            };
            assert forall|i: int| 0 <= i < n implies #[trigger] llane(x, i) == opd_lane(*a, i) by {
                assert(x.vals@[i] == sv[i]);
                assert(x.valid@[i] == so[i]);
            }
            let r = match b {
                IntOpd::Lanes(y) => arith_ll(op, &x, y, act, n),
                IntOpd::Scalar(y) => arith_ls(op, &x, *y, act, n),
            };
            match r {
                Some(r) => {
                    assert forall|i: int| 0 <= i < n && act[i] implies eval_binary(
                        op,
                        opd_lane(*a, i),
                        opd_lane(*b, i),
                    ) == Ok(#[trigger] ilane(r, i)) by {
                        assert(llane(x, i) == opd_lane(*a, i));
                    }
                    Some(r)
                },
                None => None,
            }
        },
    }
}

/// The orders that `op` accepts: less, equal, greater. Decided once per
/// batch, so the lane loop has no branch on the operator.
fn cmp_mask(op: BinOp) -> (r: (bool, bool, bool))
    ensures
        r.0 == cmp_holds(op, -1),
        r.1 == cmp_holds(op, 0),
        r.2 == cmp_holds(op, 1),
{
    match op {
        BinOp::Eq => (false, true, false),
        BinOp::Ne => (true, false, true),
        BinOp::Lt => (true, false, false),
        BinOp::Le => (true, true, false),
        BinOp::Gt => (false, false, true),
        BinOp::Ge => (false, true, true),
        _ => (false, false, false),
    }
}

/// `a op b` for a comparison of two lane operands.
fn cmp_ll(op: BinOp, a: &Lanes, b: &Lanes, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
        is_cmp(op),
        lanes_wf(*a, n as int),
        lanes_wf(*b, n as int),
    ensures
        forall|i: int|
            0 <= i < n ==> eval_binary(op, llane(*a, i), llane(*b, i)) == Ok(
                #[trigger] blane(r, i),
            ),
{
    let (lt, eq, gt) = cmp_mask(op);
    let n = clamp(n);
    let av = vstd::slice::slice_subrange(a.vals, 0, n);
    let ao = vstd::slice::slice_subrange(a.valid, 0, n);
    let bv = vstd::slice::slice_subrange(b.vals, 0, n);
    let bo = vstd::slice::slice_subrange(b.valid, 0, n);
    assert(av@ =~= a.vals@ && ao@ =~= a.valid@ && bv@ =~= b.vals@ && bo@ =~= b.valid@);
    let mut r = Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] };
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            av@ == a.vals@,
            ao@ == a.valid@,
            bv@ == b.vals@,
            bo@ == b.valid@,
            lanes_wf(*a, n as int),
            lanes_wf(*b, n as int),
            lt == cmp_holds(op, -1),
            eq == cmp_holds(op, 0),
            gt == cmp_holds(op, 1),
            forall|i: int|
                0 <= i < k ==> r.valid[i] == (a.valid@[i] && b.valid@[i]) && r.bits[i]
                    == cmp_holds(op, int_cmp(a.vals@[i] as int, b.vals@[i] as int)),
        decreases n - k,
    {
        let (x, y) = (av[k], bv[k]);
        let t = (lt & (x < y)) | (eq & (x == y)) | (gt & (x > y));
        r.bits[k] = t;
        r.valid[k] = ao[k] & bo[k];
        k = k + 1;
    }
    assert forall|i: int| 0 <= i < n implies eval_binary(op, llane(*a, i), llane(*b, i)) == Ok(
        #[trigger] blane(r, i),
    ) by {}
    r
}

/// `a op y` for a comparison of a lane operand with a scalar. Inlined
/// once per operator by `cmp_ls`, so the unused orders fold away.
#[inline(always)]
fn cmp_ls_k(op: BinOp, a: &Lanes, y: i64, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
        is_cmp(op),
        lanes_wf(*a, n as int),
    ensures
        forall|i: int|
            0 <= i < n ==> eval_binary(op, llane(*a, i), Val::Int(y)) == Ok(
                #[trigger] blane(r, i),
            ),
{
    let (lt, eq, gt) = cmp_mask(op);
    let n = clamp(n);
    let av = vstd::slice::slice_subrange(a.vals, 0, n);
    let ao = vstd::slice::slice_subrange(a.valid, 0, n);
    assert(av@ =~= a.vals@ && ao@ =~= a.valid@);
    let mut r = Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] };
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            av@ == a.vals@,
            ao@ == a.valid@,
            lanes_wf(*a, n as int),
            lt == cmp_holds(op, -1),
            eq == cmp_holds(op, 0),
            gt == cmp_holds(op, 1),
            forall|i: int|
                0 <= i < k ==> r.valid[i] == a.valid@[i] && r.bits[i] == cmp_holds(
                    op,
                    int_cmp(a.vals@[i] as int, y as int),
                ),
        decreases n - k,
    {
        let x = av[k];
        let t = (lt & (x < y)) | (eq & (x == y)) | (gt & (x > y));
        r.bits[k] = t;
        r.valid[k] = ao[k];
        k = k + 1;
    }
    assert forall|i: int| 0 <= i < n implies eval_binary(op, llane(*a, i), Val::Int(y)) == Ok(
        #[trigger] blane(r, i),
    ) by {}
    r
}

/// `a op y` for a comparison of a lane operand with a scalar, one loop per
/// operator.
fn cmp_ls(op: BinOp, a: &Lanes, y: i64, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
        is_cmp(op),
        lanes_wf(*a, n as int),
    ensures
        forall|i: int|
            0 <= i < n ==> eval_binary(op, llane(*a, i), Val::Int(y)) == Ok(
                #[trigger] blane(r, i),
            ),
{
    match op {
        BinOp::Eq => cmp_ls_k(BinOp::Eq, a, y, n),
        BinOp::Ne => cmp_ls_k(BinOp::Ne, a, y, n),
        BinOp::Lt => cmp_ls_k(BinOp::Lt, a, y, n),
        BinOp::Le => cmp_ls_k(BinOp::Le, a, y, n),
        BinOp::Gt => cmp_ls_k(BinOp::Gt, a, y, n),
        _ => cmp_ls_k(BinOp::Ge, a, y, n),
    }
}

/// `a op b` for a comparison of two integer operands; a scalar on the left
/// is spread over the lanes first.
fn cmp_opd(op: BinOp, a: &IntOpd, b: &IntOpd, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
        is_cmp(op),
        opd_wf(*a, n as int),
        opd_wf(*b, n as int),
    ensures
        forall|i: int|
            0 <= i < n ==> eval_binary(op, opd_lane(*a, i), opd_lane(*b, i)) == Ok(
                #[trigger] blane(r, i),
            ),
{
    match a {
        IntOpd::Lanes(x) => match b {
            IntOpd::Lanes(y) => cmp_ll(op, x, y, n),
            IntOpd::Scalar(y) => cmp_ls(op, x, *y, n),
        },
        IntOpd::Scalar(k) => {
            let sv = [*k; BATCH];
            let so = [true; BATCH];
            let x = Lanes {
                vals: vstd::slice::slice_subrange(sv.as_slice(), 0, n),
                valid: vstd::slice::slice_subrange(so.as_slice(), 0, n),
            };
            assert forall|i: int| 0 <= i < n implies #[trigger] llane(x, i) == opd_lane(*a, i) by {
                assert(x.vals@[i] == sv[i]);
                assert(x.valid@[i] == so[i]);
            }
            let r = match b {
                IntOpd::Lanes(y) => cmp_ll(op, &x, y, n),
                IntOpd::Scalar(y) => cmp_ls(op, &x, *y, n),
            };
            assert forall|i: int| 0 <= i < n implies eval_binary(
                op,
                opd_lane(*a, i),
                opd_lane(*b, i),
            ) == Ok(#[trigger] blane(r, i)) by {
                assert(llane(x, i) == opd_lane(*a, i));
            }
            r
        },
    }
}

/// `-a` over a lane operand; `None` if an active lane overflows.
fn neg_lanes(a: &Lanes, act: &[bool; BATCH], n: usize) -> (r: Option<Ints>)
    requires
        n <= BATCH,
        lanes_wf(*a, n as int),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_unary(UnOp::Neg, llane(*a, i)) == Ok(
                #[trigger] ilane(r->Some_0, i),
            ),
{
    let n = clamp(n);
    let av = vstd::slice::slice_subrange(a.vals, 0, n);
    let ao = vstd::slice::slice_subrange(a.valid, 0, n);
    assert(av@ =~= a.vals@ && ao@ =~= a.valid@);
    let mut r = Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] };
    let mut bad = false;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            av@ == a.vals@,
            ao@ == a.valid@,
            lanes_wf(*a, n as int),
            forall|i: int| 0 <= i < k ==> r.valid[i] == a.valid@[i],
            !bad ==> forall|i: int|
                0 <= i < k && act[i] && r.valid[i] ==> a.vals@[i] != i64::MIN && r.vals[i]
                    == -a.vals@[i],
        decreases n - k,
    {
        let y = av[k];
        let v = ao[k];
        if y == i64::MIN {
            bad = bad | (act[k] & v);
        } else {
            r.vals[k] = -y;
        }
        r.valid[k] = v;
        k = k + 1;
    }
    if bad {
        None
    } else {
        assert forall|i: int| 0 <= i < n && act[i] implies eval_unary(UnOp::Neg, llane(*a, i))
            == Ok(#[trigger] ilane(r, i)) by {}
        Some(r)
    }
}

/// A comparison of two text-or-NULL operands, lane by lane.
fn cmp_texts<'a>(op: BinOp, a: &Vect<'a>, b: &Vect<'a>, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
        is_cmp(op),
        texty(*a),
        texty(*b),
        vect_wf(*a, n as int),
        vect_wf(*b, n as int),
    ensures
        forall|i: int|
            0 <= i < n ==> eval_binary(op, lane(*a, i), lane(*b, i)) == Ok(#[trigger] blane(r, i)),
{
    let mut vals = [false; BATCH];
    let mut valid = [false; BATCH];
    let n = clamp(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            is_cmp(op),
            texty(*a),
            texty(*b),
            vect_wf(*a, n as int),
            vect_wf(*b, n as int),
            forall|i: int|
                0 <= i < k ==> eval_binary(op, #[trigger] lane(*a, i), lane(*b, i)) == Ok(
                    if valid[i] {
                        Val::Bool(vals[i])
                    } else {
                        Val::Null
                    },
                ),
        decreases n - k,
    {
        match text_lane(a, k, Ghost(n)) {
            Some(x) => match text_lane(b, k, Ghost(n)) {
                Some(y) => {
                    vals[k] = cmp_holds_exec(op, bytes_cmp_exec(x, y));
                    valid[k] = true;
                },
                None => {
                    valid[k] = false;
                },
            },
            None => {
                valid[k] = false;
            },
        }
        k = k + 1;
    }
    let r = Arr { vals: [0i64; BATCH], bits: vals, valid };
    assert forall|i: int| 0 <= i < n implies eval_binary(op, lane(*a, i), lane(*b, i)) == Ok(
        #[trigger] blane(r, i),
    ) by {}
    r
}

/// Three-valued AND (`and`) or OR of two boolean operands.
fn kleene(and: bool, a: &Bools, b: &Bools, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
    ensures
        forall|i: int|
            0 <= i < n ==> #[trigger] blane(r, i) == if and {
                and_lane(blane(*a, i), blane(*b, i))
            } else {
                or_lane(blane(*a, i), blane(*b, i))
            },
{
    let mut r = Arr { vals: [0i64; BATCH], bits: [false; BATCH], valid: [false; BATCH] };
    let n = clamp(n);
    let mut k: usize = 0;
    if and {
        while k < n
            invariant
                k <= n,
                n <= BATCH,
                forall|i: int|
                    0 <= i < k ==> (if r.valid[i] {
                        Val::Bool(r.bits[i])
                    } else {
                        Val::Null
                    }) == and_lane(#[trigger] blane(*a, i), blane(*b, i)),
            decreases n - k,
        {
            let (av, ax, bv, bx) = (a.valid[k], a.bits[k], b.valid[k], b.bits[k]);
            r.valid[k] = (av & !ax) | (bv & !bx) | (av & bv);
            r.bits[k] = ax & bx;
            k = k + 1;
        }
    } else {
        while k < n
            invariant
                k <= n,
                n <= BATCH,
                forall|i: int|
                    0 <= i < k ==> (if r.valid[i] {
                        Val::Bool(r.bits[i])
                    } else {
                        Val::Null
                    }) == or_lane(#[trigger] blane(*a, i), blane(*b, i)),
            decreases n - k,
        {
            let (av, ax, bv, bx) = (a.valid[k], a.bits[k], b.valid[k], b.bits[k]);
            r.valid[k] = (av & ax) | (bv & bx) | (av & bv);
            r.bits[k] = ax | bx;
            k = k + 1;
        }
    }
    r
}

/// The active lanes on which the left side of AND (OR) is not FALSE (TRUE):
/// the lanes whose result still depends on the right side.
fn open_lanes(and: bool, a: &Bools, act: &[bool; BATCH], n: usize) -> (r: [bool; BATCH])
    requires
        n <= BATCH,
    ensures
        forall|i: int|
            0 <= i < n ==> #[trigger] r[i] == (act[i] && blane(*a, i) != Val::Bool(!and)),
{
    let mut r = [false; BATCH];
    let n = clamp(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            forall|i: int| 0 <= i < k ==> r[i] == (act[i] && blane(*a, i) != Val::Bool(!and)),
        decreases n - k,
    {
        r[k] = act[k] & !(a.valid[k] & (a.bits[k] != and));
        k = k + 1;
    }
    r
}

/// Whether each lane is NULL.
fn nulls<'a>(v: &Vect<'a>, n: usize) -> (r: [bool; BATCH])
    requires
        n <= BATCH,
        vect_wf(*v, n as int),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] r[i] == (lane(*v, i) is Null),
{
    let mut r = [false; BATCH];
    let n = clamp(n);
    let mut k: usize = 0;
    match v {
        Vect::Ints(x) => {
            while k < n
                invariant
                    k <= n,
                    n <= BATCH,
                    forall|i: int| 0 <= i < k ==> r[i] == !x.valid[i],
                decreases n - k,
            {
                r[k] = !x.valid[k];
                k = k + 1;
            }
        },
        Vect::Bools(x) => {
            while k < n
                invariant
                    k <= n,
                    n <= BATCH,
                    forall|i: int| 0 <= i < k ==> r[i] == !x.valid[i],
                decreases n - k,
            {
                r[k] = !x.valid[k];
                k = k + 1;
            }
        },
        Vect::Col(c, lo) => {
            let valid = match c {
                Column::Int { valid, .. } => valid,
                Column::Text { valid, .. } => valid,
            };
            assert(valid.len() == c.spec_len());
            let ok = vstd::slice::slice_subrange(valid.as_slice(), *lo, *lo + n);
            while k < n
                invariant
                    k <= n,
                    n <= BATCH,
                    *lo + n <= valid.len(),
                    ok@ == valid@.subrange(*lo as int, *lo + n),
                    forall|i: int| 0 <= i < k ==> r[i] == !valid[*lo + i],
                decreases n - k,
            {
                r[k] = !ok[k];
                k = k + 1;
            }
            assert forall|i: int| 0 <= i < n implies #[trigger] r[i] == (lane(*v, i) is Null) by {
                assert(c.val(*lo + i) is Null == !valid[*lo + i]);
            }
        },
        Vect::Lit(x) => {
            let t = match x {
                Value::Null => true,
                _ => false,
            };
            r = [t; BATCH];
        },
        Vect::Null => {
            r = [true; BATCH];
        },
    }
    r
}

/// NOT over boolean lanes.
fn not_bools(x: &Bools, n: usize) -> (r: Bools)
    requires
        n <= BATCH,
    ensures
        forall|i: int|
            0 <= i < n ==> eval_unary(UnOp::Not, blane(*x, i)) == Ok(#[trigger] blane(r, i)),
{
    let mut vals = [false; BATCH];
    let m = clamp(n);
    let mut k: usize = 0;
    while k < m
        invariant
            k <= m,
            m == n,
            n <= BATCH,
            forall|i: int| 0 <= i < k ==> vals[i] == !x.bits[i],
        decreases m - k,
    {
        vals[k] = !x.bits[k];
        k = k + 1;
    }
    Arr { vals: [0i64; BATCH], bits: vals, valid: x.valid }
}

/// A unary operator over the lanes; `None` if an active lane fails.
fn vec_unary<'a>(op: UnOp, v: &Vect<'a>, n: usize, act: &[bool; BATCH]) -> (r: Option<Vect<'a>>)
    requires
        n <= BATCH,
        vect_wf(*v, n as int),
    ensures
        r is Some ==> vect_wf(r->Some_0, n as int),
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_unary(op, lane(*v, i)) == Ok(
                #[trigger] lane(r->Some_0, i),
            ),
{
    match op {
        UnOp::IsNull | UnOp::IsNotNull => {
            let want = match op {
                UnOp::IsNull => true,
                _ => false,
            };
            let nl = nulls(v, n);
            let mut vals = [false; BATCH];
            let m = clamp(n);
            let mut k: usize = 0;
            while k < m
                invariant
                    k <= m,
                    m == n,
                    n <= BATCH,
                    forall|i: int| 0 <= i < k ==> vals[i] == (nl[i] == want),
                decreases m - k,
            {
                vals[k] = nl[k] == want;
                k = k + 1;
            }
            let r = Arr { vals: [0i64; BATCH], bits: vals, valid: [true; BATCH] };
            Some(Vect::Bools(r))
        },
        UnOp::Neg => {
            if all_null(v) {
                return Some(Vect::Null);
            }
            let x = int_opd(v, n)?;
            let r = match x {
                IntOpd::Lanes(l) => neg_lanes(&l, act, n)?,
                IntOpd::Scalar(k) => {
                    if k == i64::MIN {
                        return None;
                    }
                    Arr { vals: [-k; BATCH], bits: [false; BATCH], valid: [true; BATCH] }
                },
            };
            assert forall|i: int| 0 <= i < n && act[i] implies eval_unary(op, lane(*v, i)) == Ok(
                #[trigger] lane(Vect::Ints(r), i),
            ) by {
                assert(opd_lane(x, i) == lane(*v, i));
            }
            Some(Vect::Ints(r))
        },
        UnOp::Not => {
            let r = match bools_ref(v) {
                Some(x) => {
                    let r = not_bools(x, n);
                    assert forall|i: int| 0 <= i < n implies eval_unary(op, lane(*v, i)) == Ok(
                        #[trigger] blane(r, i),
                    ) by {
                        assert(blane(*x, i) == lane(*v, i));
                    }
                    r
                },
                None => {
                    let x = bools(v)?;
                    let r = not_bools(&x, n);
                    assert forall|i: int| 0 <= i < n implies eval_unary(op, lane(*v, i)) == Ok(
                        #[trigger] blane(r, i),
                    ) by {
                        assert(blane(x, i) == lane(*v, i));
                    }
                    r
                },
            };
            assert forall|i: int| 0 <= i < n && act[i] implies eval_unary(op, lane(*v, i)) == Ok(
                #[trigger] lane(Vect::Bools(r), i),
            ) by {
                assert(eval_unary(op, lane(*v, i)) == Ok(blane(r, i)));
            }
            Some(Vect::Bools(r))
        },
    }
}

/// A strict binary operator over the lanes; `None` if an active lane fails
/// or the operator or operand types have no kernel.
fn vec_strict<'a>(op: BinOp, va: &Vect<'a>, vb: &Vect<'a>, n: usize, act: &[bool; BATCH]) -> (r:
    Option<Vect<'a>>)
    requires
        n <= BATCH,
        vect_wf(*va, n as int),
        vect_wf(*vb, n as int),
    ensures
        r is Some ==> vect_wf(r->Some_0, n as int),
        r is Some ==> forall|i: int|
            0 <= i < n && act[i] ==> eval_binary(op, lane(*va, i), lane(*vb, i)) == Ok(
                #[trigger] lane(r->Some_0, i),
            ),
{
    if all_null(va) || all_null(vb) {
        return Some(Vect::Null);
    }
    if is_arith_exec(op) {
        let xa = int_opd(va, n)?;
        let xb = int_opd(vb, n)?;
        let r = arith_opd(op, &xa, &xb, act, n)?;
        assert forall|i: int| 0 <= i < n && act[i] implies eval_binary(
            op,
            lane(*va, i),
            lane(*vb, i),
        ) == Ok(#[trigger] lane(Vect::Ints(r), i)) by {
            assert(opd_lane(xa, i) == lane(*va, i));
            assert(opd_lane(xb, i) == lane(*vb, i));
            assert(ilane(r, i) == lane(Vect::Ints(r), i));
        }
        Some(Vect::Ints(r))
    } else if is_cmp_exec(op) {
        if is_texty(va) && is_texty(vb) {
            let r = cmp_texts(op, va, vb, n);
            assert forall|i: int| 0 <= i < n && act[i] implies eval_binary(
                op,
                lane(*va, i),
                lane(*vb, i),
            ) == Ok(#[trigger] lane(Vect::Bools(r), i)) by {
                assert(blane(r, i) == lane(Vect::Bools(r), i));
            }
            Some(Vect::Bools(r))
        } else {
            let xa = int_opd(va, n)?;
            let xb = int_opd(vb, n)?;
            let r = cmp_opd(op, &xa, &xb, n);
            assert forall|i: int| 0 <= i < n && act[i] implies eval_binary(
                op,
                lane(*va, i),
                lane(*vb, i),
            ) == Ok(#[trigger] lane(Vect::Bools(r), i)) by {
                assert(opd_lane(xa, i) == lane(*va, i));
                assert(opd_lane(xb, i) == lane(*vb, i));
                assert(blane(r, i) == lane(Vect::Bools(r), i));
            }
            Some(Vect::Bools(r))
        }
    } else {
        None
    }
}

/// `e` over the active lanes of `b`; `None` sends the batch to the per-row
/// path.
pub fn vec_eval<'a>(e: &'a Expr, b: &Batch<'a>, act: &[bool; BATCH], depth: u32) -> (r: Option<
    Vect<'a>,
>)
    requires
        b.wf(),
    ensures
        r is Some ==> holds(*e, *b, *act, r->Some_0),
    decreases e,
{
    if depth == 0 {
        return None;
    }
    match e {
        Expr::Col(c) => {
            let leaf: &'a Leaf = b.leaf;
            if *c < leaf.ncols() {
                let col = leaf.column(*c);
                let r = Vect::Col(col, b.lo);
                assert forall|i: int| 0 <= i < b.n && act[i] implies #[trigger] eval(
                    *e,
                    b.row(i),
                ) == Ok(lane(r, i)) by {
                    lemma_leaf_row_len(leaf, b.lo + i);
                    assert(col.val(b.lo + i) == leaf.entries()[b.lo + i].1[*c as int]);
                }
                Some(r)
            } else {
                None
            }
        },
        Expr::Lit(v) => Some(Vect::Lit(v)),
        Expr::Unary(op, a) => {
            // Operands are borrowed and results returned in place: a lane
            // array is copied only where the compiler must.
            let oa = vec_eval(a, b, act, depth - 1);
            let va = oa.as_ref()?;
            let r = vec_unary(*op, va, b.n, act);
            proof {
                if r is Some {
                    assert forall|i: int| 0 <= i < b.n && act[i] implies #[trigger] eval(
                        *e,
                        b.row(i),
                    ) == Ok(lane(r->Some_0, i)) by {
                        assert(eval(**a, b.row(i)) == Ok(lane(*va, i)));
                    }
                }
            }
            r
        },
        Expr::Binary(op, x, y) => match op {
            BinOp::And | BinOp::Or => {
                // Boolean operands are borrowed; a literal operand runs per
                // row.
                let and = match op {
                    BinOp::And => true,
                    _ => false,
                };
                let oa = vec_eval(x, b, act, depth - 1);
                let va = oa.as_ref()?;
                let fa = bools_ref(va)?;
                let act2 = open_lanes(and, fa, act, b.n);
                let ob = vec_eval(y, b, &act2, depth - 1);
                let vb = ob.as_ref()?;
                let fb = bools_ref(vb)?;
                let k = kleene(and, fa, fb, b.n);
                let r = Vect::Bools(k);
                assert forall|i: int| 0 <= i < b.n && act[i] implies #[trigger] eval(
                    *e,
                    b.row(i),
                ) == Ok(lane(r, i)) by {
                    assert(eval(**x, b.row(i)) == Ok(lane(*va, i)));
                    assert(blane(*fa, i) == lane(*va, i));
                    assert(blane(k, i) == lane(r, i));
                    if act2[i] {
                        assert(eval(**y, b.row(i)) == Ok(lane(*vb, i)));
                        assert(blane(*fb, i) == lane(*vb, i));
                    }
                }
                Some(r)
            },
            _ => {
                let oa = vec_eval(x, b, act, depth - 1);
                let va = oa.as_ref()?;
                let ob = vec_eval(y, b, act, depth - 1);
                let vb = ob.as_ref()?;
                let r = vec_strict(*op, va, vb, b.n, act);
                proof {
                    if r is Some {
                        assert forall|i: int| 0 <= i < b.n && act[i] implies #[trigger] eval(
                            *e,
                            b.row(i),
                        ) == Ok(lane(r->Some_0, i)) by {
                            assert(eval(**x, b.row(i)) == Ok(lane(*va, i)));
                            assert(eval(**y, b.row(i)) == Ok(lane(*vb, i)));
                        }
                    }
                }
                r
            },
        },
    }
}

/// Whether each lane of `f` is TRUE.
fn true_lanes(f: &Bools, n: usize) -> (r: [bool; BATCH])
    requires
        n <= BATCH,
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] r[i] == (f.valid[i] && f.bits[i]),
{
    let mut keep = [false; BATCH];
    let n = clamp(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= BATCH,
            forall|i: int| 0 <= i < k ==> keep[i] == (f.valid[i] && f.bits[i]),
        decreases n - k,
    {
        keep[k] = f.valid[k] & f.bits[k];
        k = k + 1;
    }
    keep
}

/// The WHERE predicate over all lanes of `b`: `keep[i]` is whether row `i`
/// passes. `None` sends the batch to the per-row path.
pub fn vec_keep<'a>(pred: &'a Expr, b: &Batch<'a>) -> (r: Option<[bool; BATCH]>)
    requires
        b.wf(),
    ensures
        r is Some ==> forall|i: int|
            0 <= i < b.n ==> pred_holds(Some(*pred), b.row(i)) == Ok(#[trigger] r->Some_0[i]),
{
    let all = [true; BATCH];
    let ov = vec_eval(pred, b, &all, VEC_DEPTH);
    let v = ov.as_ref()?;
    match bools_ref(v) {
        Some(f) => {
            let keep = true_lanes(f, b.n);
            assert forall|i: int| 0 <= i < b.n implies pred_holds(Some(*pred), b.row(i)) == Ok(
                #[trigger] keep[i],
            ) by {
                assert(all[i]);
                assert(eval(*pred, b.row(i)) == Ok(lane(*v, i)));
                assert(blane(*f, i) == lane(*v, i));
                lemma_ptest_eval(*pred, b.row(i), true);
            }
            Some(keep)
        },
        None => {
            let f = bools(v)?;
            let keep = true_lanes(&f, b.n);
            assert forall|i: int| 0 <= i < b.n implies pred_holds(Some(*pred), b.row(i)) == Ok(
                #[trigger] keep[i],
            ) by {
                assert(all[i]);
                assert(eval(*pred, b.row(i)) == Ok(lane(*v, i)));
                assert(blane(f, i) == lane(*v, i));
                lemma_ptest_eval(*pred, b.row(i), true);
            }
            Some(keep)
        },
    }
}

/// Each expression of `args` over the active lanes of `b`, into `out`.
pub fn vec_args<'a>(
    args: &'a Vec<Expr>,
    b: &Batch<'a>,
    act: &[bool; BATCH],
    out: &mut Vec<Vect<'a>>,
) -> (ok: bool)
    requires
        b.wf(),
    ensures
        ok ==> final(out).len() == args.len(),
        ok ==> forall|k: int|
            0 <= k < args.len() ==> #[trigger] holds(args[k], *b, *act, final(out)[k]),
{
    out.clear();
    let mut k: usize = 0;
    while k < args.len()
        invariant
            b.wf(),
            k <= args.len(),
            out.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] holds(args[j], *b, *act, out[j]),
        decreases args.len() - k,
    {
        match vec_eval(&args[k], b, act, VEC_DEPTH) {
            Some(v) => out.push(v),
            None => return false,
        }
        k = k + 1;
    }
    true
}

/// Whether the scan has at least `k` rows.
pub fn rows_at_least(slices: &[LeafSlice], k: usize) -> (r: bool)
    requires
        forall|i: int| 0 <= i < slices@.len() ==> (#[trigger] slices@[i]).wf(),
    ensures
        r == (slices_entries(slices@).len() >= k),
{
    if k == 0 {
        return true;
    }
    let mut acc: usize = 0;
    let mut i: usize = 0;
    assert(slices@.take(0) =~= Seq::<LeafSlice>::empty());
    while i < slices.len()
        invariant
            i <= slices@.len(),
            forall|j: int| 0 <= j < slices@.len() ==> (#[trigger] slices@[j]).wf(),
            acc == slices_entries(slices@.take(i as int)).len(),
            acc < k,
        decreases slices.len() - i,
    {
        let s = &slices[i];
        let m = s.end - s.start;
        proof {
            assert(slices@.take(i + 1).drop_last() =~= slices@.take(i as int));
            assert(slices@.take(i + 1).last() == slices@[i as int]);
            assert(slices_entries(slices@.take(i + 1)).len() == acc + m);
            assert(slices@.take(i + 1) + slices@.skip(i + 1) =~= slices@);
            lemma_slices_entries_concat(slices@.take(i + 1), slices@.skip(i + 1));
        }
        if m >= k - acc {
            return true;
        }
        acc = acc + m;
        i += 1;
    }
    assert(slices@.take(i as int) =~= slices@);
    false
}

/// Lane `i` of the first `nk` operands, as a row.
pub struct LaneRow<'a, 'b> {
    pub vs: &'b Vec<Vect<'a>>,
    pub i: usize,
    pub n: Ghost<usize>,
    pub nk: usize,
}

impl<'a, 'b> RowView for LaneRow<'a, 'b> {
    open spec fn wf(&self) -> bool {
        &&& self.nk <= self.vs@.len()
        &&& self.i < self.n@ <= BATCH
        &&& forall|k: int| 0 <= k < self.vs@.len() ==> vect_wf(#[trigger] self.vs@[k], self.n@ as int)
    }

    open spec fn row(&self) -> Seq<Val> {
        lane_row(self.vs@, self.i as int).take(self.nk as int)
    }

    fn ncols(&self) -> (n: usize) {
        self.nk
    }

    // A group lookup reads each key lane for the hash and again for
    // equality. Let both loops access the borrowed lane directly.
    #[inline(always)]
    fn col(&self, c: usize) -> (v: ValRef<'_>) {
        lane_ref(&self.vs[c], self.i, self.n)
    }
}

/// Lane `i` of each operand.
pub open spec fn lane_row<'a>(vs: Seq<Vect<'a>>, i: int) -> Seq<Val> {
    Seq::new(vs.len(), |k: int| lane(vs[k], i))
}

/// On an active lane, the argument list evaluates to the lanes.
pub proof fn lemma_eval_list_lanes<'a>(
    args: Seq<Expr>,
    vs: Seq<Vect<'a>>,
    b: Batch<'a>,
    act: [bool; BATCH],
    i: int,
)
    requires
        vs.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> #[trigger] holds(args[k], b, act, vs[k]),
        0 <= i < b.n,
        act[i],
    ensures
        eval_list(args, b.row(i)) == Ok(lane_row(vs, i)),
    decreases args.len(),
{
    if args.len() == 0 {
        assert(lane_row(vs, i) =~= Seq::empty());
    } else {
        let n = args.len() - 1;
        assert forall|k: int| 0 <= k < n implies #[trigger] holds(
            args.drop_last()[k],
            b,
            act,
            vs.drop_last()[k],
        ) by {
            assert(holds(args[k], b, act, vs[k]));
        }
        lemma_eval_list_lanes(args.drop_last(), vs.drop_last(), b, act, i);
        assert(holds(args[n], b, act, vs[n]));
        assert(eval(args.last(), b.row(i)) == Ok(lane(vs[n], i)));
        assert(lane_row(vs, i) =~= lane_row(vs.drop_last(), i).push(lane(vs[n], i)));
    }
}

} // verus!
