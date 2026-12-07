use clank_spec::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Concat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    IsNull,
    IsNotNull,
}

/// Scalar expression over a row (`Col(i)` is the i-th column of the row).
pub enum Expr {
    Col(usize),
    Lit(Value),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalError {
    Overflow,
    DivByZero,
    TypeMismatch,
    BadColumn,
    /// The memory budget refused an allocation (never produced by the
    /// spec; an executor may return it in place of any result).
    OutOfMemory,
}

pub open spec fn i64_ok(x: int) -> bool {
    i64::MIN <= x <= i64::MAX
}

pub open spec fn abs(x: int) -> int {
    if x < 0 {
        -x
    } else {
        x
    }
}

/// Division truncating toward zero (SQL / C semantics). Requires b != 0.
pub open spec fn tdiv(a: int, b: int) -> int {
    let q = abs(a) / abs(b);
    if (a < 0) == (b < 0) {
        q
    } else {
        -q
    }
}

/// Remainder with the sign of the dividend.
pub open spec fn trem(a: int, b: int) -> int {
    a - b * tdiv(a, b)
}

pub open spec fn checked(x: int) -> Result<Val, EvalError> {
    if i64_ok(x) {
        Ok(Val::Int(x as i64))
    } else {
        Err(EvalError::Overflow)
    }
}

pub open spec fn arith(op: BinOp, a: i64, b: i64) -> Result<Val, EvalError> {
    match op {
        BinOp::Add => checked(a + b),
        BinOp::Sub => checked(a - b),
        BinOp::Mul => checked(a * b),
        BinOp::Div => if b == 0 {
            Err(EvalError::DivByZero)
        } else {
            checked(tdiv(a as int, b as int))
        },
        BinOp::Rem => if b == 0 {
            Err(EvalError::DivByZero)
        } else {
            checked(trem(a as int, b as int))
        },
        _ => Err(EvalError::TypeMismatch),
    }
}

/// Lexicographic byte-string comparison: -1, 0, 1.
pub open spec fn bytes_cmp(a: Seq<u8>, b: Seq<u8>) -> int
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() == 0 {
            0
        } else {
            -1
        }
    } else if b.len() == 0 {
        1
    } else if a[0] < b[0] {
        -1
    } else if a[0] > b[0] {
        1
    } else {
        bytes_cmp(a.drop_first(), b.drop_first())
    }
}

pub open spec fn int_cmp(a: int, b: int) -> int {
    if a < b {
        -1
    } else if a == b {
        0
    } else {
        1
    }
}

/// Comparison of two non-null values; None = incomparable types.
pub open spec fn val_cmp(a: Val, b: Val) -> Option<int> {
    match (a, b) {
        (Val::Int(x), Val::Int(y)) => Some(int_cmp(x as int, y as int)),
        (Val::Text(x), Val::Text(y)) => Some(bytes_cmp(x, y)),
        (Val::Bool(x), Val::Bool(y)) => Some(int_cmp(if x { 1 } else { 0 }, if y { 1 } else { 0 })),
        _ => None,
    }
}

pub open spec fn is_cmp(op: BinOp) -> bool {
    op == BinOp::Eq || op == BinOp::Ne || op == BinOp::Lt || op == BinOp::Le || op == BinOp::Gt
        || op == BinOp::Ge
}

pub open spec fn is_arith(op: BinOp) -> bool {
    op == BinOp::Add || op == BinOp::Sub || op == BinOp::Mul || op == BinOp::Div || op
        == BinOp::Rem
}

pub open spec fn cmp_holds(op: BinOp, c: int) -> bool {
    match op {
        BinOp::Eq => c == 0,
        BinOp::Ne => c != 0,
        BinOp::Lt => c < 0,
        BinOp::Le => c <= 0,
        BinOp::Gt => c > 0,
        BinOp::Ge => c >= 0,
        _ => false,
    }
}

/// Strict (non-short-circuit) binary operators: NULL in, NULL out.
pub open spec fn eval_binary(op: BinOp, a: Val, b: Val) -> Result<Val, EvalError> {
    if a is Null || b is Null {
        Ok(Val::Null)
    } else if is_arith(op) {
        match (a, b) {
            (Val::Int(x), Val::Int(y)) => arith(op, x, y),
            _ => Err(EvalError::TypeMismatch),
        }
    } else if is_cmp(op) {
        match val_cmp(a, b) {
            Some(c) => Ok(Val::Bool(cmp_holds(op, c))),
            None => Err(EvalError::TypeMismatch),
        }
    } else if op == BinOp::Concat {
        match (a, b) {
            (Val::Text(x), Val::Text(y)) => Ok(Val::Text(x + y)),
            _ => Err(EvalError::TypeMismatch),
        }
    } else {
        Err(EvalError::TypeMismatch)
    }
}

pub open spec fn eval_unary(op: UnOp, v: Val) -> Result<Val, EvalError> {
    match op {
        UnOp::IsNull => Ok(Val::Bool(v is Null)),
        UnOp::IsNotNull => Ok(Val::Bool(!(v is Null))),
        UnOp::Neg => match v {
            Val::Null => Ok(Val::Null),
            Val::Int(x) => checked(-(x as int)),
            _ => Err(EvalError::TypeMismatch),
        },
        UnOp::Not => match v {
            Val::Null => Ok(Val::Null),
            Val::Bool(b) => Ok(Val::Bool(!b)),
            _ => Err(EvalError::TypeMismatch),
        },
    }
}

/// THE semantics of expressions. Operands are evaluated left to right and
/// the first error wins, except that AND and OR absorb as the spec's do
/// (`clank_spec::plan::and`): a decisive operand (FALSE for AND, TRUE for
/// OR) decides, also when the other one fails; the right operand is not
/// evaluated after a decisive left one. Otherwise SQL three-valued logic.
pub open spec fn eval(e: Expr, row: Seq<Val>) -> Result<Val, EvalError>
    decreases e,
{
    match e {
        Expr::Col(i) => if i < row.len() {
            Ok(row[i as int])
        } else {
            Err(EvalError::BadColumn)
        },
        Expr::Lit(v) => Ok(v@),
        Expr::Unary(op, a) => match eval(*a, row) {
            Err(x) => Err(x),
            Ok(v) => eval_unary(op, v),
        },
        Expr::Binary(op, a, b) => {
            if op == BinOp::And {
                match eval(*a, row) {
                    Err(x) => match eval(*b, row) {
                        Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
                        _ => Err(x),
                    },
                    Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
                    Ok(Val::Bool(true)) => match eval(*b, row) {
                        Err(x) => Err(x),
                        Ok(Val::Bool(y)) => Ok(Val::Bool(y)),
                        Ok(Val::Null) => Ok(Val::Null),
                        Ok(_) => Err(EvalError::TypeMismatch),
                    },
                    Ok(Val::Null) => match eval(*b, row) {
                        Err(x) => Err(x),
                        Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
                        Ok(Val::Bool(true)) => Ok(Val::Null),
                        Ok(Val::Null) => Ok(Val::Null),
                        Ok(_) => Err(EvalError::TypeMismatch),
                    },
                    Ok(_) => match eval(*b, row) {
                        Ok(Val::Bool(false)) => Ok(Val::Bool(false)),
                        _ => Err(EvalError::TypeMismatch),
                    },
                }
            } else if op == BinOp::Or {
                match eval(*a, row) {
                    Err(x) => match eval(*b, row) {
                        Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
                        _ => Err(x),
                    },
                    Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
                    Ok(Val::Bool(false)) => match eval(*b, row) {
                        Err(x) => Err(x),
                        Ok(Val::Bool(y)) => Ok(Val::Bool(y)),
                        Ok(Val::Null) => Ok(Val::Null),
                        Ok(_) => Err(EvalError::TypeMismatch),
                    },
                    Ok(Val::Null) => match eval(*b, row) {
                        Err(x) => Err(x),
                        Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
                        Ok(Val::Bool(false)) => Ok(Val::Null),
                        Ok(Val::Null) => Ok(Val::Null),
                        Ok(_) => Err(EvalError::TypeMismatch),
                    },
                    Ok(_) => match eval(*b, row) {
                        Ok(Val::Bool(true)) => Ok(Val::Bool(true)),
                        _ => Err(EvalError::TypeMismatch),
                    },
                }
            } else {
                match eval(*a, row) {
                    Err(x) => Err(x),
                    Ok(va) => match eval(*b, row) {
                        Err(x) => Err(x),
                        Ok(vb) => eval_binary(op, va, vb),
                    },
                }
            }
        },
    }
}

pub open spec fn result_view(r: Result<Value, EvalError>) -> Result<Val, EvalError> {
    match r {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

// ===================================================================
// Verified evaluator
// ===================================================================

/// The evaluator's value carrier: a `Value` whose text may be *borrowed*
/// (from a literal, a materialized row, or a leaf's text column) instead of
/// copied. Its meaning is `Val`, exactly like `Value`.
pub enum ValRef<'a> {
    Null,
    Int(i64),
    Bool(bool),
    /// Borrowed text.
    Bytes(&'a [u8]),
    /// Text computed by the expression (e.g. by `||`).
    Owned(Vec<u8>),
}

impl<'a> View for ValRef<'a> {
    type V = Val;

    open spec fn view(&self) -> Val {
        match self {
            ValRef::Null => Val::Null,
            ValRef::Int(i) => Val::Int(*i),
            ValRef::Bool(b) => Val::Bool(*b),
            ValRef::Bytes(s) => Val::Text(s@),
            ValRef::Owned(v) => Val::Text(v@),
        }
    }
}

pub open spec fn result_ref_view<'a>(r: Result<ValRef<'a>, EvalError>) -> Result<Val, EvalError> {
    match r {
        Ok(v) => Ok(v@),
        Err(e) => Err(e),
    }
}

/// A row the evaluator can read column by column. `row()` is the spec row
/// the expression semantics (`eval`) is evaluated over; `col(c)` must return
/// exactly its `c`-th value. Implementations decide how (and whether) to
/// materialize: the leaf implementation reads straight out of the columnar
/// vectors and borrows text.
pub trait RowView {
    spec fn wf(&self) -> bool;

    spec fn row(&self) -> Seq<Val>;

    fn ncols(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.row().len(),
    ;

    fn col(&self, c: usize) -> (v: ValRef<'_>)
        requires
            self.wf(),
            c < self.row().len(),
        ensures
            v@ == self.row()[c as int],
    ;
}

/// A materialized row (`&[Value]`) as a `RowView`.
pub struct ValuesRow<'a> {
    pub vals: &'a [Value],
}

pub open spec fn values_view(s: Seq<Value>) -> Seq<Val> {
    s.map_values(|v: Value| v@)
}

impl<'a> RowView for ValuesRow<'a> {
    open spec fn wf(&self) -> bool {
        true
    }

    open spec fn row(&self) -> Seq<Val> {
        values_view(self.vals@)
    }

    fn ncols(&self) -> (n: usize) {
        self.vals.len()
    }

    fn col(&self, c: usize) -> (v: ValRef<'_>) {
        value_ref(&self.vals[c])
    }
}

/// Borrow a `Value` as a `ValRef` (no copy).
pub fn value_ref<'a>(v: &'a Value) -> (r: ValRef<'a>)
    ensures
        r@ == v@,
{
    match v {
        Value::Null => ValRef::Null,
        Value::Int(i) => ValRef::Int(*i),
        Value::Text(t) => ValRef::Bytes(t.as_slice()),
        Value::Bool(b) => ValRef::Bool(*b),
    }
}

/// An owned copy of a borrowed value.
pub fn ref_value(v: &ValRef<'_>) -> (r: Value)
    ensures
        r@ == v@,
{
    match v {
        ValRef::Null => Value::Null,
        ValRef::Int(i) => Value::Int(*i),
        ValRef::Bool(b) => Value::Bool(*b),
        ValRef::Bytes(s) => Value::Text(vstd::slice::slice_to_vec(s)),
        ValRef::Owned(t) => Value::Text(vstd::slice::slice_to_vec(t.as_slice())),
    }
}

/// Materialize a `ValRef` as an owned `Value` (copies borrowed text).
pub fn to_value(v: ValRef<'_>) -> (r: Value)
    ensures
        r@ == v@,
{
    match v {
        ValRef::Null => Value::Null,
        ValRef::Int(i) => Value::Int(i),
        ValRef::Bool(b) => Value::Bool(b),
        ValRef::Bytes(s) => Value::Text(vstd::slice::slice_to_vec(s)),
        ValRef::Owned(t) => Value::Text(t),
    }
}

pub(crate) fn is_null_ref(v: &ValRef<'_>) -> (b: bool)
    ensures
        b == (v@ is Null),
{
    match v {
        ValRef::Null => true,
        _ => false,
    }
}

/// The bytes of a text value.
pub(crate) fn text_of<'b>(v: &'b ValRef<'_>) -> (r: Option<&'b [u8]>)
    ensures
        (v@ is Text) == (r is Some),
        r is Some ==> r->Some_0@ == v@->Text_0,
{
    match v {
        ValRef::Bytes(s) => Some(*s),
        ValRef::Owned(t) => Some(t.as_slice()),
        _ => None,
    }
}

// ---- text ----

proof fn lemma_bytes_cmp_skip(a: Seq<u8>, b: Seq<u8>, k: int)
    requires
        0 <= k < a.len(),
        k < b.len(),
    ensures
        a.skip(k).len() > 0 && b.skip(k).len() > 0,
        a.skip(k)[0] == a[k] && b.skip(k)[0] == b[k],
        a.skip(k).drop_first() == a.skip(k + 1),
        b.skip(k).drop_first() == b.skip(k + 1),
{
    assert(a.skip(k).drop_first() =~= a.skip(k + 1));
    assert(b.skip(k).drop_first() =~= b.skip(k + 1));
}

/// The bytes of `s` as a big-endian number.
pub open spec fn be(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        be(s.drop_last()) * 256 + s.last()
    }
}

/// The first `m` bytes decide, unless they are equal.
proof fn lemma_bytes_cmp_split(s: Seq<u8>, t: Seq<u8>, m: int)
    requires
        0 <= m <= s.len(),
        m <= t.len(),
    ensures
        bytes_cmp(s, t) == if bytes_cmp(s.take(m), t.take(m)) != 0 {
            bytes_cmp(s.take(m), t.take(m))
        } else {
            bytes_cmp(s.skip(m), t.skip(m))
        },
    decreases m,
{
    if m == 0 {
        assert(s.skip(0) =~= s);
        assert(t.skip(0) =~= t);
    } else {
        assert(s.take(m)[0] == s[0] && t.take(m)[0] == t[0]);
        if s[0] == t[0] {
            lemma_bytes_cmp_split(s.drop_first(), t.drop_first(), m - 1);
            assert(s.drop_first().take(m - 1) =~= s.take(m).drop_first());
            assert(t.drop_first().take(m - 1) =~= t.take(m).drop_first());
            assert(s.drop_first().skip(m - 1) =~= s.skip(m));
            assert(t.drop_first().skip(m - 1) =~= t.skip(m));
        }
    }
}

/// On byte strings of one length, the big-endian numbers compare as the
/// strings do.
proof fn lemma_be_cmp(s: Seq<u8>, t: Seq<u8>)
    requires
        s.len() == t.len(),
    ensures
        int_cmp(be(s), be(t)) == bytes_cmp(s, t),
    decreases s.len(),
{
    let n = s.len();
    if n > 0 {
        lemma_be_cmp(s.drop_last(), t.drop_last());
        lemma_bytes_cmp_split(s, t, n - 1);
        assert(s.take(n - 1) =~= s.drop_last());
        assert(t.take(n - 1) =~= t.drop_last());
        let x = s.skip(n - 1);
        let y = t.skip(n - 1);
        let e = Seq::<u8>::empty();
        assert(x.len() == 1 && x[0] == s.last());
        assert(y.len() == 1 && y[0] == t.last());
        assert(x.drop_first() =~= e);
        assert(y.drop_first() =~= e);
        assert(bytes_cmp(e, e) == 0);
        assert(bytes_cmp(x, y) == int_cmp(s.last() as int, t.last() as int));
    }
}

proof fn lemma_be_take(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        be(s.take(k + 1)) == be(s.take(k)) * 256 + s[k],
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));
}

/// Eight bytes as a big-endian word.
#[inline(always)]
fn word8(c: &[u8]) -> (w: u64)
    requires
        c@.len() == 8,
    ensures
        w as int == be(c@),
{
    proof {
        assert(c@.take(0) =~= Seq::<u8>::empty());
        assert(c@.take(8) =~= c@);
        lemma_be_take(c@, 0);
        lemma_be_take(c@, 1);
        lemma_be_take(c@, 2);
        lemma_be_take(c@, 3);
        lemma_be_take(c@, 4);
        lemma_be_take(c@, 5);
        lemma_be_take(c@, 6);
        lemma_be_take(c@, 7);
    }
    let w = c[0] as u64;
    assert(w < 0x100);
    let w = w * 256 + c[1] as u64;
    assert(w < 0x1_0000);
    let w = w * 256 + c[2] as u64;
    assert(w < 0x100_0000);
    let w = w * 256 + c[3] as u64;
    assert(w < 0x1_0000_0000);
    let w = w * 256 + c[4] as u64;
    assert(w < 0x100_0000_0000);
    let w = w * 256 + c[5] as u64;
    assert(w < 0x1_0000_0000_0000);
    let w = w * 256 + c[6] as u64;
    assert(w < 0x100_0000_0000_0000);
    w * 256 + c[7] as u64
}

/// Lexicographic byte comparison, proven equal to `bytes_cmp`. It compares
/// eight bytes at a time as big-endian words, then the rest byte by byte.
pub fn bytes_cmp_exec(a: &[u8], b: &[u8]) -> (c: i8)
    ensures
        c as int == bytes_cmp(a@, b@),
{
    let n = if a.len() <= b.len() {
        a.len()
    } else {
        b.len()
    };
    let mut k: usize = 0;
    proof {
        assert(a@.skip(0) =~= a@);
        assert(b@.skip(0) =~= b@);
    }
    while n - k >= 8
        invariant
            k <= n,
            n <= a@.len(),
            n <= b@.len(),
            n == a@.len() || n == b@.len(),
            bytes_cmp(a@, b@) == bytes_cmp(a@.skip(k as int), b@.skip(k as int)),
        decreases n - k,
    {
        let wa = word8(&a[k..k + 8]);
        let wb = word8(&b[k..k + 8]);
        proof {
            let s = a@.skip(k as int);
            let t = b@.skip(k as int);
            lemma_bytes_cmp_split(s, t, 8);
            assert(s.take(8) =~= a@.subrange(k as int, k + 8));
            assert(t.take(8) =~= b@.subrange(k as int, k + 8));
            assert(s.skip(8) =~= a@.skip(k + 8));
            assert(t.skip(8) =~= b@.skip(k + 8));
            lemma_be_cmp(a@.subrange(k as int, k + 8), b@.subrange(k as int, k + 8));
        }
        if wa < wb {
            return -1;
        }
        if wa > wb {
            return 1;
        }
        k += 8;
    }
    while k < n
        invariant
            k <= n,
            n <= a@.len(),
            n <= b@.len(),
            n == a@.len() || n == b@.len(),
            bytes_cmp(a@, b@) == bytes_cmp(a@.skip(k as int), b@.skip(k as int)),
        decreases n - k,
    {
        proof {
            lemma_bytes_cmp_skip(a@, b@, k as int);
        }
        let x = a[k];
        let y = b[k];
        if x < y {
            return -1;
        }
        if x > y {
            return 1;
        }
        k += 1;
    }
    assert(a@.skip(k as int).len() == a@.len() - k);
    assert(b@.skip(k as int).len() == b@.len() - k);
    if a.len() == b.len() {
        0
    } else if a.len() < b.len() {
        -1
    } else {
        1
    }
}

/// `x ++ y`.
fn concat_bytes(x: &[u8], y: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == x@ + y@,
{
    let mut r = vstd::slice::slice_to_vec(x);
    let mut i: usize = 0;
    while i < y.len()
        invariant
            i <= y@.len(),
            r@ == x@ + y@.subrange(0, i as int),
        decreases y.len() - i,
    {
        r.push(y[i]);
        i += 1;
        assert(r@ =~= x@ + y@.subrange(0, i as int));
    }
    assert(y@.subrange(0, y@.len() as int) =~= y@);
    r
}

// ---- integer arithmetic ----

pub open spec fn int_result_view(r: Result<i64, EvalError>) -> Result<Val, EvalError> {
    match r {
        Ok(v) => Ok(Val::Int(v)),
        Err(e) => Err(e),
    }
}

/// |x| as u64 (exact: |i64::MIN| = 2^63 fits).
fn abs_u64(x: i64) -> (r: u64)
    ensures
        r as int == abs(x as int),
        r <= 0x8000_0000_0000_0000u64,
{
    if x < 0 {
        (0i128 - x as i128) as u64
    } else {
        x as u64
    }
}

proof fn lemma_div_mag(ax: int, ay: int)
    requires
        0 <= ax,
        0 < ay,
    ensures
        0 <= ax / ay <= ax,
        0 <= ax % ay < ay,
        ax == ay * (ax / ay) + ax % ay,
{
    vstd::arithmetic::div_mod::lemma_div_basics_4(ax, ay);
    vstd::arithmetic::div_mod::lemma_div_basics_5(ax, ay);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(ax, ay);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ax, ay);
}

/// The truncated remainder is the magnitude remainder with the dividend's
/// sign.
proof fn lemma_trem(x: int, y: int)
    requires
        y != 0,
    ensures
        trem(x, y) == (if x < 0 {
            -(abs(x) % abs(y))
        } else {
            abs(x) % abs(y)
        }),
{
    let ax = abs(x);
    let ay = abs(y);
    let q = ax / ay;
    let m = ax % ay;
    lemma_div_mag(ax, ay);
    assert(ax == ay * q + m);
    if x < 0 {
        if y < 0 {
            assert(tdiv(x, y) == q);
            assert(y * q == -(ay * q)) by (nonlinear_arith)
                requires
                    y == -ay,
            ;
        } else {
            assert(tdiv(x, y) == -q);
            assert(y * (-q) == -(ay * q)) by (nonlinear_arith)
                requires
                    y == ay,
            ;
        }
    } else {
        if y < 0 {
            assert(tdiv(x, y) == -q);
            assert(y * (-q) == ay * q) by (nonlinear_arith)
                requires
                    y == -ay,
            ;
        } else {
            assert(tdiv(x, y) == q);
        }
    }
}

/// Truncated division; overflow only for i64::MIN / -1.
fn div_exec(x: i64, y: i64) -> (r: Result<i64, EvalError>)
    requires
        y != 0,
    ensures
        int_result_view(r) == checked(tdiv(x as int, y as int)),
{
    let ax = abs_u64(x);
    let ay = abs_u64(y);
    let q = ax / ay;
    proof {
        lemma_div_mag(ax as int, ay as int);
    }
    if (x < 0) == (y < 0) {
        assert(tdiv(x as int, y as int) == q as int);
        if q <= 0x7fff_ffff_ffff_ffffu64 {
            Ok(q as i64)
        } else {
            Err(EvalError::Overflow)
        }
    } else {
        assert(tdiv(x as int, y as int) == -(q as int));
        Ok((0i128 - q as i128) as i64)
    }
}

/// Truncated remainder; never overflows (i64::MIN % -1 == 0).
fn rem_exec(x: i64, y: i64) -> (r: i64)
    requires
        y != 0,
    ensures
        r as int == trem(x as int, y as int),
{
    let ax = abs_u64(x);
    let ay = abs_u64(y);
    let m = ax % ay;
    proof {
        lemma_div_mag(ax as int, ay as int);
        lemma_trem(x as int, y as int);
    }
    if x < 0 {
        (0i128 - m as i128) as i64
    } else {
        m as i64
    }
}

pub fn arith_exec(op: BinOp, x: i64, y: i64) -> (r: Result<i64, EvalError>)
    ensures
        int_result_view(r) == arith(op, x, y),
{
    match op {
        BinOp::Add => match x.checked_add(y) {
            Some(v) => Ok(v),
            None => Err(EvalError::Overflow),
        },
        BinOp::Sub => match x.checked_sub(y) {
            Some(v) => Ok(v),
            None => Err(EvalError::Overflow),
        },
        BinOp::Mul => match x.checked_mul(y) {
            Some(v) => Ok(v),
            None => Err(EvalError::Overflow),
        },
        BinOp::Div => {
            if y == 0 {
                Err(EvalError::DivByZero)
            } else {
                div_exec(x, y)
            }
        },
        BinOp::Rem => {
            if y == 0 {
                Err(EvalError::DivByZero)
            } else {
                let r = rem_exec(x, y);
                assert(i64_ok(trem(x as int, y as int)));
                Ok(r)
            }
        },
        _ => Err(EvalError::TypeMismatch),
    }
}

// ---- comparisons ----

pub open spec fn opt_cmp_view(r: Option<i8>) -> Option<int> {
    match r {
        Some(c) => Some(c as int),
        None => None,
    }
}

pub(crate) fn int_cmp_exec(x: i64, y: i64) -> (c: i8)
    ensures
        c as int == int_cmp(x as int, y as int),
{
    if x < y {
        -1
    } else if x == y {
        0
    } else {
        1
    }
}

/// Comparison of two values; `None` = incomparable types.
fn cmp_ref(a: &ValRef<'_>, b: &ValRef<'_>) -> (r: Option<i8>)
    ensures
        opt_cmp_view(r) == val_cmp(a@, b@),
{
    match a {
        ValRef::Int(x) => match b {
            ValRef::Int(y) => Some(int_cmp_exec(*x, *y)),
            _ => None,
        },
        ValRef::Bool(x) => match b {
            ValRef::Bool(y) => Some(
                int_cmp_exec(
                    if *x {
                        1
                    } else {
                        0
                    },
                    if *y {
                        1
                    } else {
                        0
                    },
                ),
            ),
            _ => None,
        },
        ValRef::Null => None,
        _ => match text_of(a) {
            Some(x) => match text_of(b) {
                Some(y) => Some(bytes_cmp_exec(x, y)),
                None => None,
            },
            None => None,
        },
    }
}

pub(crate) fn cmp_holds_exec(op: BinOp, c: i8) -> (b: bool)
    ensures
        b == cmp_holds(op, c as int),
{
    match op {
        BinOp::Eq => c == 0,
        BinOp::Ne => c != 0,
        BinOp::Lt => c < 0,
        BinOp::Le => c <= 0,
        BinOp::Gt => c > 0,
        BinOp::Ge => c >= 0,
        _ => false,
    }
}

pub fn is_arith_exec(op: BinOp) -> (b: bool)
    ensures
        b == is_arith(op),
{
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => true,
        _ => false,
    }
}

pub fn is_cmp_exec(op: BinOp) -> (b: bool)
    ensures
        b == is_cmp(op),
{
    match op {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
        _ => false,
    }
}

// ---- operators ----

/// Strict binary operators (`eval_binary`).
pub fn binary_ref<'a>(op: BinOp, a: ValRef<'a>, b: ValRef<'a>) -> (r: Result<ValRef<'a>, EvalError>)
    ensures
        result_ref_view(r) == eval_binary(op, a@, b@),
{
    if is_null_ref(&a) || is_null_ref(&b) {
        Ok(ValRef::Null)
    } else if is_arith_exec(op) {
        match a {
            ValRef::Int(x) => match b {
                ValRef::Int(y) => match arith_exec(op, x, y) {
                    Ok(v) => Ok(ValRef::Int(v)),
                    Err(e) => Err(e),
                },
                _ => Err(EvalError::TypeMismatch),
            },
            _ => Err(EvalError::TypeMismatch),
        }
    } else if is_cmp_exec(op) {
        match cmp_ref(&a, &b) {
            Some(c) => Ok(ValRef::Bool(cmp_holds_exec(op, c))),
            None => Err(EvalError::TypeMismatch),
        }
    } else if matches!(op, BinOp::Concat) {
        match text_of(&a) {
            Some(x) => match text_of(&b) {
                Some(y) => Ok(ValRef::Owned(concat_bytes(x, y))),
                None => Err(EvalError::TypeMismatch),
            },
            None => Err(EvalError::TypeMismatch),
        }
    } else {
        Err(EvalError::TypeMismatch)
    }
}

/// Unary operators (`eval_unary`).
pub fn unary_ref<'a>(op: UnOp, v: ValRef<'a>) -> (r: Result<ValRef<'a>, EvalError>)
    ensures
        result_ref_view(r) == eval_unary(op, v@),
{
    match op {
        UnOp::IsNull => Ok(ValRef::Bool(is_null_ref(&v))),
        UnOp::IsNotNull => Ok(ValRef::Bool(!is_null_ref(&v))),
        UnOp::Neg => match v {
            ValRef::Null => Ok(ValRef::Null),
            ValRef::Int(x) => {
                if x == i64::MIN {
                    Err(EvalError::Overflow)
                } else {
                    Ok(ValRef::Int(-x))
                }
            },
            _ => Err(EvalError::TypeMismatch),
        },
        UnOp::Not => match v {
            ValRef::Null => Ok(ValRef::Null),
            ValRef::Bool(b) => Ok(ValRef::Bool(!b)),
            _ => Err(EvalError::TypeMismatch),
        },
    }
}

/// AND (`d` false) or OR (`d` true) after a left operand that fails with
/// `x` or is not a boolean: the right operand decides if it is `d`, else
/// `x` stands. Out of line, so that `eval_in` keeps the size it has without
/// this path, and with it the inlining of its callers.
#[inline(never)]
fn absorb_in<'a, R: RowView>(x: EvalError, d: bool, b: &'a Expr, r: &'a R) -> (res: Result<
    ValRef<'a>,
    EvalError,
>)
    requires
        r.wf(),
    ensures
        result_ref_view(res) == if eval(*b, r.row()) == Ok::<Val, EvalError>(Val::Bool(d)) {
            Ok::<Val, EvalError>(Val::Bool(d))
        } else {
            Err::<Val, EvalError>(x)
        },
    decreases b, 1int,
{
    match eval_in(b, r) {
        Ok(ValRef::Bool(y)) => if y == d {
            Ok(ValRef::Bool(d))
        } else {
            Err(x)
        },
        _ => Err(x),
    }
}

/// THE evaluator: computes `eval` over any `RowView`, reading only the
/// columns the expression references, borrowing text where possible.
pub fn eval_in<'a, R: RowView>(e: &'a Expr, r: &'a R) -> (res: Result<ValRef<'a>, EvalError>)
    requires
        r.wf(),
    ensures
        result_ref_view(res) == eval(*e, r.row()),
    decreases e, 0int,
{
    match e {
        Expr::Col(i) => {
            if *i < r.ncols() {
                Ok(r.col(*i))
            } else {
                Err(EvalError::BadColumn)
            }
        },
        Expr::Lit(v) => Ok(value_ref(v)),
        Expr::Unary(op, a) => match eval_in(a, r) {
            Err(x) => Err(x),
            Ok(va) => unary_ref(*op, va),
        },
        Expr::Binary(op, a, b) => match op {
            BinOp::And => match eval_in(a, r) {
                Err(x) => absorb_in(x, false, b, r),
                Ok(ValRef::Bool(false)) => Ok(ValRef::Bool(false)),
                Ok(ValRef::Bool(true)) => match eval_in(b, r) {
                    Err(x) => Err(x),
                    Ok(ValRef::Bool(y)) => Ok(ValRef::Bool(y)),
                    Ok(ValRef::Null) => Ok(ValRef::Null),
                    Ok(_) => Err(EvalError::TypeMismatch),
                },
                Ok(ValRef::Null) => match eval_in(b, r) {
                    Err(x) => Err(x),
                    Ok(ValRef::Bool(false)) => Ok(ValRef::Bool(false)),
                    Ok(ValRef::Bool(true)) => Ok(ValRef::Null),
                    Ok(ValRef::Null) => Ok(ValRef::Null),
                    Ok(_) => Err(EvalError::TypeMismatch),
                },
                Ok(_) => absorb_in(EvalError::TypeMismatch, false, b, r),
            },
            BinOp::Or => match eval_in(a, r) {
                Err(x) => absorb_in(x, true, b, r),
                Ok(ValRef::Bool(true)) => Ok(ValRef::Bool(true)),
                Ok(ValRef::Bool(false)) => match eval_in(b, r) {
                    Err(x) => Err(x),
                    Ok(ValRef::Bool(y)) => Ok(ValRef::Bool(y)),
                    Ok(ValRef::Null) => Ok(ValRef::Null),
                    Ok(_) => Err(EvalError::TypeMismatch),
                },
                Ok(ValRef::Null) => match eval_in(b, r) {
                    Err(x) => Err(x),
                    Ok(ValRef::Bool(true)) => Ok(ValRef::Bool(true)),
                    Ok(ValRef::Bool(false)) => Ok(ValRef::Null),
                    Ok(ValRef::Null) => Ok(ValRef::Null),
                    Ok(_) => Err(EvalError::TypeMismatch),
                },
                Ok(_) => absorb_in(EvalError::TypeMismatch, true, b, r),
            },
            _ => match eval_in(a, r) {
                Err(x) => Err(x),
                Ok(va) => match eval_in(b, r) {
                    Err(x) => Err(x),
                    Ok(vb) => binary_ref(*op, va, vb),
                },
            },
        },
    }
}

/// Evaluate an expression over a materialized row.
pub fn eval_row(e: &Expr, row: &[Value]) -> (r: Result<Value, EvalError>)
    ensures
        result_view(r) == eval(*e, row@.map_values(|v: Value| v@)),
{
    let rv = ValuesRow { vals: row };
    assert(rv.row() =~= row@.map_values(|v: Value| v@));
    match eval_in(e, &rv) {
        Ok(v) => Ok(to_value(v)),
        Err(x) => Err(x),
    }
}

} // verus!

impl Clone for Expr {
    fn clone(&self) -> Self {
        match self {
            Expr::Col(i) => Expr::Col(*i),
            Expr::Lit(v) => Expr::Lit(v.clone()),
            Expr::Unary(op, a) => Expr::Unary(*op, a.clone()),
            Expr::Binary(op, a, b) => Expr::Binary(*op, a.clone(), b.clone()),
        }
    }
}

impl std::fmt::Debug for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Expr::Col(i) => write!(f, "#{i}"),
            Expr::Lit(v) => write!(f, "{v:?}"),
            Expr::Unary(op, a) => write!(f, "{op:?}({a:?})"),
            Expr::Binary(op, a, b) => write!(f, "{op:?}({a:?}, {b:?})"),
        }
    }
}

impl std::fmt::Display for EvalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            EvalError::Overflow => "integer overflow",
            EvalError::DivByZero => "division by zero",
            EvalError::TypeMismatch => "type mismatch",
            EvalError::BadColumn => "bad column reference",
            EvalError::OutOfMemory => "out of memory",
        })
    }
}

impl std::fmt::Debug for ValRef<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ValRef::Null => write!(f, "Null"),
            ValRef::Int(i) => write!(f, "Int({i})"),
            ValRef::Bool(b) => write!(f, "Bool({b})"),
            ValRef::Bytes(s) => write!(f, "Text({s:?})"),
            ValRef::Owned(v) => write!(f, "Text({v:?})"),
        }
    }
}
