//! The one value order, and the comparators that sorts use.
//!
//! `val_lt` is a strict total order on values: NULL < BOOLEAN < INTEGER <
//! TEXT, false < true, integers by value, and text bytewise (`bytes_cmp`).
//! MIN/MAX, the order of group output and ORDER BY all use it:
//! * `val_order` compares two values in `val_lt`.
//! * `row_order` compares two rows in `row_lt`: the first position where
//!   they differ decides, and a proper prefix comes first. Group output is
//!   sorted with it.
//! * `sort_order` compares two rows in `sort_lt`, the order of ORDER BY: the
//!   first sort key on which the rows differ decides. Under one key
//!   (`key_lt`), NULLs come first or last, and other values follow
//!   `val_lt`, reversed for DESC.
//!
//! Each comparator returns `Ordering` and is proven to match its relation:
//! `Less` exactly when `a` comes before `b`, `Greater` exactly when `b`
//! comes before `a`, and `Equal` exactly when the two are equal (for
//! `sort_order`: equal on every key, `sort_eq`). Each relation is proven
//! irreflexive, transitive and total. std's sorts need this: since Rust
//! 1.81 a sort may panic when its comparator is not a total order.
use crate::expr::*;
use clank_spec::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------- values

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

/// The order on values (see the module doc).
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

/// `val_lt` on borrowed values.
pub fn val_lt_ref(a: &ValRef<'_>, b: &ValRef<'_>) -> (r: bool)
    ensures
        r == val_lt(a@, b@),
{
    match (a, b) {
        (ValRef::Bool(x), ValRef::Bool(y)) => !*x && *y,
        (ValRef::Int(x), ValRef::Int(y)) => *x < *y,
        _ => match (text_of(a), text_of(b)) {
            (Some(x), Some(y)) => bytes_cmp_exec(x, y) < 0,
            _ => rank_ref(a) < rank_ref(b),
        },
    }
}

fn rank_ref(v: &ValRef<'_>) -> (r: u8)
    ensures
        r as int == val_rank(v@),
{
    match v {
        ValRef::Null => 0,
        ValRef::Bool(_) => 1,
        ValRef::Int(_) => 2,
        ValRef::Bytes(_) => 3,
        ValRef::Owned(_) => 3,
    }
}

/// Three-way comparison in `val_lt`.
pub fn val_order(a: &Value, b: &Value) -> (o: Ordering)
    ensures
        (o == Ordering::Less) == val_lt(a@, b@),
        (o == Ordering::Greater) == val_lt(b@, a@),
        (o == Ordering::Equal) == (a@ == b@),
{
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => {
            if *x < *y {
                Ordering::Less
            } else if *x > *y {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        },
        (Value::Text(x), Value::Text(y)) => {
            let c = bytes_cmp_exec(x.as_slice(), y.as_slice());
            proof {
                lemma_bytes_cmp_range(x@, y@);
                lemma_bytes_cmp_antisym(x@, y@);
                if c == 0 {
                    lemma_bytes_cmp_eq(x@, y@);
                }
            }
            if c < 0 {
                Ordering::Less
            } else if c > 0 {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        },
        (Value::Bool(x), Value::Bool(y)) => {
            if !*x && *y {
                Ordering::Less
            } else if *x && !*y {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        },
        _ => {
            let ra = rank_exec(a);
            let rb = rank_exec(b);
            if ra < rb {
                Ordering::Less
            } else if ra > rb {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        },
    }
}

// ---------------------------------------------------------------- rows

/// Lexicographic order on rows: the first position where they differ
/// decides, and a proper prefix comes first.
pub open spec fn row_lt(a: Seq<Val>, b: Seq<Val>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] != b[0] {
        val_lt(a[0], b[0])
    } else {
        row_lt(a.drop_first(), b.drop_first())
    }
}

pub proof fn lemma_row_lt_irrefl(a: Seq<Val>)
    ensures
        !row_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_row_lt_irrefl(a.drop_first());
    }
}

pub proof fn lemma_row_lt_trans(a: Seq<Val>, b: Seq<Val>, c: Seq<Val>)
    requires
        row_lt(a, b),
        row_lt(b, c),
    ensures
        row_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        if a[0] == b[0] && b[0] == c[0] {
            lemma_row_lt_trans(a.drop_first(), b.drop_first(), c.drop_first());
        } else if a[0] != b[0] && b[0] != c[0] {
            lemma_val_lt_trans(a[0], b[0], c[0]);
            lemma_val_lt_irrefl(a[0]);
        }
    }
}

pub proof fn lemma_row_lt_total(a: Seq<Val>, b: Seq<Val>)
    ensures
        row_lt(a, b) || row_lt(b, a) || a == b,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        if a[0] == b[0] {
            lemma_row_lt_total(a.drop_first(), b.drop_first());
            if a.drop_first() == b.drop_first() {
                assert(a =~= seq![a[0]] + a.drop_first());
                assert(b =~= seq![b[0]] + b.drop_first());
            }
        } else {
            lemma_val_lt_total(a[0], b[0]);
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

/// Three-way comparison in `row_lt`.
pub fn row_order(a: &[Value], b: &[Value]) -> (o: Ordering)
    ensures
        (o == Ordering::Less) == row_lt(values_view(a@), values_view(b@)),
        (o == Ordering::Greater) == row_lt(values_view(b@), values_view(a@)),
        (o == Ordering::Equal) == (values_view(a@) == values_view(b@)),
{
    let ghost va = values_view(a@);
    let ghost vb = values_view(b@);
    let n = if a.len() <= b.len() {
        a.len()
    } else {
        b.len()
    };
    let mut i: usize = 0;
    proof {
        assert(va.skip(0) =~= va);
        assert(vb.skip(0) =~= vb);
    }
    while i < n
        invariant
            i <= n,
            n <= a@.len(),
            n <= b@.len(),
            n == a@.len() || n == b@.len(),
            va == values_view(a@),
            vb == values_view(b@),
            forall|j: int| 0 <= j < i ==> va[j] == vb[j],
            row_lt(va, vb) == row_lt(va.skip(i as int), vb.skip(i as int)),
            row_lt(vb, va) == row_lt(vb.skip(i as int), va.skip(i as int)),
        decreases n - i,
    {
        proof {
            assert(va.skip(i as int).drop_first() =~= va.skip(i + 1));
            assert(vb.skip(i as int).drop_first() =~= vb.skip(i + 1));
        }
        let o = val_order(&a[i], &b[i]);
        match o {
            Ordering::Equal => {},
            _ => {
                return o;
            },
        }
        i += 1;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        proof {
            assert(va =~= vb);
        }
        Ordering::Equal
    }
}

// ---------------------------------------------------------------- ORDER BY

/// One ORDER BY term: an output column, DESC, and where NULLs go.
#[derive(Clone, Copy, Debug)]
pub struct SortKey {
    pub col: usize,
    pub desc: bool,
    pub nulls_first: bool,
}

/// `a` before `b` under one sort key: NULLs first or last, the other values
/// in `val_lt`, reversed for DESC.
pub open spec fn key_lt(k: SortKey, a: Val, b: Val) -> bool {
    if a is Null && b is Null {
        false
    } else if a is Null {
        k.nulls_first
    } else if b is Null {
        !k.nulls_first
    } else if k.desc {
        val_lt(b, a)
    } else {
        val_lt(a, b)
    }
}

pub proof fn lemma_key_lt_irrefl(k: SortKey, a: Val)
    ensures
        !key_lt(k, a, a),
{
    lemma_val_lt_irrefl(a);
}

pub proof fn lemma_key_lt_trans(k: SortKey, a: Val, b: Val, c: Val)
    requires
        key_lt(k, a, b),
        key_lt(k, b, c),
    ensures
        key_lt(k, a, c),
{
    if !(a is Null) && !(b is Null) && !(c is Null) {
        if k.desc {
            lemma_val_lt_trans(c, b, a);
        } else {
            lemma_val_lt_trans(a, b, c);
        }
    }
}

pub proof fn lemma_key_lt_total(k: SortKey, a: Val, b: Val)
    ensures
        key_lt(k, a, b) || key_lt(k, b, a) || a == b,
{
    lemma_val_lt_total(a, b);
}

/// Three-way comparison in `key_lt`.
pub fn key_order(k: &SortKey, a: &Value, b: &Value) -> (o: Ordering)
    ensures
        (o == Ordering::Less) == key_lt(*k, a@, b@),
        (o == Ordering::Greater) == key_lt(*k, b@, a@),
        (o == Ordering::Equal) == (a@ == b@),
{
    match (a, b) {
        (Value::Null, Value::Null) => Ordering::Equal,
        (Value::Null, _) => if k.nulls_first {
            Ordering::Less
        } else {
            Ordering::Greater
        },
        (_, Value::Null) => if k.nulls_first {
            Ordering::Greater
        } else {
            Ordering::Less
        },
        _ => if k.desc {
            val_order(b, a)
        } else {
            val_order(a, b)
        },
    }
}

/// `a` before `b` under ORDER BY `keys`: the first key on which the rows
/// differ decides.
pub open spec fn sort_lt(keys: Seq<SortKey>, a: Seq<Val>, b: Seq<Val>) -> bool
    decreases keys.len(),
{
    if keys.len() == 0 {
        false
    } else {
        let k = keys[0];
        if a[k.col as int] != b[k.col as int] {
            key_lt(k, a[k.col as int], b[k.col as int])
        } else {
            sort_lt(keys.drop_first(), a, b)
        }
    }
}

/// `a` and `b` are equal on every sort key: the sort may put them in either
/// order.
pub open spec fn sort_eq(keys: Seq<SortKey>, a: Seq<Val>, b: Seq<Val>) -> bool {
    forall|i: int|
        #![trigger keys[i]]
        0 <= i < keys.len() ==> a[keys[i].col as int] == b[keys[i].col as int]
}

pub proof fn lemma_sort_lt_irrefl(keys: Seq<SortKey>, a: Seq<Val>)
    ensures
        !sort_lt(keys, a, a),
    decreases keys.len(),
{
    if keys.len() > 0 {
        lemma_sort_lt_irrefl(keys.drop_first(), a);
    }
}

pub proof fn lemma_sort_lt_trans(keys: Seq<SortKey>, a: Seq<Val>, b: Seq<Val>, c: Seq<Val>)
    requires
        sort_lt(keys, a, b),
        sort_lt(keys, b, c),
    ensures
        sort_lt(keys, a, c),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let k = keys[0];
        let (x, y, z) = (a[k.col as int], b[k.col as int], c[k.col as int]);
        if x == y && y == z {
            lemma_sort_lt_trans(keys.drop_first(), a, b, c);
        } else if x != y && y != z {
            lemma_key_lt_trans(k, x, y, z);
            lemma_key_lt_irrefl(k, x);
        }
    }
}

/// Exactly one of `a` before `b`, `b` before `a`, and equal on every key.
pub proof fn lemma_sort_lt_total(keys: Seq<SortKey>, a: Seq<Val>, b: Seq<Val>)
    ensures
        sort_lt(keys, a, b) || sort_lt(keys, b, a) || sort_eq(keys, a, b),
        sort_eq(keys, a, b) ==> !sort_lt(keys, a, b),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let k = keys[0];
        let rest = keys.drop_first();
        lemma_sort_lt_total(rest, a, b);
        lemma_key_lt_total(k, a[k.col as int], b[k.col as int]);
        if a[k.col as int] == b[k.col as int] && sort_eq(rest, a, b) {
            assert forall|i: int| 0 <= i < keys.len() implies #[trigger] a[keys[i].col as int]
                == b[keys[i].col as int] by {
                if i > 0 {
                    assert(keys[i] == rest[i - 1]);
                }
            }
        }
        if sort_eq(keys, a, b) {
            assert forall|i: int| 0 <= i < rest.len() implies #[trigger] a[rest[i].col as int]
                == b[rest[i].col as int] by {
                assert(rest[i] == keys[i + 1]);
            }
        }
    }
}

/// Rows equal on every key compare the same way with every other row, so
/// `sort_eq` classes are totally ordered.
pub proof fn lemma_sort_eq_congr(keys: Seq<SortKey>, a: Seq<Val>, b: Seq<Val>, c: Seq<Val>)
    requires
        sort_eq(keys, b, c),
    ensures
        sort_lt(keys, a, b) == sort_lt(keys, a, c),
        sort_lt(keys, b, a) == sort_lt(keys, c, a),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let rest = keys.drop_first();
        assert(b[keys[0].col as int] == c[keys[0].col as int]);
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] b[rest[i].col as int]
            == c[rest[i].col as int] by {
            assert(rest[i] == keys[i + 1]);
        }
        lemma_sort_eq_congr(rest, a, b, c);
    }
}

/// Three-way comparison in `sort_lt`. Every key's column is in both rows.
pub fn sort_order(keys: &[SortKey], a: &[Value], b: &[Value]) -> (o: Ordering)
    requires
        forall|i: int|
            0 <= i < keys@.len() ==> #[trigger] keys@[i].col < a@.len() && keys@[i].col < b@.len(),
    ensures
        (o == Ordering::Less) == sort_lt(keys@, values_view(a@), values_view(b@)),
        (o == Ordering::Greater) == sort_lt(keys@, values_view(b@), values_view(a@)),
        (o == Ordering::Equal) == sort_eq(keys@, values_view(a@), values_view(b@)),
{
    let ghost va = values_view(a@);
    let ghost vb = values_view(b@);
    let ghost ks = keys@;
    let mut i: usize = 0;
    proof {
        assert(ks.skip(0) =~= ks);
        lemma_sort_lt_total(ks, va, vb);
        lemma_sort_lt_total(ks, vb, va);
    }
    while i < keys.len()
        invariant
            i <= keys@.len(),
            ks == keys@,
            va == values_view(a@),
            vb == values_view(b@),
            forall|i: int|
                0 <= i < keys@.len() ==> #[trigger] keys@[i].col < a@.len() && keys@[i].col
                    < b@.len(),
            forall|j: int| 0 <= j < i ==> va[#[trigger] ks[j].col as int] == vb[ks[j].col as int],
            sort_lt(ks, va, vb) == sort_lt(ks.skip(i as int), va, vb),
            sort_lt(ks, vb, va) == sort_lt(ks.skip(i as int), vb, va),
            sort_eq(ks, va, vb) ==> !sort_lt(ks, va, vb),
            sort_eq(ks, vb, va) ==> !sort_lt(ks, vb, va),
        decreases keys@.len() - i,
    {
        proof {
            assert(ks.skip(i as int).drop_first() =~= ks.skip(i + 1));
            assert(ks.skip(i as int)[0] == ks[i as int]);
        }
        let k = &keys[i];
        let o = key_order(k, &a[k.col], &b[k.col]);
        match o {
            Ordering::Equal => {},
            _ => {
                return o;
            },
        }
        i += 1;
    }
    proof {
        assert(sort_eq(ks, va, vb));
    }
    Ordering::Equal
}

/// `sort_order`'s precondition for every two of `rows`, checked at run
/// time: every key's column is in every row.
pub fn keys_fit(keys: &[SortKey], rows: &[Vec<Value>]) -> (b: bool)
    ensures
        b == (forall|r: int, i: int|
            0 <= r < rows@.len() && 0 <= i < keys@.len() ==> #[trigger] keys@[i].col < (
            #[trigger] rows@[r])@.len()),
{
    let mut r: usize = 0;
    while r < rows.len()
        invariant
            r <= rows@.len(),
            forall|q: int, i: int|
                0 <= q < r && 0 <= i < keys@.len() ==> #[trigger] keys@[i].col < (
                #[trigger] rows@[q])@.len(),
        decreases rows@.len() - r,
    {
        let mut i: usize = 0;
        while i < keys.len()
            invariant
                r < rows@.len(),
                i <= keys@.len(),
                forall|q: int, k: int|
                    0 <= q < r && 0 <= k < keys@.len() ==> #[trigger] keys@[k].col < (
                    #[trigger] rows@[q])@.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] keys@[k].col < rows@[r as int]@.len(),
            decreases keys@.len() - i,
        {
            if keys[i].col >= rows[r].len() {
                proof {
                    assert(!(keys@[i as int].col < rows@[r as int]@.len()));
                }
                return false;
            }
            i += 1;
        }
        r += 1;
    }
    true
}

} // verus!
