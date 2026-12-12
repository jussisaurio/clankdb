//! Join, DISTINCT and static totality kernels (verified).
//!
//! Semantics and proven contracts:
//!
//! * `join_spec(L, R, lk, rk, residual, left_outer, w)` is THE semantics of
//!   a join step: a left-to-right nested loop. For each left row `l` (in
//!   order), for each right row `r` (in order) whose key columns match
//!   (`keys_match`: every left key value is non-NULL and equal to the right
//!   key value), evaluate `pred_holds(residual, l ++ r)`. An error is the
//!   result (the first error in (l, r) order wins); TRUE emits `l ++ r`.
//!   With `left_outer`, a left row that emits nothing emits `l ++ NULL^w`.
//!   `ref_join(L, R, on, ..)` is the reference: no keys, the whole ON
//!   condition on every pair.
//! * `probe(&JoinTable::build(R, keys), L, plan)` and `hash_join(L, R, plan)`
//!   return exactly `join_spec(L, R, plan.left_keys, plan.right_keys,
//!   plan.residual, plan.left_outer, plan.right_width)`, errors included.
//!   `JoinTable` carries a type invariant (a CSR bucket index over its
//!   right rows and keys). `probe` has no precondition: a table built on
//!   other keys than `plan.right_keys` is rebuilt (the planner never does
//!   this).
//! * `theorem_join_refines`: split ON into its conjuncts (`conj_spec`, all
//!   ANDs flattened). Some conjuncts are hash keys (`l.y = r.x` column
//!   equalities, `equi_key_spec`). The residual is an AND, of any shape, of
//!   the total non-key conjuncts followed by the other non-key conjuncts,
//!   each group in original order (`plan_resid`). If every pair conforms to
//!   the column types and `ref_join` succeeds, then `join_spec` with those
//!   keys and that residual returns the same rows.
//!   `theorem_planner_join_refines` is the same statement for the residual
//!   built exactly as the planner builds it (`and_all`, left-deep), and
//!   `theorem_and_shape` shows that only the flattened conjunct list of a
//!   predicate matters.
//! * `distinct_rows(rows) == distinct_spec(rows)`: the subsequence of rows
//!   that have no equal row (NULLs compare equal) at an earlier index.
//! * `pred_total(e, types) == pred_total_spec(e, types)` (a static type
//!   check, `sty_spec`), and `theorem_pred_total_sound`: if it holds, then
//!   `pred_holds(Some(e), row)` is `Ok` on every row that conforms to
//!   `types`. The planner uses it to decide which conjuncts may run on more
//!   rows than the reference runs them on.
use crate::expr::*;
#[cfg(verus_keep_ghost)]
use crate::morsel::{
    filter_spec, keep_rows, keep_spec, lemma_keep_len, lemma_keep_none, lemma_keep_one, lemma_keep_rows_all,
    lemma_keep_rows_cat, lemma_keep_split,
};
use crate::select::*;
use clank_spec::*;
use std::alloc::Allocator;
use vstd::prelude::*;

verus! {

/// An equi-join of materialized rows.
#[derive(Clone, Debug)]
pub struct JoinPlan {
    /// `left_keys[i]` (a column of the left rows) is matched against
    /// `right_keys[i]` (a column of the right rows).
    pub left_keys: Vec<usize>,
    pub right_keys: Vec<usize>,
    /// Evaluated over `left ++ right` for key-matching pairs.
    pub residual: Option<Expr>,
    /// LEFT OUTER JOIN: an unmatched left row is padded with NULLs.
    pub left_outer: bool,
    /// Width of right rows (the padding width).
    pub right_width: usize,
}

// ===================================================================
// Join semantics
// ===================================================================

/// Spec view of a sequence of materialized rows.
pub open spec fn rows_of(s: Seq<Vec<Value>>) -> Seq<Seq<Val>> {
    s.map_values(|r: Vec<Value>| r.deep_view())
}

/// Key pair `(a, b)` matches: `l[a]` is non-NULL and equal to `r[b]`.
pub open spec fn key_ok(l: Seq<Val>, r: Seq<Val>, a: usize, b: usize) -> bool {
    &&& a < l.len()
    &&& b < r.len()
    &&& !(l[a as int] is Null)
    &&& l[a as int] == r[b as int]
}

/// Every key pair matches (an empty key list matches every pair).
pub open spec fn keys_match(l: Seq<Val>, r: Seq<Val>, lk: Seq<usize>, rk: Seq<usize>) -> bool {
    &&& lk.len() == rk.len()
    &&& forall|k: int| 0 <= k < lk.len() ==> #[trigger] key_ok(l, r, lk[k], rk[k])
}

/// Whether the pair `(l, r)` is emitted.
pub open spec fn pair_holds(
    l: Seq<Val>,
    r: Seq<Val>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    residual: Option<Expr>,
) -> Result<bool, EvalError> {
    if keys_match(l, r, lk, rk) {
        pred_holds(residual, l + r)
    } else {
        Ok(false)
    }
}

/// The joined rows for one left row `l`, right rows in order; first error
/// wins.
pub open spec fn row_matches(
    l: Seq<Val>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    residual: Option<Expr>,
) -> Result<Seq<Seq<Val>>, EvalError>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Ok(Seq::empty())
    } else {
        match row_matches(l, rs.drop_last(), lk, rk, residual) {
            Err(e) => Err(e),
            Ok(m) => match pair_holds(l, rs.last(), lk, rk, residual) {
                Err(e) => Err(e),
                Ok(true) => Ok(m.push(l + rs.last())),
                Ok(false) => Ok(m),
            },
        }
    }
}

pub open spec fn nulls(w: nat) -> Seq<Val> {
    Seq::new(w, |i: int| Val::Null)
}

/// What a left row contributes: its matches, or (LEFT OUTER, no match) the
/// row padded with `w` NULLs.
pub open spec fn emit(l: Seq<Val>, m: Seq<Seq<Val>>, left_outer: bool, w: nat) -> Seq<Seq<Val>> {
    if left_outer && m.len() == 0 {
        seq![l + nulls(w)]
    } else {
        m
    }
}

/// THE semantics of a join: a left-to-right nested loop over left rows,
/// then right rows; the first error (in (l, r) order) is the result.
pub open spec fn join_spec(
    ls: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    residual: Option<Expr>,
    left_outer: bool,
    w: nat,
) -> Result<Seq<Seq<Val>>, EvalError>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Ok(Seq::empty())
    } else {
        match join_spec(ls.drop_last(), rs, lk, rk, residual, left_outer, w) {
            Err(e) => Err(e),
            Ok(out) => match row_matches(ls.last(), rs, lk, rk, residual) {
                Err(e) => Err(e),
                Ok(m) => Ok(out + emit(ls.last(), m, left_outer, w)),
            },
        }
    }
}

/// The reference join: no keys, the whole ON condition evaluated on every
/// pair.
pub open spec fn ref_join(
    ls: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    on: Expr,
    left_outer: bool,
    w: nat,
) -> Result<Seq<Seq<Val>>, EvalError> {
    join_spec(ls, rs, Seq::empty(), Seq::empty(), Some(on), left_outer, w)
}

/// Morsel split: joining `a ++ b` is joining `a`, then `b`, and
/// concatenating; the first error (in `a`, then in `b`) is the result. This
/// is what a parallel probe over left-row morsels must reassemble.
pub proof fn lemma_join_split(
    a: Seq<Seq<Val>>,
    b: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    res: Option<Expr>,
    lo: bool,
    w: nat,
)
    ensures
        join_spec(a + b, rs, lk, rk, res, lo, w) == match join_spec(a, rs, lk, rk, res, lo, w) {
            Err(e) => Err(e),
            Ok(x) => match join_spec(b, rs, lk, rk, res, lo, w) {
                Err(e) => Err(e),
                Ok(y) => Ok(x + y),
            },
        },
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        if let Ok(x) = join_spec(a, rs, lk, rk, res, lo, w) {
            assert(x + Seq::<Seq<Val>>::empty() =~= x);
        }
    } else {
        lemma_join_split(a, b.drop_last(), rs, lk, rk, res, lo, w);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        if let Ok(x) = join_spec(a, rs, lk, rk, res, lo, w) {
            if let Ok(y) = join_spec(b.drop_last(), rs, lk, rk, res, lo, w) {
                if let Ok(m) = row_matches(b.last(), rs, lk, rk, res) {
                    let e = emit(b.last(), m, lo, w);
                    assert(x + y + e =~= x + (y + e));
                }
            }
        }
    }
}

// ===================================================================
// Hashing (any function works for correctness; exec == spec is proven so
// that equal keys land in the same bucket)
// ===================================================================

const KEY_SEED: u64 = 0x1234_5678_9abc_def0;

pub(crate) const ROW_SEED: u64 = 0x0fed_cba9_8765_4321;

spec fn mix_spec(x: u64) -> u64 {
    let a = x ^ (x >> 30u64);
    let b = a.wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
    let c = b ^ (b >> 27u64);
    let d = c.wrapping_mul(0x94d0_49bb_1331_11ebu64);
    d ^ (d >> 31u64)
}

/// splitmix64 finalizer.
fn mix(x: u64) -> (r: u64)
    ensures
        r == mix_spec(x),
{
    let a = x ^ (x >> 30u64);
    let b = a.wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
    let c = b ^ (b >> 27u64);
    let d = c.wrapping_mul(0x94d0_49bb_1331_11ebu64);
    d ^ (d >> 31u64)
}

spec fn fnv_spec(x: u64, t: Seq<u8>) -> u64
    decreases t.len(),
{
    if t.len() == 0 {
        x
    } else {
        (fnv_spec(x, t.drop_last()) ^ (t.last() as u64)).wrapping_mul(0x0100_0000_01b3u64)
    }
}

// A MurmurHash64A round on each full word. This hash is local to
// in-memory probes; equality still compares complete values.
spec fn text_round(x: u64, w: u64) -> u64 {
    let m = 0xc6a4_a793_5bd1_e995u64;
    let a = w.wrapping_mul(m);
    let b = (a ^ (a >> 47u64)).wrapping_mul(m);
    (x ^ b).wrapping_mul(m)
}

#[inline(always)]
fn round_word(x: u64, w: u64) -> (r: u64)
    ensures r == text_round(x, w),
{
    let m = 0xc6a4_a793_5bd1_e995u64;
    let a = w.wrapping_mul(m);
    let b = (a ^ (a >> 47u64)).wrapping_mul(m);
    (x ^ b).wrapping_mul(m)
}

spec fn text_words(x: u64, t: Seq<u8>, n: int) -> u64
    decreases n,
{
    if n < 8 {
        x
    } else {
        text_round(text_words(x, t, n - 8), vstd::bytes::spec_u64_from_le_bytes(t.subrange(n - 8, n)))
    }
}

spec fn text_hash(h: u64, t: Seq<u8>) -> u64 {
    let n = t.len() - t.len() % 8;
    let x = text_words(h ^ 0xcbf2_9ce4_8422_2325u64, t, n);
    mix_spec(fnv_spec(x, t.skip(n)) ^ (t.len() as u64))
}

pub(crate) closed spec fn hash_val_spec(v: Val, h: u64) -> u64 {
    match v {
        Val::Null => mix_spec(h ^ 0x6e75_6c6cu64),
        Val::Bool(b) => mix_spec(
            h ^ (if b {
                3u64
            } else {
                2u64
            }),
        ),
        Val::Int(i) => mix_spec(h ^ (i as u64)).wrapping_add(1u64),
        Val::Text(t) => text_hash(h, t),
    }
}

pub(crate) closed spec fn hash_vals_spec(vs: Seq<Val>, seed: u64) -> u64
    decreases vs.len(),
{
    if vs.len() == 0 {
        seed
    } else {
        hash_val_spec(vs.last(), hash_vals_spec(vs.drop_last(), seed))
    }
}

#[inline(always)]
fn hash_words(t: &[u8], x0: u64, n: usize) -> (r: u64)
    requires n <= t.len(), n % 8 == 0,
    ensures r == text_words(x0, t@, n as int),
{
    let mut x = x0;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n <= t.len(),
            k % 8 == 0,
            n % 8 == 0,
            x == text_words(x0, t@, k as int),
        decreases n - k,
    {
        assert(k + 8 <= n);
        let word = vstd::bytes::u64_from_le_bytes(vstd::slice::slice_subrange(t, k, k + 8));
        x = round_word(x, word);
        k += 8;
    }
    x
}

/// The hash of a text value.
#[inline(always)]
fn hash_bytes(t: &[u8], h: u64) -> (r: u64)
    ensures r == hash_val_spec(Val::Text(t@), h),
{
    // Empty and single-byte fields are common in categorical keys.
    // Keep multi-byte loops out of the surrounding group probe.
    if t.len() <= 1 {
        assert(t@.skip(0) =~= t@);
        let x = h ^ 0xcbf2_9ce4_8422_2325u64;
        if t.is_empty() { return mix(x ^ (t.len() as u64)); }
        assert(t@.drop_last().len() == 0);
        reveal_with_fuel(fnv_spec, 2);
        let one = (x ^ (t[0] as u64)).wrapping_mul(0x0100_0000_01b3u64);
        return mix(one ^ 1u64);
    }
    hash_long(t, h)
}

#[inline(never)]
fn hash_long(t: &[u8], h: u64) -> (r: u64)
    ensures r == hash_val_spec(Val::Text(t@), h),
{
    let initial = h ^ 0xcbf2_9ce4_8422_2325u64;
    let n = t.len() - t.len() % 8;
    let seed = hash_words(t, initial, n);
    let tail = vstd::slice::slice_subrange(t, n, t.len());
    assert(tail@ =~= t@.skip(n as int));
    mix(hash_tail(tail, seed) ^ (t.len() as u64))
}

#[inline(always)]
fn hash_tail(tail: &[u8], seed: u64) -> (r: u64)
    ensures r == fnv_spec(seed, tail@),
{
    let mut x = seed;
    let mut k: usize = 0;
    while k < tail.len()
        invariant
            k <= tail@.len(),
            x == fnv_spec(seed, tail@.take(k as int)),
        decreases tail@.len() - k,
    {
        assert(tail@.take(k as int + 1).drop_last() =~= tail@.take(k as int));
        x = (x ^ (tail[k] as u64)).wrapping_mul(0x0100_0000_01b3u64);
        k += 1;
    }
    assert(tail@.take(k as int) =~= tail@);
    x
}

pub(crate) fn hash_value(v: &Value, h: u64) -> (r: u64)
    ensures
        r == hash_val_spec(v@, h),
{
    match v {
        Value::Null => mix(h ^ 0x6e75_6c6cu64),
        Value::Bool(b) => mix(
            h ^ (if *b {
                3u64
            } else {
                2u64
            }),
        ),
        Value::Int(i) => mix(h ^ (*i as u64)).wrapping_add(1u64),
        Value::Text(t) => hash_bytes(t.as_slice(), h),
    }
}

/// The hash of a borrowed value. Inlined: the group fold and the hash
/// probes run it per row.
#[inline(always)]
pub(crate) fn hash_ref(v: &ValRef<'_>, h: u64) -> (r: u64)
    ensures
        r == hash_val_spec(v@, h),
{
    match v {
        ValRef::Null => mix(h ^ 0x6e75_6c6cu64),
        ValRef::Bool(b) => mix(
            h ^ (if *b {
                3u64
            } else {
                2u64
            }),
        ),
        ValRef::Int(i) => mix(h ^ (*i as u64)).wrapping_add(1u64),
        ValRef::Bytes(t) => hash_bytes(t, h),
        ValRef::Owned(t) => hash_bytes(t.as_slice(), h),
    }
}

/// The hash of a row read through a view. Inlined: its one caller runs it
/// per lane.
#[inline(always)]
pub(crate) fn view_hash<R: RowView>(r: &R) -> (h: u64)
    requires
        r.wf(),
    ensures
        h == hash_vals_spec(r.row(), ROW_SEED),
{
    let ghost vv = r.row();
    let n = r.ncols();
    let mut h: u64 = ROW_SEED;
    let mut k: usize = 0;
    while k < n
        invariant
            r.wf(),
            vv == r.row(),
            n == vv.len(),
            0 <= k <= n,
            h == hash_vals_spec(vv.take(k as int), ROW_SEED),
        decreases n - k,
    {
        proof {
            assert(vv.take(k as int + 1).drop_last() =~= vv.take(k as int));
        }
        h = hash_ref(&r.col(k), h);
        k += 1;
    }
    proof {
        assert(vv.take(n as int) =~= vv);
    }
    h
}

/// Every key column exists and is non-NULL.
pub open spec fn keys_usable(row: Seq<Val>, keys: Seq<usize>) -> bool {
    forall|k: int|
        0 <= k < keys.len() ==> #[trigger] keys[k] < row.len() && !(row[keys[k] as int] is Null)
}

spec fn key_vals(row: Seq<Val>, keys: Seq<usize>) -> Seq<Val> {
    Seq::new(keys.len(), |k: int| row[keys[k] as int])
}

spec fn key_hash_spec(row: Seq<Val>, keys: Seq<usize>) -> u64 {
    hash_vals_spec(key_vals(row, keys), KEY_SEED)
}

/// Hash of the key columns; None if a key is missing or NULL (such a row
/// matches nothing).
fn key_hash(row: &[Value], keys: &[usize]) -> (r: Option<u64>)
    ensures
        r is Some <==> keys_usable(values_view(row@), keys@),
        r is Some ==> r->Some_0 == key_hash_spec(values_view(row@), keys@),
{
    let ghost vv = values_view(row@);
    let mut h: u64 = KEY_SEED;
    let mut k: usize = 0;
    while k < keys.len()
        invariant
            0 <= k <= keys@.len(),
            vv == values_view(row@),
            keys_usable(vv, keys@.take(k as int)),
            h == hash_vals_spec(key_vals(vv, keys@.take(k as int)), KEY_SEED),
        decreases keys@.len() - k,
    {
        let c = keys[k];
        if c >= row.len() {
            proof {
                assert(keys@[k as int] == c);
            }
            return None;
        }
        let v = &row[c];
        if let Value::Null = v {
            proof {
                assert(vv[c as int] == v@);
                assert(keys@[k as int] == c);
            }
            return None;
        }
        proof {
            let kk = keys@.take(k as int + 1);
            assert(key_vals(vv, kk).drop_last() =~= key_vals(vv, keys@.take(k as int)));
            assert(key_vals(vv, kk).last() == v@);
            assert forall|q: int| 0 <= q < kk.len() implies #[trigger] kk[q] < vv.len() && !(
            vv[kk[q] as int] is Null) by {
                if q < k {
                    assert(keys@.take(k as int)[q] == kk[q]);
                }
            }
        }
        h = hash_value(v, h);
        k += 1;
    }
    proof {
        assert(keys@.take(keys@.len() as int) =~= keys@);
    }
    Some(h)
}

/// Hash of a whole row.
pub(crate) fn row_hash(row: &[Value]) -> (r: u64)
    ensures
        r == hash_vals_spec(values_view(row@), ROW_SEED),
{
    let ghost vv = values_view(row@);
    let mut h: u64 = ROW_SEED;
    let mut k: usize = 0;
    while k < row.len()
        invariant
            0 <= k <= row@.len(),
            vv == values_view(row@),
            h == hash_vals_spec(vv.take(k as int), ROW_SEED),
        decreases row@.len() - k,
    {
        proof {
            assert(vv.take(k as int + 1).drop_last() =~= vv.take(k as int));
        }
        h = hash_value(&row[k], h);
        k += 1;
    }
    proof {
        assert(vv.take(row@.len() as int) =~= vv);
    }
    h
}

pub(crate) open spec fn bucket_of(h: u64, mask: usize) -> usize {
    (h & (mask as u64)) as usize
}

pub(crate) fn bucket(h: u64, mask: usize) -> (b: usize)
    ensures
        b == bucket_of(h, mask),
        b <= mask,
{
    let m = mask as u64;
    let x = h & m;
    assert(x <= m) by (bit_vector)
        requires
            x == h & m,
    ;
    x as usize
}

/// Smallest power of two >= n (capped), at least 1.
pub(crate) fn buckets_for(n: usize) -> (nb: usize)
    ensures
        1 <= nb <= usize::MAX / 2,
{
    let mut nb: usize = 1;
    while nb < n && nb <= usize::MAX / 4
        invariant
            1 <= nb <= usize::MAX / 2,
        decreases usize::MAX - nb,
    {
        nb = nb * 2;
    }
    nb
}

/// The bucket of a row in a table with `mask + 1` buckets; rows whose keys
/// are unusable go to the extra bucket `mask + 1` (never probed).
spec fn key_bucket(row: Seq<Val>, keys: Seq<usize>, mask: usize) -> usize {
    if keys_usable(row, keys) {
        bucket_of(key_hash_spec(row, keys), mask)
    } else {
        (mask + 1) as usize
    }
}

spec fn bks(rs: Seq<Seq<Val>>, keys: Seq<usize>, mask: usize) -> Seq<usize> {
    Seq::new(rs.len(), |i: int| key_bucket(rs[i], keys, mask))
}

/// Matching keys imply equal buckets.
proof fn lemma_bucket_match(l: Seq<Val>, r: Seq<Val>, lk: Seq<usize>, rk: Seq<usize>, mask: usize)
    requires
        keys_match(l, r, lk, rk),
    ensures
        keys_usable(l, lk),
        keys_usable(r, rk),
        key_hash_spec(l, lk) == key_hash_spec(r, rk),
        key_bucket(r, rk, mask) == bucket_of(key_hash_spec(l, lk), mask),
{
    assert forall|k: int| 0 <= k < lk.len() implies #[trigger] lk[k] < l.len() && !(
    l[lk[k] as int] is Null) by {
        assert(key_ok(l, r, lk[k], rk[k]));
    }
    assert forall|k: int| 0 <= k < rk.len() implies #[trigger] rk[k] < r.len() && !(
    r[rk[k] as int] is Null) by {
        assert(key_ok(l, r, lk[k], rk[k]));
    }
    assert forall|k: int| 0 <= k < lk.len() implies key_vals(l, lk)[k] == key_vals(r, rk)[k] by {
        assert(key_ok(l, r, lk[k], rk[k]));
    }
    assert(key_vals(l, lk) =~= key_vals(r, rk));
}

/// A pair whose right row is not in the left row's bucket is not emitted.
proof fn lemma_pair_false(
    l: Seq<Val>,
    r: Seq<Val>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    res: Option<Expr>,
    mask: usize,
)
    requires
        !(lk.len() == rk.len() && keys_usable(l, lk) && key_bucket(r, rk, mask) == bucket_of(
            key_hash_spec(l, lk),
            mask,
        )),
    ensures
        pair_holds(l, r, lk, rk, res) == Ok::<bool, EvalError>(false),
{
    if keys_match(l, r, lk, rk) {
        lemma_bucket_match(l, r, lk, rk, mask);
    }
}

// ===================================================================
// Equality and row building
// ===================================================================

pub(crate) fn value_eq(a: &Value, b: &Value) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    match a {
        Value::Null => match b {
            Value::Null => true,
            _ => false,
        },
        Value::Int(x) => match b {
            Value::Int(y) => *x == *y,
            _ => false,
        },
        Value::Bool(x) => match b {
            Value::Bool(y) => *x == *y,
            _ => false,
        },
        Value::Text(x) => match b {
            Value::Text(y) => {
                let r = x.eq(y);
                proof {
                    if r {
                        assert(x@ =~= y@);
                    }
                }
                r
            },
            _ => false,
        },
    }
}

/// A value equals a borrowed value.
pub(crate) fn value_eq_ref(a: &Value, b: &ValRef<'_>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    match a {
        Value::Null => match b {
            ValRef::Null => true,
            _ => false,
        },
        Value::Int(x) => match b {
            ValRef::Int(y) => *x == *y,
            _ => false,
        },
        Value::Bool(x) => match b {
            ValRef::Bool(y) => *x == *y,
            _ => false,
        },
        Value::Text(x) => match text_of(b) {
            Some(y) => {
                let r = x.as_slice().eq(y);
                proof {
                    if r {
                        assert(x@ =~= y@);
                    }
                }
                r
            },
            None => false,
        },
    }
}

/// A materialized row equals a row read through a view. Inlined, as
/// `KeyIndex::find` is.
#[inline(always)]
pub(crate) fn row_eq_view<R: RowView>(a: &[Value], b: &R) -> (r: bool)
    requires
        b.wf(),
    ensures
        r == (values_view(a@) == b.row()),
{
    let n = b.ncols();
    if a.len() != n {
        proof {
            assert(values_view(a@).len() != b.row().len());
        }
        return false;
    }
    let mut k: usize = 0;
    while k < n
        invariant
            b.wf(),
            a@.len() == n,
            n == b.row().len(),
            0 <= k <= n,
            forall|q: int| #![trigger a@[q]] 0 <= q < k ==> a@[q]@ == b.row()[q],
        decreases n - k,
    {
        if !value_eq_ref(&a[k], &b.col(k)) {
            proof {
                assert(values_view(a@)[k as int] != b.row()[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert(values_view(a@) =~= b.row());
    }
    true
}

/// Spec rows of two materialized rows are equal.
pub(crate) fn row_eq(a: &[Value], b: &[Value]) -> (r: bool)
    ensures
        r == (values_view(a@) == values_view(b@)),
{
    if a.len() != b.len() {
        proof {
            assert(values_view(a@).len() != values_view(b@).len());
        }
        return false;
    }
    let mut k: usize = 0;
    while k < a.len()
        invariant
            a@.len() == b@.len(),
            0 <= k <= a@.len(),
            forall|q: int| #![trigger a@[q]] 0 <= q < k ==> a@[q]@ == b@[q]@,
        decreases a@.len() - k,
    {
        if !value_eq(&a[k], &b[k]) {
            proof {
                assert(values_view(a@)[k as int] != values_view(b@)[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert(values_view(a@) =~= values_view(b@));
    }
    true
}

fn keys_eq(l: &[Value], r: &[Value], lk: &[usize], rk: &[usize]) -> (m: bool)
    requires
        lk@.len() == rk@.len(),
        keys_usable(values_view(l@), lk@),
        keys_usable(values_view(r@), rk@),
    ensures
        m == keys_match(values_view(l@), values_view(r@), lk@, rk@),
{
    let ghost lv = values_view(l@);
    let ghost rv = values_view(r@);
    let mut k: usize = 0;
    while k < lk.len()
        invariant
            lk@.len() == rk@.len(),
            lv == values_view(l@),
            rv == values_view(r@),
            keys_usable(lv, lk@),
            keys_usable(rv, rk@),
            0 <= k <= lk@.len(),
            forall|q: int| 0 <= q < k ==> #[trigger] key_ok(lv, rv, lk@[q], rk@[q]),
        decreases lk@.len() - k,
    {
        let a = lk[k];
        let b = rk[k];
        assert(a < lv.len() && !(lv[a as int] is Null));
        assert(b < rv.len());
        if !value_eq(&l[a], &r[b]) {
            proof {
                assert(!key_ok(lv, rv, lk@[k as int], rk@[k as int]));
            }
            return false;
        }
        proof {
            assert(key_ok(lv, rv, lk@[k as int], rk@[k as int]));
        }
        k += 1;
    }
    true
}

pub(crate) proof fn lemma_vv_deep(v: Vec<Value>)
    ensures
        values_view(v@) == v.deep_view(),
{
    assert(values_view(v@) =~= v.deep_view());
}

/// `l ++ r`, copied.
pub(crate) fn concat_row(l: &[Value], r: &[Value]) -> (o: Result<Vec<Value>, EvalError>)
    ensures
        match o {
            Ok(v) => v.deep_view() == values_view(l@) + values_view(r@),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let mut o: Vec<Value> = Vec::new();
    if o.try_reserve_exact(l.len().saturating_add(r.len())).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut k: usize = 0;
    while k < l.len()
        invariant
            0 <= k <= l@.len(),
            o@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] o@[q]@ == l@[q]@,
        decreases l@.len() - k,
    {
        if try_push(&mut o, l[k].clone_value()).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < r.len()
        invariant
            0 <= k <= r@.len(),
            o@.len() == l@.len() + k,
            forall|q: int| 0 <= q < l@.len() ==> #[trigger] o@[q]@ == l@[q]@,
            forall|q: int| 0 <= q < k ==> #[trigger] o@[l@.len() + q]@ == r@[q]@,
        decreases r@.len() - k,
    {
        if try_push(&mut o, r[k].clone_value()).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        k += 1;
    }
    proof {
        let want = values_view(l@) + values_view(r@);
        assert forall|q: int| 0 <= q < want.len() implies #[trigger] o.deep_view()[q] == want[q] by {
            if q >= l@.len() {
                assert(o@[l@.len() + (q - l@.len())]@ == r@[q - l@.len()]@);
            }
        }
        assert(o.deep_view() =~= want);
    }
    Ok(o)
}

/// `l ++ NULL^w`.
pub(crate) fn pad_row(l: &[Value], w: usize) -> (o: Result<Vec<Value>, EvalError>)
    ensures
        match o {
            Ok(v) => v.deep_view() == values_view(l@) + nulls(w as nat),
            Err(e) => e == EvalError::OutOfMemory,
        },
{
    let mut o: Vec<Value> = Vec::new();
    if o.try_reserve_exact(l.len().saturating_add(w)).is_err() {
        return Err(EvalError::OutOfMemory);
    }
    let mut k: usize = 0;
    while k < l.len()
        invariant
            0 <= k <= l@.len(),
            o@.len() == k,
            forall|q: int| 0 <= q < k ==> #[trigger] o@[q]@ == l@[q]@,
        decreases l@.len() - k,
    {
        if try_push(&mut o, l[k].clone_value()).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < w
        invariant
            0 <= k <= w,
            o@.len() == l@.len() + k,
            forall|q: int| 0 <= q < l@.len() ==> #[trigger] o@[q]@ == l@[q]@,
            forall|q: int| l@.len() <= q < o@.len() ==> #[trigger] o@[q]@ == Val::Null,
        decreases w - k,
    {
        if try_push(&mut o, Value::Null).is_err() {
            return Err(EvalError::OutOfMemory);
        }
        k += 1;
    }
    proof {
        assert(o.deep_view() =~= values_view(l@) + nulls(w as nat));
    }
    Ok(o)
}

/// `pred_holds(residual, l ++ r)` without materializing `l ++ r`.
fn pair_pred(res: &Option<Expr>, l: &[Value], r: &[Value]) -> (p: Result<bool, EvalError>)
    ensures
        or_oom(p, pred_holds(*res, values_view(l@) + values_view(r@))),
{
    if l.len() <= usize::MAX - r.len() {
        pred_exec(res, &PairRow { left: l, right: r })
    } else {
        // Unreachable in practice (two slices cannot cover the address space).
        let row = concat_row(l, r)?;
        proof {
            lemma_vv_deep(row);
        }
        pred_exec(res, &ValuesRow { vals: row.as_slice() })
    }
}

// ===================================================================
// Bucket chains: `heads[b]` is the first row of bucket `b` and `next[i]`
// the next row of row `i`'s bucket (ascending); the row count ends a
// chain.
// ===================================================================

/// The first `j >= k` with `bk[j] == b`, or `bk.len()`.
pub(crate) open spec fn fst(bk: Seq<usize>, b: int, k: int) -> int
    decreases bk.len() - k,
{
    if k >= bk.len() {
        bk.len() as int
    } else if bk[k] as int == b {
        k
    } else {
        fst(bk, b, k + 1)
    }
}

pub(crate) proof fn lemma_fst(bk: Seq<usize>, b: int, k: int)
    requires
        0 <= k <= bk.len(),
    ensures
        k <= fst(bk, b, k) <= bk.len(),
        fst(bk, b, k) < bk.len() ==> bk[fst(bk, b, k)] as int == b,
        forall|q: int| k <= q < fst(bk, b, k) ==> bk[q] as int != b,
    decreases bk.len() - k,
{
    if k < bk.len() && bk[k] as int != b {
        lemma_fst(bk, b, k + 1);
    }
}

/// Chains over the buckets `bk` (bucket `nb` is in no chain).
pub(crate) open spec fn chain_wf(bk: Seq<usize>, nb: int, heads: Seq<usize>, next: Seq<usize>) -> bool {
    &&& heads.len() == nb
    &&& next.len() == bk.len()
    &&& forall|b: int| 0 <= b < nb ==> #[trigger] heads[b] as int == fst(bk, b, 0)
    &&& forall|i: int|
        0 <= i < bk.len() && (bk[i] as int) < nb ==> #[trigger] next[i] as int == fst(
            bk,
            bk[i] as int,
            i + 1,
        )
}

// ===================================================================
// Hash join
// ===================================================================

/// A row that is the concatenation of two materialized rows, read without
/// copying.
pub struct PairRow<'a> {
    pub left: &'a [Value],
    pub right: &'a [Value],
}

impl<'a> RowView for PairRow<'a> {
    open spec fn wf(&self) -> bool {
        self.left@.len() + self.right@.len() <= usize::MAX
    }

    open spec fn row(&self) -> Seq<Val> {
        values_view(self.left@) + values_view(self.right@)
    }

    fn ncols(&self) -> (n: usize) {
        self.left.len() + self.right.len()
    }

    fn col(&self, c: usize) -> (v: ValRef<'_>) {
        if c < self.left.len() {
            value_ref(&self.left[c])
        } else {
            value_ref(&self.right[c - self.left.len()])
        }
    }
}

/// Hash table over the right rows: the rows whose keys hash to bucket `b`
/// form the chain `heads[b]`, `next[heads[b]]`, ... (ascending, ended by
/// `right.len()`). Rows with a missing or NULL key value can never match
/// and are left out.
#[verifier::reject_recursive_types(A)]
pub struct JoinTable<'a, A: Allocator> {
    right: &'a [Vec<Value>],
    keys: &'a [usize],
    mask: usize,
    heads: Vec<usize, A>,
    next: Vec<usize, A>,
}

impl<'a, A: Allocator> JoinTable<'a, A> {
    pub closed spec fn right_view(&self) -> Seq<Seq<Val>> {
        rows_of(self.right@)
    }

    pub closed spec fn keys_view(&self) -> Seq<usize> {
        self.keys@
    }

    /// The table invariant (established by `build`; fields are private).
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.mask < usize::MAX / 2
        &&& chain_wf(
            bks(rows_of(self.right@), self.keys@, self.mask),
            self.mask + 1,
            self.heads@,
            self.next@,
        )
    }

    /// The index arrays are drawn from `alloc`.
    pub fn build(right: &'a [Vec<Value>], right_keys: &'a [usize], alloc: A) -> (r: Result<
        JoinTable<'a, A>,
        EvalError,
    >) where A: Copy
        ensures
            match r {
                Ok(t) => t.right_view() == rows_of(right@) && t.keys_view() == right_keys@,
                Err(e) => e == EvalError::OutOfMemory,
            },
    {
        let n = right.len();
        let nb = buckets_for(n);
        let mask = nb - 1;
        let ghost rs = rows_of(right@);
        let ghost bk = bks(rs, right_keys@, mask);
        let mut heads: Vec<usize, A> = match try_filled(nb, n, alloc) {
            Ok(v) => v,
            Err(_) => return Err(EvalError::OutOfMemory),
        };
        let mut next: Vec<usize, A> = match try_filled(n, n, alloc) {
            Ok(v) => v,
            Err(_) => return Err(EvalError::OutOfMemory),
        };
        // Back to front, so that every chain is ascending.
        let mut i: usize = n;
        while i > 0
            invariant
                n == right@.len(),
                rs == rows_of(right@),
                bk == bks(rs, right_keys@, mask),
                bk.len() == n,
                nb == mask + 1,
                nb <= usize::MAX / 2,
                0 <= i <= n,
                heads@.len() == nb,
                next@.len() == n,
                forall|b: int| 0 <= b < nb ==> #[trigger] heads@[b] as int == fst(bk, b, i as int),
                forall|j: int|
                    i <= j < n && (bk[j] as int) < nb ==> #[trigger] next@[j] as int == fst(
                        bk,
                        bk[j] as int,
                        j + 1,
                    ),
            decreases i,
        {
            i -= 1;
            proof {
                lemma_vv_deep(right@[i as int]);
            }
            let ghost h0 = heads@;
            let ghost n0 = next@;
            if let Some(h) = key_hash(right[i].as_slice(), right_keys) {
                let b = bucket(h, mask);
                proof {
                    assert(bk[i as int] == b);
                }
                let hb = heads[b];
                next[i] = hb;
                heads[b] = i;
            } else {
                proof {
                    assert(bk[i as int] == nb);
                }
            }
            proof {
                assert forall|b: int| 0 <= b < nb implies #[trigger] heads@[b] as int == fst(
                    bk,
                    b,
                    i as int,
                ) by {
                    assert(h0[b] as int == fst(bk, b, i + 1));
                }
                assert forall|j: int| i <= j < n && (bk[j] as int) < nb implies #[trigger] next@[j]
                    as int == fst(bk, bk[j] as int, j + 1) by {
                    if j > i {
                        assert(n0[j] as int == fst(bk, bk[j] as int, j + 1));
                    }
                }
            }
        }
        Ok(JoinTable { right, keys: right_keys, mask, heads, next })
    }
}

proof fn lemma_rm_skip(
    l: Seq<Val>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    res: Option<Expr>,
    a: int,
    b: int,
)
    requires
        0 <= a <= b <= rs.len(),
        forall|j: int|
            a <= j < b ==> #[trigger] pair_holds(l, rs[j], lk, rk, res) == Ok::<bool, EvalError>(
                false,
            ),
    ensures
        row_matches(l, rs.take(b), lk, rk, res) == row_matches(l, rs.take(a), lk, rk, res),
    decreases b - a,
{
    if a < b {
        lemma_rm_skip(l, rs, lk, rk, res, a, b - 1);
        assert(rs.take(b).drop_last() =~= rs.take(b - 1));
        assert(pair_holds(l, rs[b - 1], lk, rk, res) == Ok::<bool, EvalError>(false));
    }
}

proof fn lemma_rm_err(
    l: Seq<Val>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    res: Option<Expr>,
    k: int,
)
    requires
        0 <= k <= rs.len(),
        row_matches(l, rs.take(k), lk, rk, res) is Err,
    ensures
        row_matches(l, rs, lk, rk, res) == row_matches(l, rs.take(k), lk, rk, res),
    decreases rs.len() - k,
{
    if k == rs.len() {
        assert(rs.take(k) =~= rs);
    } else {
        assert(rs.drop_last().take(k) =~= rs.take(k));
        lemma_rm_err(l, rs.drop_last(), lk, rk, res, k);
    }
}

proof fn lemma_js_err(
    ls: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    res: Option<Expr>,
    lo: bool,
    w: nat,
    k: int,
)
    requires
        0 <= k <= ls.len(),
        join_spec(ls.take(k), rs, lk, rk, res, lo, w) is Err,
    ensures
        join_spec(ls, rs, lk, rk, res, lo, w) == join_spec(ls.take(k), rs, lk, rk, res, lo, w),
    decreases ls.len() - k,
{
    if k == ls.len() {
        assert(ls.take(k) =~= ls);
    } else {
        assert(ls.drop_last().take(k) =~= ls.take(k));
        lemma_js_err(ls.drop_last(), rs, lk, rk, res, lo, w, k);
    }
}

/// Append the joined rows of left row `l` to `out`.
fn probe_row<A: Allocator, B: Allocator>(
    t: &JoinTable<'_, A>,
    l: &[Value],
    plan: &JoinPlan,
    out: &mut Vec<Vec<Value>, B>,
) -> (r: Result<(), EvalError>)
    requires
        t.wf(),
        t.keys_view() == plan.right_keys@,
    ensures
        r == Err::<(), EvalError>(EvalError::OutOfMemory) || match row_matches(
            values_view(l@),
            t.right_view(),
            plan.left_keys@,
            plan.right_keys@,
            plan.residual,
        ) {
            Ok(m) => r is Ok && final(out).deep_view() == old(out).deep_view() + m,
            Err(e) => r == Err::<(), EvalError>(e),
        },
{
    let ghost lv = values_view(l@);
    let ghost rs = t.right_view();
    let ghost lk = plan.left_keys@;
    let ghost rk = plan.right_keys@;
    let ghost res = plan.residual;
    let ghost mask = t.mask;
    let ghost bk = bks(rs, rk, mask);
    let ghost n = rs.len() as int;
    let ghost nb = mask + 1;
    let ghost out0 = out.deep_view();
    let lks = plan.left_keys.as_slice();
    let rks = plan.right_keys.as_slice();
    proof {
        assert(rs.take(n) =~= rs);
        assert(rs.take(0) =~= Seq::<Seq<Val>>::empty());
        assert(out0 + Seq::<Seq<Val>>::empty() =~= out0);
    }
    if lks.len() != rks.len() {
        proof {
            assert forall|j: int| 0 <= j < n implies #[trigger] pair_holds(lv, rs[j], lk, rk, res)
                == Ok::<bool, EvalError>(false) by {
                lemma_pair_false(lv, rs[j], lk, rk, res, mask);
            }
            lemma_rm_skip(lv, rs, lk, rk, res, 0, n);
        }
        return Ok(());
    }
    let h = match key_hash(l, lks) {
        Some(h) => h,
        None => {
            proof {
                assert forall|j: int| 0 <= j < n implies #[trigger] pair_holds(
                    lv,
                    rs[j],
                    lk,
                    rk,
                    res,
                ) == Ok::<bool, EvalError>(false) by {
                    lemma_pair_false(lv, rs[j], lk, rk, res, mask);
                }
                lemma_rm_skip(lv, rs, lk, rk, res, 0, n);
            }
            return Ok(());
        },
    };
    let b = bucket(h, t.mask);
    let nr = t.next.len();
    // Every right row outside bucket b gives Ok(false).
    proof {
        assert forall|j: int| 0 <= j < n && bk[j] != b implies #[trigger] pair_holds(
            lv,
            rs[j],
            lk,
            rk,
            res,
        ) == Ok::<bool, EvalError>(false) by {
            lemma_pair_false(lv, rs[j], lk, rk, res, mask);
        }
        assert(t.heads@[b as int] as int == fst(bk, b as int, 0));
        lemma_fst(bk, b as int, 0);
    }
    let mut j = t.heads[b];
    proof {
        lemma_rm_skip(lv, rs, lk, rk, res, 0, j as int);
    }
    let ghost mut mv: Seq<Seq<Val>> = Seq::empty();
    while j < nr
        invariant
            t.wf(),
            t.keys_view() == plan.right_keys@,
            lv == values_view(l@),
            rs == t.right_view(),
            lk == plan.left_keys@,
            rk == plan.right_keys@,
            lks@ == lk,
            rks@ == rk,
            lk.len() == rk.len(),
            res == plan.residual,
            mask == t.mask,
            bk == bks(rs, rk, mask),
            n == rs.len(),
            n == t.right@.len(),
            n == t.next@.len(),
            nr == n,
            nb == mask + 1,
            keys_usable(lv, lk),
            b == bucket_of(key_hash_spec(lv, lk), mask),
            b < nb,
            0 <= j <= n,
            j < n ==> bk[j as int] == b,
            forall|q: int| 0 <= q < n && bk[q] != b ==> #[trigger] pair_holds(lv, rs[q], lk, rk, res)
                == Ok::<bool, EvalError>(false),
            row_matches(lv, rs.take(j as int), lk, rk, res) == Ok::<Seq<Seq<Val>>, EvalError>(mv),
            out.deep_view() == out0 + mv,
        decreases n - j,
    {
        let r = t.right[j].as_slice();
        proof {
            lemma_vv_deep(t.right@[j as int]);
            assert(values_view(r@) == rs[j as int]);
            assert(keys_usable(rs[j as int], rk));
            assert(rs.take(j + 1).drop_last() =~= rs.take(j as int));
            assert(rs.take(j + 1).last() == rs[j as int]);
        }
        if keys_eq(l, r, lks, rks) {
            match pair_pred(&plan.residual, l, r) {
                Err(e) => {
                    proof {
                        if e != EvalError::OutOfMemory {
                            lemma_rm_err(lv, rs, lk, rk, res, j + 1);
                        }
                    }
                    return Err(e);
                },
                Ok(true) => {
                    let row = concat_row(l, r)?;
                    let ghost old_out = out.deep_view();
                    let ghost rv = row.deep_view();
                    if try_push(out, row).is_err() {
                        return Err(EvalError::OutOfMemory);
                    }
                    proof {
                        assert(rv == lv + rs[j as int]);
                        assert(out.deep_view() =~= old_out.push(lv + rs[j as int]));
                        mv = mv.push(lv + rs[j as int]);
                        assert(out0 + mv =~= old_out.push(lv + rs[j as int]));
                    }
                },
                Ok(false) => {},
            }
        }
        // rows.take(j + 1) is accounted for; skip the gap up to the next row
        // of the chain.
        proof {
            assert(t.next@[j as int] as int == fst(bk, b as int, j + 1));
            lemma_fst(bk, b as int, j + 1);
        }
        let j2 = t.next[j];
        proof {
            lemma_rm_skip(lv, rs, lk, rk, res, j + 1, j2 as int);
        }
        j = j2;
    }
    Ok(())
}

/// `probe` for a table built on `plan.right_keys`.
fn probe_with<A: Allocator>(
    t: &JoinTable<'_, A>,
    left: &[Vec<Value>],
    plan: &JoinPlan,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    requires
        t.wf(),
        t.keys_view() == plan.right_keys@,
    ensures
        or_oom(
            rows_view(r),
            join_spec(
                rows_of(left@),
                t.right_view(),
                plan.left_keys@,
                plan.right_keys@,
                plan.residual,
                plan.left_outer,
                plan.right_width as nat,
            ),
        ),
{
    let ghost ls = rows_of(left@);
    let ghost rs = t.right_view();
    let ghost lk = plan.left_keys@;
    let ghost rk = plan.right_keys@;
    let ghost res = plan.residual;
    let ghost lo = plan.left_outer;
    let ghost w = plan.right_width as nat;
    let mut out: Vec<Vec<Value>, A> = Vec::new_in(alloc);
    proof {
        assert(ls.take(0) =~= Seq::<Seq<Val>>::empty());
        assert(out.deep_view() =~= Seq::<Seq<Val>>::empty());
    }
    let mut i: usize = 0;
    while i < left.len()
        invariant
            t.wf(),
            t.keys_view() == plan.right_keys@,
            ls == rows_of(left@),
            rs == t.right_view(),
            lk == plan.left_keys@,
            rk == plan.right_keys@,
            res == plan.residual,
            lo == plan.left_outer,
            w == plan.right_width as nat,
            0 <= i <= left@.len(),
            join_spec(ls.take(i as int), rs, lk, rk, res, lo, w) == Ok::<
                Seq<Seq<Val>>,
                EvalError,
            >(out.deep_view()),
        decreases left@.len() - i,
    {
        let l = left[i].as_slice();
        let len0 = out.len();
        let ghost out0 = out.deep_view();
        proof {
            lemma_vv_deep(left@[i as int]);
            assert(values_view(l@) == ls[i as int]);
            assert(ls.take(i + 1).drop_last() =~= ls.take(i as int));
            assert(ls.take(i + 1).last() == ls[i as int]);
        }
        if let Err(e) = probe_row(t, l, plan, &mut out) {
            proof {
                if e != EvalError::OutOfMemory {
                    lemma_js_err(ls, rs, lk, rk, res, lo, w, i + 1);
                }
            }
            return Err(e);
        }
        let ghost m = out.deep_view().subrange(out0.len() as int, out.deep_view().len() as int);
        proof {
            let rm = row_matches(ls[i as int], rs, lk, rk, res);
            assert(rm is Ok);
            assert(out.deep_view() == out0 + rm->Ok_0);
            assert(m =~= rm->Ok_0);
        }
        if plan.left_outer && out.len() == len0 {
            let row = pad_row(l, plan.right_width)?;
            let ghost before = out.deep_view();
            let ghost rv = row.deep_view();
            if try_push(&mut out, row).is_err() {
                return Err(EvalError::OutOfMemory);
            }
            proof {
                assert(rv == ls[i as int] + nulls(w));
                assert(m.len() == 0);
                assert(out.deep_view() =~= before.push(ls[i as int] + nulls(w)));
                assert(out.deep_view() =~= out0 + emit(ls[i as int], m, lo, w));
            }
        } else {
            proof {
                assert(emit(ls[i as int], m, lo, w) == m);
                assert(out.deep_view() =~= out0 + m);
            }
        }
        i += 1;
    }
    proof {
        assert(ls.take(left@.len() as int) =~= ls);
    }
    Ok(out)
}

fn usizes_eq(a: &[usize], b: &[usize]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut k: usize = 0;
    while k < a.len()
        invariant
            a@.len() == b@.len(),
            0 <= k <= a@.len(),
            forall|q: int| 0 <= q < k ==> a@[q] == b@[q],
        decreases a@.len() - k,
    {
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// `join_spec(left, table.right, plan)`. (A table built on other keys than
/// `plan.right_keys` is rebuilt; the planner always builds it on
/// `plan.right_keys`.)
pub fn probe<A: Allocator + Copy>(
    t: &JoinTable<'_, A>,
    left: &[Vec<Value>],
    plan: &JoinPlan,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(
            rows_view(r),
            join_spec(
                rows_of(left@),
                t.right_view(),
                plan.left_keys@,
                plan.right_keys@,
                plan.residual,
                plan.left_outer,
                plan.right_width as nat,
            ),
        ),
{
    proof {
        use_type_invariant(t);
    }
    if usizes_eq(t.keys, plan.right_keys.as_slice()) {
        probe_with(t, left, plan, alloc)
    } else {
        let t2 = JoinTable::build(t.right, plan.right_keys.as_slice(), alloc)?;
        proof {
            use_type_invariant(&t2);
        }
        probe_with(&t2, left, plan, alloc)
    }
}

/// `join_spec(left, right, plan)`.
pub fn hash_join<A: Allocator + Copy>(
    left: &[Vec<Value>],
    right: &[Vec<Value>],
    plan: &JoinPlan,
    alloc: A,
) -> (r: Result<Vec<Vec<Value>, A>, EvalError>)
    ensures
        or_oom(
            rows_view(r),
            join_spec(
                rows_of(left@),
                rows_of(right@),
                plan.left_keys@,
                plan.right_keys@,
                plan.residual,
                plan.left_outer,
                plan.right_width as nat,
            ),
        ),
{
    let t = JoinTable::build(right, plan.right_keys.as_slice(), alloc)?;
    proof {
        use_type_invariant(&t);
    }
    probe_with(&t, left, plan, alloc)
}

// ===================================================================
// DISTINCT
// ===================================================================

/// SQL DISTINCT (NULLs compare equal): the subsequence of `s` made of the
/// rows that have no equal row at an earlier index, in order.
pub open spec fn distinct_spec(s: Seq<Seq<Val>>) -> Seq<Seq<Val>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.drop_last().contains(s.last()) {
        distinct_spec(s.drop_last())
    } else {
        distinct_spec(s.drop_last()).push(s.last())
    }
}

/// Row `k` of `s` has an equal row at an earlier index.
#[verifier::opaque]
spec fn has_earlier(s: Seq<Seq<Val>>, k: int) -> bool {
    s.take(k).contains(s[k])
}

proof fn lemma_earlier(s: Seq<Seq<Val>>, j: int, i: int)
    requires
        0 <= j < i < s.len(),
        s[j] == s[i],
    ensures
        has_earlier(s, i),
{
    reveal(has_earlier);
    assert(s.take(i)[j] == s[i]);
}

/// The bucket of a row in a table of `mask + 1` buckets (opaque: the hash
/// is never unfolded).
#[verifier::opaque]
spec fn row_bucket(r: Seq<Val>, mask: usize) -> usize {
    bucket_of(hash_vals_spec(r, ROW_SEED), mask)
}

proof fn lemma_row_bucket(r: Seq<Val>, mask: usize, h: u64)
    requires
        h == hash_vals_spec(r, ROW_SEED),
    ensures
        row_bucket(r, mask) == bucket_of(h, mask),
{
    reveal(row_bucket);
}

/// First occurrences keep their bucket; later duplicates go to `mask + 1`.
spec fn kept_bks(s: Seq<Seq<Val>>, mask: usize) -> Seq<usize> {
    Seq::new(
        s.len(),
        |k: int|
            if has_earlier(s, k) {
                (mask + 1) as usize
            } else {
                row_bucket(s[k], mask)
            },
    )
}

/// One plus the last `j < k` with `kb[j] == b`, or 0.
pub(crate) open spec fn lst1(kb: Seq<usize>, b: int, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else if kb[k - 1] as int == b {
        k
    } else {
        lst1(kb, b, k - 1)
    }
}

pub(crate) proof fn lemma_lst1(kb: Seq<usize>, b: int, k: int)
    requires
        0 <= k <= kb.len(),
    ensures
        0 <= lst1(kb, b, k) <= k,
        lst1(kb, b, k) > 0 ==> kb[lst1(kb, b, k) - 1] as int == b,
        forall|q: int| lst1(kb, b, k) <= q < k ==> kb[q] as int != b,
    decreases k,
{
    if k > 0 && kb[k - 1] as int != b {
        lemma_lst1(kb, b, k - 1);
    }
}

/// The first occurrence of row `k`'s value.
proof fn lemma_first_occ(s: Seq<Seq<Val>>, k: int) -> (f: int)
    requires
        0 <= k < s.len(),
    ensures
        0 <= f <= k,
        s[f] == s[k],
        !has_earlier(s, f),
    decreases k,
{
    reveal(has_earlier);
    if has_earlier(s, k) {
        let j = choose|j: int| 0 <= j < s.take(k).len() && s.take(k)[j] == s[k];
        assert(s[j] == s[k]);
        lemma_first_occ(s, j)
    } else {
        k
    }
}

pub(crate) proof fn lemma_lst1_step(kb: Seq<usize>, b: int, i: int)
    requires
        0 <= i,
    ensures
        lst1(kb, b, i + 1) == if kb[i] as int == b {
            i + 1
        } else {
            lst1(kb, b, i)
        },
{
}

/// A row that differs from every kept row of its bucket before it is a
/// first occurrence.
proof fn lemma_no_dup(s: Seq<Seq<Val>>, mask: usize, i: int, b: usize)
    requires
        0 <= i < s.len(),
        b == row_bucket(s[i], mask),
        forall|k: int|
            0 <= k < i && kept_bks(s, mask)[k] as int == b ==> #[trigger] s[k] != s[i],
    ensures
        !has_earlier(s, i),
{
    if has_earlier(s, i) {
        let f = lemma_first_occ(s, i);
        assert(row_bucket(s[f], mask) == b);
        assert(kept_bks(s, mask)[f] == b);
        assert(s[f] != s[i]);
    }
}

/// `distinct_spec(rows)`: first occurrences, in order (NULLs compare equal).
/// The index arrays are drawn from `alloc`.
pub fn distinct_rows<A: Allocator + Copy>(rows: Vec<Vec<Value>, A>, alloc: A) -> (r: Result<
    Vec<Vec<Value>, A>,
    EvalError,
>)
    ensures
        or_oom(rows_view(r), Ok(distinct_spec(rows.deep_view()))),
{
    let ghost dv = rows.deep_view();
    let mut rows = rows;
    let n = rows.len();
    let nb = buckets_for(n);
    let mask = nb - 1;
    let ghost kb = kept_bks(dv, mask);
    // One chain per bucket over the kept rows, last row first; a link is a
    // row index plus one, 0 ends a chain.
    let mut heads: Vec<usize, A> = match try_filled(nb, 0usize, alloc) {
        Ok(v) => v,
        Err(_) => return Err(EvalError::OutOfMemory),
    };
    let mut next: Vec<usize, A> = match try_filled(n, 0usize, alloc) {
        Ok(v) => v,
        Err(_) => return Err(EvalError::OutOfMemory),
    };
    let mut keep: Vec<bool, A> = match try_filled(n, false, alloc) {
        Ok(v) => v,
        Err(_) => return Err(EvalError::OutOfMemory),
    };
    let mut i: usize = 0;
    while i < n
        invariant
            n == rows@.len(),
            n == dv.len(),
            dv == rows.deep_view(),
            nb == mask + 1,
            mask < usize::MAX / 2,
            kb == kept_bks(dv, mask),
            kb.len() == n,
            0 <= i <= n,
            heads@.len() == nb,
            next@.len() == n,
            keep@.len() == n,
            forall|b: int| 0 <= b < nb ==> #[trigger] heads@[b] as int == lst1(kb, b, i as int),
            forall|k: int|
                0 <= k < i && (kb[k] as int) < nb ==> #[trigger] next@[k] as int == lst1(
                    kb,
                    kb[k] as int,
                    k,
                ),
            forall|k: int| 0 <= k < i ==> #[trigger] keep@[k] == !has_earlier(dv, k),
        decreases n - i,
    {
        let h = row_hash(rows[i].as_slice());
        proof {
            lemma_vv_deep(rows@[i as int]);
        }
        let b = bucket(h, mask);
        proof {
            lemma_row_bucket(dv[i as int], mask, h);
            assert(b == row_bucket(dv[i as int], mask));
            assert(heads@[b as int] as int == lst1(kb, b as int, i as int));
            lemma_lst1(kb, b as int, i as int);
        }
        // Walk the kept rows of bucket b, last first.
        let mut j1 = heads[b];
        let mut dup = false;
        while j1 > 0
            invariant
                n == rows@.len(),
                n == dv.len(),
                dv == rows.deep_view(),
                nb == mask + 1,
                kb == kept_bks(dv, mask),
                kb.len() == n,
                0 <= i < n,
                next@.len() == n,
                forall|k: int|
                    0 <= k < i && (kb[k] as int) < nb ==> #[trigger] next@[k] as int == lst1(
                        kb,
                        kb[k] as int,
                        k,
                    ),
                b < nb,
                j1 <= i,
                j1 > 0 ==> kb[j1 - 1] as int == b,
                dup ==> has_earlier(dv, i as int),
                !dup ==> forall|k: int|
                    j1 <= k < i && kb[k] as int == b ==> #[trigger] dv[k] != dv[i as int],
            decreases j1,
        {
            let j = j1 - 1;
            proof {
                lemma_vv_deep(rows@[j as int]);
                lemma_vv_deep(rows@[i as int]);
            }
            if row_eq(rows[j].as_slice(), rows[i].as_slice()) {
                proof {
                    lemma_earlier(dv, j as int, i as int);
                }
                dup = true;
                j1 = 0;
            } else {
                proof {
                    assert(next@[j as int] as int == lst1(kb, b as int, j as int));
                    lemma_lst1(kb, b as int, j as int);
                }
                j1 = next[j];
            }
        }
        proof {
            if !dup {
                lemma_no_dup(dv, mask, i as int, b);
            }
        }
        let ghost h0 = heads@;
        let ghost n0 = next@;
        let ghost k0 = keep@;
        keep[i] = !dup;
        if !dup {
            let hb = heads[b];
            next[i] = hb;
            heads[b] = i + 1;
        }
        proof {
            assert(kb[i as int] == if dup {
                nb
            } else {
                b
            });
            assert forall|c: int| 0 <= c < nb implies #[trigger] heads@[c] as int == lst1(
                kb,
                c,
                i + 1,
            ) by {
                lemma_lst1_step(kb, c, i as int);
                assert(h0[c] as int == lst1(kb, c, i as int));
            }
            assert forall|k: int| 0 <= k < i + 1 && (kb[k] as int) < nb implies #[trigger] next@[k]
                as int == lst1(kb, kb[k] as int, k) by {
                if k < i {
                    assert(n0[k] as int == lst1(kb, kb[k] as int, k));
                }
            }
            assert forall|k: int| 0 <= k < i + 1 implies #[trigger] keep@[k] == !has_earlier(dv, k) by {
                if k < i {
                    assert(k0[k] == !has_earlier(dv, k));
                }
            }
        }
        i += 1;
    }
    // Compact the kept rows to the front, in order.
    let mut w: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == dv.len(),
            rows@.len() == n,
            keep@.len() == n,
            forall|k: int| 0 <= k < n ==> #[trigger] keep@[k] == !has_earlier(dv, k),
            0 <= w <= i <= n,
            distinct_spec(dv.take(i as int)).len() == w,
            forall|k: int|
                0 <= k < w ==> #[trigger] rows@[k].deep_view() == distinct_spec(
                    dv.take(i as int),
                )[k],
            forall|k: int| i <= k < n ==> #[trigger] rows@[k].deep_view() == dv[k],
        decreases n - i,
    {
        proof {
            reveal(has_earlier);
            let s1 = dv.take(i + 1);
            assert(s1.drop_last() =~= dv.take(i as int));
            assert(s1.last() == dv[i as int]);
        }
        if keep[i] {
            rows.as_mut_slice().swap(w, i);
            w += 1;
        }
        i += 1;
    }
    rows.truncate(w);
    proof {
        assert(dv.take(n as int) =~= dv);
        assert(rows.deep_view() =~= distinct_spec(dv));
    }
    Ok(rows)
}

// ===================================================================
// Static totality (predicate pushdown)
// ===================================================================

/// Static type of an expression that cannot fail on conforming rows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum STy {
    Int,
    Text,
    Bool,
    /// Always NULL (a NULL literal).
    Null,
}

pub open spec fn sty_fits(t: STy, want: STy) -> bool {
    t == want || t == STy::Null
}

pub open spec fn lit_sty(v: Val) -> STy {
    match v {
        Val::Null => STy::Null,
        Val::Int(_) => STy::Int,
        Val::Text(_) => STy::Text,
        Val::Bool(_) => STy::Bool,
    }
}

pub open spec fn col_sty(t: ColType) -> STy {
    match t {
        ColType::Int => STy::Int,
        ColType::Text => STy::Text,
    }
}

pub open spec fn sty_bin(op: BinOp, ta: STy, tb: STy) -> Option<STy> {
    if op == BinOp::And || op == BinOp::Or {
        if sty_fits(ta, STy::Bool) && sty_fits(tb, STy::Bool) {
            Some(STy::Bool)
        } else {
            None
        }
    } else if is_cmp(op) {
        if ta == tb || ta == STy::Null || tb == STy::Null {
            Some(STy::Bool)
        } else {
            None
        }
    } else if op == BinOp::Concat {
        if sty_fits(ta, STy::Text) && sty_fits(tb, STy::Text) {
            Some(STy::Text)
        } else {
            None
        }
    } else {
        None
    }
}

/// The static type of `e` over rows conforming to `types`; `None` = `e`
/// may fail (or is not understood).
pub open spec fn sty_spec(e: Expr, types: Seq<ColType>) -> Option<STy>
    decreases e,
{
    match e {
        Expr::Col(i) => if i < types.len() {
            Some(col_sty(types[i as int]))
        } else {
            None
        },
        Expr::Lit(v) => Some(lit_sty(v@)),
        Expr::Unary(op, x) => match op {
            UnOp::Neg => None,
            UnOp::Not => match sty_spec(*x, types) {
                Some(t) => if sty_fits(t, STy::Bool) {
                    Some(STy::Bool)
                } else {
                    None
                },
                None => None,
            },
            _ => match sty_spec(*x, types) {
                Some(_) => Some(STy::Bool),
                None => None,
            },
        },
        Expr::Binary(op, a, b) => match sty_spec(*a, types) {
            None => None,
            Some(ta) => match sty_spec(*b, types) {
                None => None,
                Some(tb) => sty_bin(op, ta, tb),
            },
        },
    }
}

/// `e` is statically a (nullable) boolean.
pub open spec fn pred_total_spec(e: Expr, types: Seq<ColType>) -> bool {
    sty_spec(e, types) == Some(STy::Bool) || sty_spec(e, types) == Some(STy::Null)
}

/// `v` is NULL or a value of static type `t`.
pub open spec fn has_sty(v: Val, t: STy) -> bool {
    match t {
        STy::Null => v is Null,
        STy::Int => v is Null || v is Int,
        STy::Text => v is Null || v is Text,
        STy::Bool => v is Null || v is Bool,
    }
}

/// A typed expression evaluates without error, to a value of its type, on
/// every conforming row.
pub proof fn lemma_sty_sound(e: Expr, types: Seq<ColType>, row: Seq<Val>)
    requires
        row_fits(row, types),
        sty_spec(e, types) is Some,
    ensures
        eval(e, row) is Ok,
        has_sty(eval(e, row)->Ok_0, sty_spec(e, types)->Some_0),
    decreases e,
{
    match e {
        Expr::Col(i) => {
            assert(val_fits(row[i as int], types[i as int]));
        },
        Expr::Lit(v) => {},
        Expr::Unary(op, x) => {
            if op != UnOp::Neg {
                lemma_sty_sound(*x, types, row);
            }
        },
        Expr::Binary(op, a, b) => {
            lemma_sty_sound(*a, types, row);
            lemma_sty_sound(*b, types, row);
        },
    }
}

/// THEOREM (`pred_total` soundness): a predicate accepted by `pred_total`
/// never fails on a row conforming to `types`.
pub proof fn theorem_pred_total_sound(e: Expr, types: Seq<ColType>, row: Seq<Val>)
    requires
        pred_total_spec(e, types),
        row_fits(row, types),
    ensures
        pred_holds(Some(e), row) is Ok,
{
    lemma_sty_sound(e, types, row);
    lemma_ptest_eval(e, row, true);
}

fn sty_eq(a: STy, b: STy) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (STy::Int, STy::Int) | (STy::Text, STy::Text) | (STy::Bool, STy::Bool) | (
            STy::Null,
            STy::Null,
        ) => true,
        _ => false,
    }
}

fn sty_fits_exec(t: STy, want: STy) -> (r: bool)
    ensures
        r == sty_fits(t, want),
{
    sty_eq(t, want) || sty_eq(t, STy::Null)
}

fn sty_bin_exec(op: BinOp, ta: STy, tb: STy) -> (r: Option<STy>)
    ensures
        r == sty_bin(op, ta, tb),
{
    match op {
        BinOp::And | BinOp::Or => if sty_fits_exec(ta, STy::Bool) && sty_fits_exec(tb, STy::Bool) {
            Some(STy::Bool)
        } else {
            None
        },
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => if sty_eq(ta, tb) || sty_eq(
            ta,
            STy::Null,
        ) || sty_eq(tb, STy::Null) {
            Some(STy::Bool)
        } else {
            None
        },
        BinOp::Concat => if sty_fits_exec(ta, STy::Text) && sty_fits_exec(tb, STy::Text) {
            Some(STy::Text)
        } else {
            None
        },
        _ => None,
    }
}

fn sty(e: &Expr, types: &[ColType]) -> (r: Option<STy>)
    ensures
        r == sty_spec(*e, types@),
    decreases e,
{
    match e {
        Expr::Col(i) => if *i < types.len() {
            match types[*i] {
                ColType::Int => Some(STy::Int),
                ColType::Text => Some(STy::Text),
            }
        } else {
            None
        },
        Expr::Lit(v) => Some(
            match v {
                Value::Null => STy::Null,
                Value::Int(_) => STy::Int,
                Value::Text(_) => STy::Text,
                Value::Bool(_) => STy::Bool,
            },
        ),
        Expr::Unary(op, x) => match op {
            UnOp::Neg => None,
            UnOp::Not => match sty(x, types) {
                Some(t) => if sty_fits_exec(t, STy::Bool) {
                    Some(STy::Bool)
                } else {
                    None
                },
                None => None,
            },
            UnOp::IsNull | UnOp::IsNotNull => match sty(x, types) {
                Some(_) => Some(STy::Bool),
                None => None,
            },
        },
        Expr::Binary(op, a, b) => {
            let ta = sty(a, types)?;
            let tb = sty(b, types)?;
            sty_bin_exec(*op, ta, tb)
        },
    }
}

/// TRUE only if `pred_holds(Some(e), row)` cannot fail on rows conforming
/// to `types` (`theorem_pred_total_sound`).
pub fn pred_total(e: &Expr, types: &[ColType]) -> (r: bool)
    ensures
        r == pred_total_spec(*e, types@),
{
    match sty(e, types) {
        Some(STy::Bool) | Some(STy::Null) => true,
        _ => false,
    }
}

/// A scan already in ORDER BY order may stop at LIMIT only if skipping
/// the suffix cannot hide a predicate or projection fault. Check the
/// lowered expressions, including any hidden ORDER BY columns.
pub fn scan_total(pred: &Option<Expr>, proj: &[Expr], types: &[ColType]) -> (r: bool)
    ensures
        r ==> forall|row: Seq<Val>| #[trigger] row_fits(row, types@) ==>
            pred_holds(*pred, row) is Ok && eval_list(proj@, row) is Ok,
{
    if let Some(p) = pred {
        if !pred_total(p, types) { return false; }
    }
    let mut i = 0;
    while i < proj.len()
        invariant
            i <= proj.len(),
            forall|row: Seq<Val>| #[trigger] row_fits(row, types@) ==>
                eval_list(proj@.take(i as int), row) is Ok,
        decreases proj.len() - i,
    {
        if sty(&proj[i], types).is_none() { return false; }
        proof {
            let es = proj@.take(i + 1);
            assert(es.drop_last() =~= proj@.take(i as int));
            assert(es.last() == proj@[i as int]);
            assert forall|row: Seq<Val>| #[trigger] row_fits(row, types@) implies
                eval_list(es, row) is Ok by {
                lemma_sty_sound(proj@[i as int], types@, row);
            }
        }
        i += 1;
    }
    proof {
        assert(proj@.take(i as int) =~= proj@);
        assert forall|row: Seq<Val>| #[trigger] row_fits(row, types@) implies
            pred_holds(*pred, row) is Ok && eval_list(proj@, row) is Ok by {
            if let Some(p) = *pred {
                theorem_pred_total_sound(p, types@, row);
            }
        }
    }
    true
}

/// Rows with all their left keys present and non-NULL. Used for pricing
/// separate probes. A zero count also permits omitting the right input.
pub open spec fn probe_count(ls: Seq<Seq<Val>>, lk: Seq<usize>) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 {
        0
    } else {
        probe_count(ls.drop_last(), lk) + if keys_usable(ls.last(), lk) { 1nat } else { 0nat }
    }
}

proof fn lemma_no_probes(ls: Seq<Seq<Val>>, rs: Seq<Seq<Val>>, plan: JoinPlan)
    requires
        probe_count(ls, plan.left_keys@) == 0,
    ensures
        join_spec(ls, rs, plan.left_keys@, plan.right_keys@, plan.residual, plan.left_outer,
            plan.right_width as nat) == join_spec(ls, Seq::empty(), plan.left_keys@,
                plan.right_keys@, plan.residual, plan.left_outer, plan.right_width as nat),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let l = ls.last();
        let lk = plan.left_keys@;
        let rk = plan.right_keys@;
        let res = plan.residual;
        lemma_no_probes(ls.drop_last(), rs, plan);
        assert forall|j: int| 0 <= j < rs.len() implies #[trigger] pair_holds(l, rs[j], lk, rk, res)
            == Ok::<bool, EvalError>(false) by {
            lemma_pair_false(l, rs[j], lk, rk, res, 0);
        }
        lemma_rm_skip(l, rs, lk, rk, res, 0, rs.len() as int);
        assert(rs.take(rs.len() as int) =~= rs);
        assert(rs.take(0) =~= Seq::<Seq<Val>>::empty());
    }
}

fn usable_key(row: &[Value], keys: &[usize]) -> (ok: bool)
    ensures
        ok == keys_usable(values_view(row@), keys@),
{
    let ghost vv = values_view(row@);
    let mut k: usize = 0;
    while k < keys.len()
        invariant
            k <= keys.len(),
            vv == values_view(row@),
            forall|i: int| 0 <= i < k ==> #[trigger] keys@[i] < vv.len()
                && !(vv[keys@[i] as int] is Null),
        decreases keys.len() - k,
    {
        let c = keys[k];
        if c >= row.len() || matches!(row[c], Value::Null) {
            proof {
                assert(keys@[k as int] == c);
            }
            return false;
        }
        k += 1;
    }
    true
}

/// For zero probes the same join against an empty slice gives exactly the
/// ordered output, LEFT padding and errors for every possible right input.
pub fn join_probes(left: &[Vec<Value>], plan: &JoinPlan) -> (n: usize)
    ensures
        n <= left.len(),
        n == probe_count(rows_of(left@), plan.left_keys@),
        n == 0 ==> forall|rs: Seq<Seq<Val>>| #[trigger] join_spec(rows_of(left@), rs,
            plan.left_keys@, plan.right_keys@, plan.residual, plan.left_outer,
            plan.right_width as nat) == join_spec(rows_of(left@), Seq::empty(),
                plan.left_keys@, plan.right_keys@, plan.residual, plan.left_outer,
                plan.right_width as nat),
{
    let ghost ls = rows_of(left@);
    let mut i: usize = 0;
    let mut n: usize = 0;
    while i < left.len()
        invariant
            n <= i <= left.len(),
            ls == rows_of(left@),
            n == probe_count(ls.take(i as int), plan.left_keys@),
        decreases left.len() - i,
    {
        let row = &left[i];
        proof {
            lemma_vv_deep(*row);
            assert(ls.take(i as int + 1).last() == row.deep_view());
            assert(ls.take(i as int + 1).drop_last() =~= ls.take(i as int));
        }
        if usable_key(row, &plan.left_keys) {
            n += 1;
        }
        i += 1;
    }
    proof {
        assert(ls.take(i as int) =~= ls);
        if n == 0 {
            assert forall|rs: Seq<Seq<Val>>| #[trigger] join_spec(ls, rs, plan.left_keys@,
                plan.right_keys@, plan.residual, plan.left_outer, plan.right_width as nat)
                == join_spec(ls, Seq::empty(), plan.left_keys@, plan.right_keys@,
                    plan.residual, plan.left_outer, plan.right_width as nat) by {
                lemma_no_probes(ls, rs, *plan);
            }
        }
    }
    n
}

/// A necessary condition for a right row to match the one left row.
pub open spec fn retains_matches(
    l: Seq<Val>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    pred: Option<Expr>,
) -> bool {
    forall|r: Seq<Val>| #[trigger] keys_match(l, r, lk, rk) ==> pred_holds(pred, r) == Ok(true)
}

/// Derive a right-side scan predicate from the actual singleton input.
/// The join still runs the original keys and residual. No bounds, types
/// or predicate shape are trusted here. A declined rewrite is a full scan.
pub fn singleton_probe(left: &[Vec<Value>], plan: &JoinPlan, types: &[ColType]) -> (p: Option<Expr>)
    ensures
        forall|rs: Seq<Seq<Val>>| #![trigger filter_spec(rs, p)]
            (forall|i: int| 0 <= i < rs.len() ==> #[trigger] row_fits(rs[i], types@)) ==> {
                &&& filter_spec(rs, p) is Ok
                &&& join_spec(rows_of(left@), filter_spec(rs, p)->Ok_0, plan.left_keys@, plan.right_keys@,
                    plan.residual, plan.left_outer, plan.right_width as nat)
                    == join_spec(rows_of(left@), rs, plan.left_keys@, plan.right_keys@,
                        plan.residual, plan.left_outer, plan.right_width as nat)
            },
{
    let p = derive_probe(left, plan, types);
    proof {
        assert forall|rs: Seq<Seq<Val>>| #![trigger filter_spec(rs, p)]
            (forall|i: int| 0 <= i < rs.len() ==> #[trigger] row_fits(rs[i], types@)) implies {
                &&& filter_spec(rs, p) is Ok
                &&& join_spec(rows_of(left@), filter_spec(rs, p)->Ok_0, plan.left_keys@, plan.right_keys@,
                    plan.residual, plan.left_outer, plan.right_width as nat)
                    == join_spec(rows_of(left@), rs, plan.left_keys@, plan.right_keys@,
                        plan.residual, plan.left_outer, plan.right_width as nat)
            } by {
            match p {
                Some(e) => {
                    let l = left@[0].deep_view();
                    assert(rows_of(left@) =~= seq![l]);
                    theorem_singleton_probe(l, rs, *plan, types@, e);
                },
                None => {
                    lemma_keep_none(rs);
                    lemma_keep_rows_all(rs, keep_spec(rs, None)->Ok_0);
                    assert(filter_spec(rs, None) == Ok::<Seq<Seq<Val>>, EvalError>(rs));
                },
            }
        }
    }
    p
}

fn derive_probe(left: &[Vec<Value>], plan: &JoinPlan, types: &[ColType]) -> (p: Option<Expr>)
    ensures
        p matches Some(e) ==> {
            &&& left@.len() == 1
            &&& pred_total_spec(e, types@)
            &&& retains_matches(left@[0].deep_view(), plan.left_keys@, plan.right_keys@, p)
        },
{
    let lk = &plan.left_keys;
    let rk = &plan.right_keys;
    // Keep the temporary expression bounded even for a very wide join or
    // repeated equalities on a large text field.
    if left.len() != 1 || lk.is_empty() || lk.len() > 16 || lk.len() != rk.len() {
        return None;
    }
    let row = &left[0];
    let ghost l = row.deep_view();
    let mut pred: Option<Expr> = None;
    let mut i: usize = 0;
    while i < lk.len()
        invariant
            i <= lk.len(),
            0 < lk.len() == rk.len(),
            l == row.deep_view(),
            l.len() == row@.len(),
            retains_matches(l, lk@, rk@, pred),
        decreases lk.len() - i,
    {
        let a = lk[i];
        let b = rk[i];
        if a >= row.len() {
            return None;
        }
        let v = &row[a];
        if let Value::Text(t) = v {
            if t.len() > 4096 / lk.len() {
                return None;
            }
        }
        let eq = Expr::Binary(BinOp::Eq, Box::new(Expr::Col(b)), Box::new(Expr::Lit(v.clone_value())));
        proof {
            lemma_vv_deep(*row);
            assert(values_view(row@)[a as int] == v@);
            assert(l[a as int] == v@);
            assert forall|r: Seq<Val>| #[trigger] keys_match(l, r, lk@, rk@) implies
                ptest(eq, r, true) == Ok::<bool, EvalError>(true) by {
                assert(key_ok(l, r, lk@[i as int], rk@[i as int]));
                assert(r[b as int] == v@);
                lemma_val_cmp_eq(v@, v@);
                assert(eval(Expr::Col(b), r) == Ok::<Val, EvalError>(v@));
                reveal_with_fuel(eval, 2);
                assert(eval(eq, r) == eval_binary(BinOp::Eq, v@, v@));
            }
        }
        let ghost prior = pred;
        pred = Some(match pred {
            None => eq,
            Some(p) => Expr::Binary(BinOp::And, Box::new(p), Box::new(eq)),
        });
        proof {
            assert forall|r: Seq<Val>| #[trigger] keys_match(l, r, lk@, rk@) implies
                pred_holds(pred, r) == Ok::<bool, EvalError>(true) by {
                assert(pred_holds(prior, r) == Ok::<bool, EvalError>(true));
                assert(ptest(eq, r, true) == Ok::<bool, EvalError>(true));
                reveal_with_fuel(ptest, 2);
            }
        }
        i += 1;
    }
    if let Some(e) = &pred {
        if !pred_total(e, types) {
            return None;
        }
    }
    pred
}

/// Filtering preserves the order of every matching right row, so the
/// first error from the residual is unchanged too.
proof fn lemma_probe_matches(
    l: Seq<Val>,
    rs: Seq<Seq<Val>>,
    lk: Seq<usize>,
    rk: Seq<usize>,
    residual: Option<Expr>,
    types: Seq<ColType>,
    p: Expr,
)
    requires
        retains_matches(l, lk, rk, Some(p)),
        pred_total_spec(p, types),
        forall|i: int| 0 <= i < rs.len() ==> #[trigger] row_fits(rs[i], types),
    ensures
        filter_spec(rs, Some(p)) is Ok,
        row_matches(l, filter_spec(rs, Some(p))->Ok_0, lk, rk, residual)
            == row_matches(l, rs, lk, rk, residual),
    decreases rs.len(),
{
    let pred = Some(p);
    if rs.len() == 0 {
        assert(keep_rows(rs, Seq::<bool>::empty()) =~= rs);
    } else {
        let pre = rs.drop_last();
        let r = rs.last();
        assert forall|i: int| 0 <= i < pre.len() implies #[trigger] row_fits(pre[i], types) by {
            assert(pre[i] == rs[i]);
        }
        lemma_probe_matches(l, pre, lk, rk, residual, types, p);
        assert(row_fits(rs[rs.len() - 1], types));
        theorem_pred_total_sound(p, types, r);
        let b = pred_holds(pred, r)->Ok_0;
        let ks = keep_spec(pre, pred)->Ok_0;
        assert(keep_spec(pre, pred) is Ok);
        lemma_keep_len(pre, pred);
        lemma_keep_one(r, pred);
        lemma_keep_split(pre, seq![r], pred);
        assert(pre + seq![r] =~= rs);
        assert(keep_spec(rs, pred) == Ok::<Seq<bool>, EvalError>(ks + seq![b]));
        lemma_keep_rows_cat(pre, seq![r], ks, seq![b]);
        let kept = keep_rows(pre, ks);
        let one = seq![r];
        assert(one.last() == r);
        assert(one.drop_last() =~= Seq::<Seq<Val>>::empty());
        assert(seq![b][0] == b);
        assert(keep_rows(one.drop_last(), seq![b]) == Seq::<Seq<Val>>::empty());
        if b {
            assert(keep_rows(one, seq![b]) =~= one);
            assert(kept + one =~= kept.push(r));
            assert(filter_spec(rs, pred)->Ok_0 == kept.push(r));
            assert(kept.push(r).drop_last() =~= kept);
            assert(kept.push(r).last() == r);
        } else {
            assert(!keys_match(l, r, lk, rk));
            assert(pair_holds(l, r, lk, rk, residual) == Ok::<bool, EvalError>(false));
            assert(keep_rows(one, seq![b]) == Seq::<Seq<Val>>::empty());
            assert(kept + Seq::<Seq<Val>>::empty() =~= kept);
            assert(filter_spec(rs, pred)->Ok_0 == kept);
        }
    }
}

/// The predicate generated by `singleton_probe` preserves the join result
/// including duplicates, LEFT padding and errors for any conforming input.
pub proof fn theorem_singleton_probe(
    l: Seq<Val>,
    rs: Seq<Seq<Val>>,
    plan: JoinPlan,
    types: Seq<ColType>,
    p: Expr,
)
    requires
        retains_matches(l, plan.left_keys@, plan.right_keys@, Some(p)),
        pred_total_spec(p, types),
        forall|i: int| 0 <= i < rs.len() ==> #[trigger] row_fits(rs[i], types),
    ensures
        filter_spec(rs, Some(p)) is Ok,
        join_spec(seq![l], filter_spec(rs, Some(p))->Ok_0, plan.left_keys@, plan.right_keys@,
            plan.residual, plan.left_outer, plan.right_width as nat)
            == join_spec(seq![l], rs, plan.left_keys@, plan.right_keys@,
                plan.residual, plan.left_outer, plan.right_width as nat),
{
    lemma_probe_matches(l, rs, plan.left_keys@, plan.right_keys@, plan.residual, types, p);
    assert(seq![l].last() == l);
    assert(seq![l].drop_last() =~= Seq::<Seq<Val>>::empty());
    reveal_with_fuel(join_spec, 2);
}

// ===================================================================
// Refinement: hash-join keys + residual vs. the whole ON on every pair
// ===================================================================

/// The top-level conjuncts of `e`, left to right (mirrors the planner's
/// `bind::conjuncts`: every AND node is flattened).
pub open spec fn conj_spec(e: Expr) -> Seq<Expr>
    decreases e,
{
    match e {
        Expr::Binary(op, a, b) => if op == BinOp::And {
            conj_spec(*a) + conj_spec(*b)
        } else {
            seq![e]
        },
        _ => seq![e],
    }
}

/// Left-deep AND of a non-empty list (mirrors the planner's `bind::and_all`).
pub open spec fn and_fold(v: Seq<Expr>) -> Expr
    decreases v.len(),
{
    if v.len() <= 1 {
        v[0]
    } else {
        Expr::Binary(BinOp::And, Box::new(and_fold(v.drop_last())), Box::new(v.last()))
    }
}

/// `bind::and_all`: `None` for an empty list.
pub open spec fn and_all_spec(v: Seq<Expr>) -> Option<Expr> {
    if v.len() == 0 {
        None
    } else {
        Some(and_fold(v))
    }
}

/// A hash-key conjunct `l.y = r.x` (either orientation) for left rows of
/// width `lw`: (left column, right column).
pub open spec fn equi_key_spec(c: Expr, lw: nat) -> Option<(usize, usize)> {
    match c {
        Expr::Binary(op, a, b) => if op == BinOp::Eq {
            match (*a, *b) {
                (Expr::Col(x), Expr::Col(y)) => if lw <= x && y < lw {
                    Some((y, (x - lw) as usize))
                } else if lw <= y && x < lw {
                    Some((x, (y - lw) as usize))
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// Left key columns of the selected conjuncts (`sel[i]`: `cs[i]` is a key).
pub open spec fn plan_lk(cs: Seq<Expr>, sel: Seq<bool>, lw: nat) -> Seq<usize>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let k = plan_lk(cs.drop_last(), sel.drop_last(), lw);
        if sel.last() {
            k.push((equi_key_spec(cs.last(), lw)->Some_0).0)
        } else {
            k
        }
    }
}

/// Right key columns of the selected conjuncts.
pub open spec fn plan_rk(cs: Seq<Expr>, sel: Seq<bool>, lw: nat) -> Seq<usize>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let k = plan_rk(cs.drop_last(), sel.drop_last(), lw);
        if sel.last() {
            k.push((equi_key_spec(cs.last(), lw)->Some_0).1)
        } else {
            k
        }
    }
}

/// The non-key conjuncts with `pred_total_spec == total`, in original order.
pub open spec fn resid(cs: Seq<Expr>, sel: Seq<bool>, types: Seq<ColType>, total: bool) -> Seq<
    Expr,
>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let r = resid(cs.drop_last(), sel.drop_last(), types, total);
        if !sel.last() && pred_total_spec(cs.last(), types) == total {
            r.push(cs.last())
        } else {
            r
        }
    }
}

/// The planner's residual list: total non-key conjuncts, then the other
/// non-key conjuncts, each group in original order.
pub open spec fn plan_resid(cs: Seq<Expr>, sel: Seq<bool>, types: Seq<ColType>) -> Seq<Expr> {
    resid(cs, sel, types, true) + resid(cs, sel, types, false)
}

/// `res` is an AND (of any shape) of exactly the conjuncts `rl`, or `None`
/// if `rl` is empty.
pub open spec fn residual_of(res: Option<Expr>, rl: Seq<Expr>) -> bool {
    if rl.len() == 0 {
        res is None
    } else {
        res is Some && conj_spec(res->Some_0) == rl
    }
}

/// Every column `e` reads is below `n`.
pub open spec fn cols_below(e: Expr, n: nat) -> bool
    decreases e,
{
    match e {
        Expr::Col(i) => i < n,
        Expr::Lit(_) => true,
        Expr::Unary(_, x) => cols_below(*x, n),
        Expr::Binary(_, a, b) => cols_below(*a, n) && cols_below(*b, n),
    }
}

// ---- AND over test results ----

spec fn tt() -> Result<bool, EvalError> {
    Ok(true)
}

/// `ptest` of `a AND b` from the tests of `a` and `b`.
spec fn both(a: Result<bool, EvalError>, b: Result<bool, EvalError>) -> Result<bool, EvalError> {
    decide(false, a, b)
}

/// Left fold of `both` over tests (TRUE for none).
spec fn fold_both(xs: Seq<Result<bool, EvalError>>) -> Result<bool, EvalError>
    decreases xs.len(),
{
    if xs.len() == 0 {
        tt()
    } else {
        both(fold_both(xs.drop_last()), xs.last())
    }
}

spec fn tests(cs: Seq<Expr>, row: Seq<Val>) -> Seq<Result<bool, EvalError>> {
    cs.map_values(|c: Expr| ptest(c, row, true))
}

proof fn lemma_both(a: Result<bool, EvalError>, b: Result<bool, EvalError>, c: Result<bool, EvalError>)
    ensures
        both(both(a, b), c) == both(a, both(b, c)),
        both(tt(), a) == a,
        both(a, tt()) == a,
        both(a, b) == tt() ==> a == tt() && b == tt(),
        a is Ok && b is Ok ==> both(a, b) is Ok,
        a is Ok && c is Ok ==> both(both(a, b), c) == both(both(a, c), b),
{
}

proof fn lemma_fold_append(xs: Seq<Result<bool, EvalError>>, ys: Seq<Result<bool, EvalError>>)
    ensures
        fold_both(xs + ys) == both(fold_both(xs), fold_both(ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
        lemma_both(fold_both(xs), tt(), tt());
    } else {
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
        assert((xs + ys).last() == ys.last());
        lemma_fold_append(xs, ys.drop_last());
        lemma_both(fold_both(xs), fold_both(ys.drop_last()), ys.last());
    }
}

proof fn lemma_fold_true(xs: Seq<Result<bool, EvalError>>)
    requires
        fold_both(xs) == tt(),
    ensures
        forall|i: int| 0 <= i < xs.len() ==> xs[i] == tt(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_both(fold_both(xs.drop_last()), xs.last(), tt());
        lemma_fold_true(xs.drop_last());
        assert forall|i: int| 0 <= i < xs.len() implies xs[i] == tt() by {
            if i < xs.len() - 1 {
                assert(xs.drop_last()[i] == xs[i]);
            }
        }
    }
}

proof fn lemma_fold_single(x: Result<bool, EvalError>)
    ensures
        fold_both(seq![x]) == x,
{
    let s = seq![x];
    let e = Seq::<Result<bool, EvalError>>::empty();
    assert(s.drop_last() =~= e);
    assert(fold_both(e) == tt());
    assert(s.last() == x);
    assert(fold_both(s) == both(fold_both(s.drop_last()), s.last()));
    lemma_both(x, tt(), tt());
}

proof fn lemma_tests_append(xs: Seq<Expr>, ys: Seq<Expr>, row: Seq<Val>)
    ensures
        tests(xs + ys, row) == tests(xs, row) + tests(ys, row),
{
    assert(tests(xs + ys, row) =~= tests(xs, row) + tests(ys, row));
}

proof fn lemma_tests_push(xs: Seq<Expr>, c: Expr, row: Seq<Val>)
    ensures
        tests(xs.push(c), row) == tests(xs, row).push(ptest(c, row, true)),
{
    assert(tests(xs.push(c), row) =~= tests(xs, row).push(ptest(c, row, true)));
}

/// The test of an AND tree is the fold of the tests of its flattened
/// conjuncts.
proof fn lemma_shape(e: Expr, row: Seq<Val>)
    ensures
        ptest(e, row, true) == fold_both(tests(conj_spec(e), row)),
    decreases e,
{
    let single = seq![e];
    assert(tests(single, row) =~= seq![ptest(e, row, true)]);
    match e {
        Expr::Binary(op, a, b) => {
            if op == BinOp::And {
                lemma_shape(*a, row);
                lemma_shape(*b, row);
                let ca = conj_spec(*a);
                let cb = conj_spec(*b);
                lemma_tests_append(ca, cb, row);
                lemma_fold_append(tests(ca, row), tests(cb, row));
                assert(ptest(e, row, true) == both(ptest(*a, row, true), ptest(*b, row, true)));
            } else {
                lemma_fold_single(ptest(e, row, true));
            }
        },
        _ => {
            lemma_fold_single(ptest(e, row, true));
        },
    }
}

/// THEOREM (AND shape): only the flattened conjunct list of a predicate
/// matters, not how its ANDs are nested.
pub proof fn theorem_and_shape(e1: Expr, e2: Expr, row: Seq<Val>)
    requires
        conj_spec(e1) == conj_spec(e2),
    ensures
        pred_holds(Some(e1), row) == pred_holds(Some(e2), row),
{
    lemma_shape(e1, row);
    lemma_shape(e2, row);
}

// ---- Key conjuncts ----

proof fn lemma_bytes_cmp_zero(x: Seq<u8>, y: Seq<u8>)
    ensures
        (bytes_cmp(x, y) == 0) == (x == y),
    decreases x.len(),
{
    if x.len() > 0 && y.len() > 0 {
        lemma_bytes_cmp_zero(x.drop_first(), y.drop_first());
        if x[0] == y[0] && x.drop_first() == y.drop_first() {
            assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by {
                if i > 0 {
                    assert(x[i] == x.drop_first()[i - 1]);
                    assert(y[i] == y.drop_first()[i - 1]);
                }
            }
            assert(x =~= y);
        }
        if x == y {
            assert(x.drop_first() =~= y.drop_first());
        }
    } else if x.len() == 0 && y.len() == 0 {
        assert(x =~= y);
    }
}

proof fn lemma_val_cmp_eq(a: Val, b: Val)
    requires
        !(a is Null),
        !(b is Null),
    ensures
        (val_cmp(a, b) == Some(0int)) == (a == b),
{
    match (a, b) {
        (Val::Text(x), Val::Text(y)) => {
            lemma_bytes_cmp_zero(x, y);
        },
        _ => {},
    }
}

/// A key conjunct is TRUE on `l ++ r` exactly when its key pair matches.
proof fn lemma_key_conj(c: Expr, lw: nat, l: Seq<Val>, r: Seq<Val>)
    requires
        equi_key_spec(c, lw) is Some,
        l.len() == lw,
    ensures
        key_ok(l, r, (equi_key_spec(c, lw)->Some_0).0, (equi_key_spec(c, lw)->Some_0).1) == (
        ptest(c, l + r, true) == tt()),
{
    let row = l + r;
    if let Expr::Binary(op, a, b) = c {
        assert(op == BinOp::Eq);
        assert(ptest(c, row, true) == truth(eval(c, row), true));
        let x = (*a)->Col_0;
        let y = (*b)->Col_0;
        assert(*a == Expr::Col(x));
        assert(*b == Expr::Col(y));
        let ab = equi_key_spec(c, lw)->Some_0;
        if x < row.len() && y < row.len() {
            let vx = row[x as int];
            let vy = row[y as int];
            assert(eval(*a, row) == Ok::<Val, EvalError>(vx));
            assert(eval(*b, row) == Ok::<Val, EvalError>(vy));
            assert(eval(c, row) == eval_binary(BinOp::Eq, vx, vy));
            if !(vx is Null) && !(vy is Null) {
                lemma_val_cmp_eq(vx, vy);
            }
            if lw <= x && y < lw {
                assert(ab == (y, (x - lw) as usize));
                assert(vx == r[x - lw]);
                assert(vy == l[y as int]);
            } else {
                assert(ab == (x, (y - lw) as usize));
                assert(vx == l[x as int]);
                assert(vy == r[y - lw]);
            }
        } else {
            if x >= row.len() {
                assert(eval(*a, row) == Err::<Val, EvalError>(EvalError::BadColumn));
            } else {
                assert(eval(*b, row) == Err::<Val, EvalError>(EvalError::BadColumn));
            }
            assert(eval(c, row) is Err);
        }
    }
}

proof fn lemma_keys_iff(cs: Seq<Expr>, sel: Seq<bool>, lw: nat, l: Seq<Val>, r: Seq<Val>)
    requires
        sel.len() == cs.len(),
        l.len() == lw,
        forall|i: int| 0 <= i < cs.len() && sel[i] ==> (#[trigger] equi_key_spec(cs[i], lw)) is Some,
    ensures
        plan_lk(cs, sel, lw).len() == plan_rk(cs, sel, lw).len(),
        keys_match(l, r, plan_lk(cs, sel, lw), plan_rk(cs, sel, lw)) == (forall|i: int|
            0 <= i < cs.len() && sel[i] ==> #[trigger] ptest(cs[i], l + r, true) == tt()),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let cs1 = cs.drop_last();
        let sel1 = sel.drop_last();
        assert forall|i: int| 0 <= i < cs1.len() && sel1[i] implies (#[trigger] equi_key_spec(
            cs1[i],
            lw,
        )) is Some by {
            assert(cs1[i] == cs[i]);
            assert(sel1[i] == sel[i]);
            assert(equi_key_spec(cs[i], lw) is Some);
        }
        lemma_keys_iff(cs1, sel1, lw, l, r);
        let lk1 = plan_lk(cs1, sel1, lw);
        let rk1 = plan_rk(cs1, sel1, lw);
        let lk = plan_lk(cs, sel, lw);
        let rk = plan_rk(cs, sel, lw);
        let n = cs.len() - 1;
        let all = forall|i: int| 0 <= i < cs.len() && sel[i] ==> #[trigger] ptest(cs[i], l + r, true)
            == tt();
        let all1 = forall|i: int| 0 <= i < cs1.len() && sel1[i] ==> #[trigger] ptest(cs1[i], l + r, true)
            == tt();
        if sel.last() {
            assert(equi_key_spec(cs[n], lw) is Some);
            lemma_key_conj(cs.last(), lw, l, r);
            let a = (equi_key_spec(cs.last(), lw)->Some_0).0;
            let b = (equi_key_spec(cs.last(), lw)->Some_0).1;
            assert(lk == lk1.push(a));
            assert(rk == rk1.push(b));
            if keys_match(l, r, lk, rk) {
                assert forall|k: int| 0 <= k < lk1.len() implies #[trigger] key_ok(
                    l,
                    r,
                    lk1[k],
                    rk1[k],
                ) by {
                    assert(key_ok(l, r, lk[k], rk[k]));
                }
                assert(key_ok(l, r, lk[lk1.len() as int], rk[lk1.len() as int]));
                assert forall|i: int| 0 <= i < cs.len() && sel[i] implies #[trigger] ptest(cs[i], l + r, true) == tt() by {
                    if i < n {
                        assert(cs1[i] == cs[i]);
                        assert(sel1[i] == sel[i]);
                    }
                }
            }
            if all {
                assert forall|i: int| 0 <= i < cs1.len() && sel1[i] implies #[trigger] ptest(cs1[i], l + r, true) == tt() by {
                    assert(cs1[i] == cs[i]);
                    assert(sel1[i] == sel[i]);
                }
                assert(ptest(cs[n], l + r, true) == tt());
                assert forall|k: int| 0 <= k < lk.len() implies #[trigger] key_ok(
                    l,
                    r,
                    lk[k],
                    rk[k],
                ) by {
                    if k < lk1.len() {
                        assert(key_ok(l, r, lk1[k], rk1[k]));
                    }
                }
            }
        } else {
            assert(lk == lk1);
            assert(rk == rk1);
            if all {
                assert forall|i: int| 0 <= i < cs1.len() && sel1[i] implies #[trigger] ptest(cs1[i], l + r, true) == tt() by {
                    assert(cs1[i] == cs[i]);
                    assert(sel1[i] == sel[i]);
                }
            }
            if all1 {
                assert forall|i: int| 0 <= i < cs.len() && sel[i] implies #[trigger] ptest(cs[i], l + r, true) == tt() by {
                    if i < n {
                        assert(cs1[i] == cs[i]);
                        assert(sel1[i] == sel[i]);
                    }
                }
            }
        }
    }
}

// ---- Residual: drop the (TRUE) keys, move the total conjuncts first ----

proof fn lemma_fold_push(cs: Seq<Expr>, c: Expr, row: Seq<Val>)
    ensures
        fold_both(tests(cs.push(c), row)) == both(fold_both(tests(cs, row)), ptest(c, row, true)),
{
    lemma_tests_push(cs, c, row);
    let xs = tests(cs, row);
    assert(xs.push(ptest(c, row, true)).drop_last() =~= xs);
    assert(xs.push(ptest(c, row, true)).last() == ptest(c, row, true));
}

proof fn lemma_resid_step(cs: Seq<Expr>, sel: Seq<bool>, types: Seq<ColType>, t: bool)
    requires
        cs.len() > 0,
        sel.len() == cs.len(),
    ensures
        resid(cs, sel, types, t) == if !sel.last() && pred_total_spec(cs.last(), types) == t {
            resid(cs.drop_last(), sel.drop_last(), types, t).push(cs.last())
        } else {
            resid(cs.drop_last(), sel.drop_last(), types, t)
        },
{
}

proof fn lemma_resid_all(
    cs: Seq<Expr>,
    sel: Seq<bool>,
    types: Seq<ColType>,
    t: bool,
    p: spec_fn(Expr) -> bool,
)
    requires
        sel.len() == cs.len(),
        forall|i: int| 0 <= i < cs.len() ==> p(#[trigger] cs[i]),
    ensures
        forall|k: int|
            0 <= k < resid(cs, sel, types, t).len() ==> p(#[trigger] resid(cs, sel, types, t)[k])
                && pred_total_spec(resid(cs, sel, types, t)[k], types) == t,
    decreases cs.len(),
{
    if cs.len() > 0 {
        let cs1 = cs.drop_last();
        let sel1 = sel.drop_last();
        assert forall|i: int| 0 <= i < cs1.len() implies p(#[trigger] cs1[i]) by {
            assert(cs1[i] == cs[i]);
        }
        lemma_resid_all(cs1, sel1, types, t, p);
        lemma_resid_step(cs, sel, types, t);
        let r1 = resid(cs1, sel1, types, t);
        let r = resid(cs, sel, types, t);
        assert(p(cs[cs.len() - 1]));
        assert forall|k: int| 0 <= k < r.len() implies p(#[trigger] r[k]) && pred_total_spec(
            r[k],
            types,
        ) == t by {
            if k < r1.len() {
                assert(r[k] == r1[k]);
            } else {
                assert(r[k] == cs.last());
            }
        }
    }
}

/// The fold of total conjuncts does not fail.
proof fn lemma_fold_ok(rl: Seq<Expr>, types: Seq<ColType>, row: Seq<Val>)
    requires
        row_fits(row, types),
        forall|k: int| 0 <= k < rl.len() ==> pred_total_spec(#[trigger] rl[k], types),
    ensures
        fold_both(tests(rl, row)) is Ok,
    decreases rl.len(),
{
    if rl.len() > 0 {
        let r1 = rl.drop_last();
        let c = rl.last();
        assert forall|k: int| 0 <= k < r1.len() implies pred_total_spec(#[trigger] r1[k], types) by {
            assert(r1[k] == rl[k]);
        }
        lemma_fold_ok(r1, types, row);
        assert(rl =~= r1.push(c));
        lemma_fold_push(r1, c, row);
        assert(pred_total_spec(rl[rl.len() - 1], types));
        theorem_pred_total_sound(c, types, row);
        lemma_both(fold_both(tests(r1, row)), ptest(c, row, true), tt());
    }
}

/// On a pair whose key conjuncts are TRUE, the fold of all conjuncts equals
/// AND(fold(total residual), fold(other residual)): the total conjuncts do
/// not fail, so moving them first keeps the first error.
proof fn lemma_reorder(cs: Seq<Expr>, sel: Seq<bool>, types: Seq<ColType>, row: Seq<Val>)
    requires
        sel.len() == cs.len(),
        row_fits(row, types),
        forall|i: int| 0 <= i < cs.len() && sel[i] ==> #[trigger] ptest(cs[i], row, true) == tt(),
    ensures
        fold_both(tests(cs, row)) == both(
            fold_both(tests(resid(cs, sel, types, true), row)),
            fold_both(tests(resid(cs, sel, types, false), row)),
        ),
    decreases cs.len(),
{
    if cs.len() == 0 {
        lemma_both(tt(), tt(), tt());
    } else {
        let cs1 = cs.drop_last();
        let sel1 = sel.drop_last();
        let c = cs.last();
        let x = ptest(c, row, true);
        assert(cs =~= cs1.push(c));
        lemma_fold_push(cs1, c, row);
        let f1 = fold_both(tests(cs1, row));
        assert(fold_both(tests(cs, row)) == both(f1, x));
        assert forall|i: int| 0 <= i < cs1.len() && sel1[i] implies #[trigger] ptest(
            cs1[i],
            row,
            true,
        ) == tt() by {
            assert(cs1[i] == cs[i]);
            assert(sel1[i] == sel[i]);
        }
        lemma_reorder(cs1, sel1, types, row);
        lemma_resid_step(cs, sel, types, true);
        lemma_resid_step(cs, sel, types, false);
        let t1 = resid(cs1, sel1, types, true);
        let u1 = resid(cs1, sel1, types, false);
        let ft = fold_both(tests(t1, row));
        let fu = fold_both(tests(u1, row));
        lemma_resid_all(cs1, sel1, types, true, |e: Expr| true);
        lemma_fold_ok(t1, types, row);
        if sel.last() {
            assert(ptest(cs[cs.len() - 1], row, true) == tt());
            lemma_both(f1, tt(), tt());
        } else if pred_total_spec(c, types) {
            theorem_pred_total_sound(c, types, row);
            assert(x is Ok);
            lemma_fold_push(t1, c, row);
            lemma_both(ft, fu, x);
        } else {
            lemma_fold_push(u1, c, row);
            lemma_both(ft, fu, x);
        }
    }
}

/// One pair: the plan's decision equals the reference's whenever the
/// reference does not fail.
proof fn lemma_pair_refines(
    l: Seq<Val>,
    r: Seq<Val>,
    on: Expr,
    sel: Seq<bool>,
    residual: Option<Expr>,
    types: Seq<ColType>,
    lw: nat,
)
    requires
        sel.len() == conj_spec(on).len(),
        forall|i: int|
            0 <= i < sel.len() && sel[i] ==> (#[trigger] equi_key_spec(conj_spec(on)[i], lw)) is Some,
        residual_of(residual, plan_resid(conj_spec(on), sel, types)),
        l.len() == lw,
        row_fits(l + r, types),
        pred_holds(Some(on), l + r) is Ok,
    ensures
        pair_holds(
            l,
            r,
            plan_lk(conj_spec(on), sel, lw),
            plan_rk(conj_spec(on), sel, lw),
            residual,
        ) == pair_holds(l, r, Seq::empty(), Seq::empty(), Some(on)),
{
    let cs = conj_spec(on);
    let row = l + r;
    let xs = tests(cs, row);
    let lk = plan_lk(cs, sel, lw);
    let rk = plan_rk(cs, sel, lw);
    assert(keys_match(l, r, Seq::empty(), Seq::empty()));
    lemma_shape(on, row);
    // fold(xs) == ptest(on), which does not fail.
    lemma_keys_iff(cs, sel, lw, l, r);
    if keys_match(l, r, lk, rk) {
        lemma_reorder(cs, sel, types, row);
        let t = resid(cs, sel, types, true);
        let u = resid(cs, sel, types, false);
        lemma_tests_append(t, u, row);
        lemma_fold_append(tests(t, row), tests(u, row));
        if plan_resid(cs, sel, types).len() == 0 {
            assert(tests(t + u, row) =~= Seq::<Result<bool, EvalError>>::empty());
        } else {
            let re = residual->Some_0;
            lemma_shape(re, row);
        }
    } else {
        // Some key conjunct is not TRUE, so the fold is not TRUE.
        if fold_both(xs) == tt() {
            lemma_fold_true(xs);
            assert forall|i: int| 0 <= i < cs.len() && sel[i] implies #[trigger] ptest(
                cs[i],
                row,
                true,
            ) == tt() by {
                assert(xs[i] == ptest(cs[i], row, true));
            }
        }
    }
}

proof fn lemma_row_congr(
    l: Seq<Val>,
    rs: Seq<Seq<Val>>,
    lk1: Seq<usize>,
    rk1: Seq<usize>,
    res1: Option<Expr>,
    lk2: Seq<usize>,
    rk2: Seq<usize>,
    res2: Option<Expr>,
)
    requires
        row_matches(l, rs, lk2, rk2, res2) is Ok,
        forall|j: int|
            0 <= j < rs.len() && (#[trigger] pair_holds(l, rs[j], lk2, rk2, res2)) is Ok
                ==> pair_holds(l, rs[j], lk1, rk1, res1) == pair_holds(l, rs[j], lk2, rk2, res2),
    ensures
        row_matches(l, rs, lk1, rk1, res1) == row_matches(l, rs, lk2, rk2, res2),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let rs1 = rs.drop_last();
        assert forall|j: int|
            0 <= j < rs1.len() && (#[trigger] pair_holds(l, rs1[j], lk2, rk2, res2)) is Ok
                implies pair_holds(l, rs1[j], lk1, rk1, res1) == pair_holds(
            l,
            rs1[j],
            lk2,
            rk2,
            res2,
        ) by {
            assert(rs1[j] == rs[j]);
        }
        lemma_row_congr(l, rs1, lk1, rk1, res1, lk2, rk2, res2);
        assert(pair_holds(l, rs[rs.len() - 1], lk2, rk2, res2) is Ok);
    }
}

proof fn lemma_join_congr(
    ls: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    lk1: Seq<usize>,
    rk1: Seq<usize>,
    res1: Option<Expr>,
    lk2: Seq<usize>,
    rk2: Seq<usize>,
    res2: Option<Expr>,
    lo: bool,
    w: nat,
)
    requires
        join_spec(ls, rs, lk2, rk2, res2, lo, w) is Ok,
        forall|i: int, j: int|
            0 <= i < ls.len() && 0 <= j < rs.len() && (#[trigger] pair_holds(
                ls[i],
                rs[j],
                lk2,
                rk2,
                res2,
            )) is Ok ==> pair_holds(ls[i], rs[j], lk1, rk1, res1) == pair_holds(
                ls[i],
                rs[j],
                lk2,
                rk2,
                res2,
            ),
    ensures
        join_spec(ls, rs, lk1, rk1, res1, lo, w) == join_spec(ls, rs, lk2, rk2, res2, lo, w),
    decreases ls.len(),
{
    if ls.len() > 0 {
        let ls1 = ls.drop_last();
        let n = ls.len() - 1;
        assert forall|i: int, j: int|
            0 <= i < ls1.len() && 0 <= j < rs.len() && (#[trigger] pair_holds(
                ls1[i],
                rs[j],
                lk2,
                rk2,
                res2,
            )) is Ok implies pair_holds(ls1[i], rs[j], lk1, rk1, res1) == pair_holds(
            ls1[i],
            rs[j],
            lk2,
            rk2,
            res2,
        ) by {
            assert(ls1[i] == ls[i]);
        }
        lemma_join_congr(ls1, rs, lk1, rk1, res1, lk2, rk2, res2, lo, w);
        assert forall|j: int|
            0 <= j < rs.len() && (#[trigger] pair_holds(ls[n], rs[j], lk2, rk2, res2)) is Ok
                implies pair_holds(ls[n], rs[j], lk1, rk1, res1) == pair_holds(
            ls[n],
            rs[j],
            lk2,
            rk2,
            res2,
        ) by {}
        lemma_row_congr(ls[n], rs, lk1, rk1, res1, lk2, rk2, res2);
    }
}

/// THEOREM (key extraction refines the reference join). Split the ON
/// condition into its conjuncts `cs = conj_spec(on)`; `sel[i]` marks the
/// hash-key conjuncts (each an `l.y = r.x` column equality); the residual
/// is an AND (any shape) of the total non-key conjuncts followed by the
/// other non-key conjuncts, each group in original order. If every left row
/// has width `lw`, every pair `l ++ r` conforms to `types`, and the
/// reference join (the whole ON on every pair) succeeds, then the hash join
/// returns exactly the same rows.
pub proof fn theorem_join_refines(
    ls: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    on: Expr,
    sel: Seq<bool>,
    residual: Option<Expr>,
    types: Seq<ColType>,
    lw: nat,
    left_outer: bool,
    w: nat,
)
    requires
        sel.len() == conj_spec(on).len(),
        forall|i: int|
            0 <= i < sel.len() && sel[i] ==> (#[trigger] equi_key_spec(conj_spec(on)[i], lw)) is Some,
        residual_of(residual, plan_resid(conj_spec(on), sel, types)),
        forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]).len() == lw,
        forall|i: int, j: int|
            0 <= i < ls.len() && 0 <= j < rs.len() ==> row_fits(#[trigger] ls[i] + #[trigger] rs[j], types),
        ref_join(ls, rs, on, left_outer, w) is Ok,
    ensures
        join_spec(
            ls,
            rs,
            plan_lk(conj_spec(on), sel, lw),
            plan_rk(conj_spec(on), sel, lw),
            residual,
            left_outer,
            w,
        ) == ref_join(ls, rs, on, left_outer, w),
{
    let cs = conj_spec(on);
    let e = Seq::<usize>::empty();
    assert forall|i: int, j: int|
        0 <= i < ls.len() && 0 <= j < rs.len() && (#[trigger] pair_holds(
            ls[i],
            rs[j],
            e,
            e,
            Some(on),
        )) is Ok implies pair_holds(
        ls[i],
        rs[j],
        plan_lk(cs, sel, lw),
        plan_rk(cs, sel, lw),
        residual,
    ) == pair_holds(ls[i], rs[j], e, e, Some(on)) by {
        assert(keys_match(ls[i], rs[j], e, e));
        assert(row_fits(ls[i] + rs[j], types));
        lemma_pair_refines(ls[i], rs[j], on, sel, residual, types, lw);
    }
    lemma_join_congr(
        ls,
        rs,
        plan_lk(cs, sel, lw),
        plan_rk(cs, sel, lw),
        residual,
        e,
        e,
        Some(on),
        left_outer,
        w,
    );
}

// ---- The planner's exact residual: `and_all(residual_total ++ residual_rest)` ----

proof fn lemma_conj_flat(e: Expr)
    ensures
        forall|k: int|
            0 <= k < conj_spec(e).len() ==> conj_spec(#[trigger] conj_spec(e)[k]) == seq![
                conj_spec(e)[k],
            ],
    decreases e,
{
    match e {
        Expr::Binary(op, a, b) => {
            if op == BinOp::And {
                lemma_conj_flat(*a);
                lemma_conj_flat(*b);
                let ca = conj_spec(*a);
                let cb = conj_spec(*b);
                assert forall|k: int|
                    0 <= k < conj_spec(e).len() implies conj_spec(
                    #[trigger] conj_spec(e)[k],
                ) == seq![conj_spec(e)[k]] by {
                    if k < ca.len() {
                        assert(conj_spec(e)[k] == ca[k]);
                    } else {
                        assert(conj_spec(e)[k] == cb[k - ca.len()]);
                    }
                }
            }
        },
        _ => {},
    }
}

proof fn lemma_and_all_conj(v: Seq<Expr>)
    requires
        v.len() > 0,
        forall|k: int| 0 <= k < v.len() ==> conj_spec(#[trigger] v[k]) == seq![v[k]],
    ensures
        conj_spec(and_fold(v)) == v,
    decreases v.len(),
{
    if v.len() == 1 {
        assert(seq![v[0]] =~= v);
    } else {
        let v1 = v.drop_last();
        assert forall|k: int| 0 <= k < v1.len() implies conj_spec(#[trigger] v1[k]) == seq![
            v1[k],
        ] by {
            assert(v1[k] == v[k]);
        }
        lemma_and_all_conj(v1);
        assert(conj_spec(v[v.len() - 1]) == seq![v[v.len() - 1]]);
        assert(v1 + seq![v.last()] =~= v);
    }
}

/// THEOREM (the planner's join step): `theorem_join_refines` with the
/// residual built exactly as the planner builds it,
/// `and_all(residual_total ++ residual_rest)`.
pub proof fn theorem_planner_join_refines(
    ls: Seq<Seq<Val>>,
    rs: Seq<Seq<Val>>,
    on: Expr,
    sel: Seq<bool>,
    types: Seq<ColType>,
    lw: nat,
    left_outer: bool,
    w: nat,
)
    requires
        sel.len() == conj_spec(on).len(),
        forall|i: int|
            0 <= i < sel.len() && sel[i] ==> (#[trigger] equi_key_spec(conj_spec(on)[i], lw)) is Some,
        forall|i: int| 0 <= i < ls.len() ==> (#[trigger] ls[i]).len() == lw,
        forall|i: int, j: int|
            0 <= i < ls.len() && 0 <= j < rs.len() ==> row_fits(#[trigger] ls[i] + #[trigger] rs[j], types),
        ref_join(ls, rs, on, left_outer, w) is Ok,
    ensures
        join_spec(
            ls,
            rs,
            plan_lk(conj_spec(on), sel, lw),
            plan_rk(conj_spec(on), sel, lw),
            and_all_spec(plan_resid(conj_spec(on), sel, types)),
            left_outer,
            w,
        ) == ref_join(ls, rs, on, left_outer, w),
{
    let cs = conj_spec(on);
    let p = |c: Expr| conj_spec(c) == seq![c];
    lemma_conj_flat(on);
    assert forall|i: int| 0 <= i < cs.len() implies p(#[trigger] cs[i]) by {}
    lemma_resid_all(cs, sel, types, true, p);
    lemma_resid_all(cs, sel, types, false, p);
    let t = resid(cs, sel, types, true);
    let u = resid(cs, sel, types, false);
    let v = t + u;
    if v.len() > 0 {
        assert forall|k: int| 0 <= k < v.len() implies conj_spec(#[trigger] v[k]) == seq![v[k]] by {
            if k < t.len() {
                assert(v[k] == t[k]);
                assert(p(t[k]));
            } else {
                assert(v[k] == u[k - t.len()]);
                assert(p(u[k - t.len()]));
            }
        }
        lemma_and_all_conj(v);
    }
    theorem_join_refines(ls, rs, on, sel, and_all_spec(v), types, lw, left_outer, w);
}

/// The planner classifies conjuncts with the types of all tables; for a
/// conjunct that reads only the first `n` columns this is the same as
/// using the types of those columns.
pub proof fn lemma_sty_prefix(e: Expr, types: Seq<ColType>, n: nat)
    requires
        cols_below(e, n),
        n <= types.len(),
    ensures
        sty_spec(e, types.take(n as int)) == sty_spec(e, types),
        pred_total_spec(e, types.take(n as int)) == pred_total_spec(e, types),
    decreases e,
{
    match e {
        Expr::Unary(_, x) => {
            lemma_sty_prefix(*x, types, n);
        },
        Expr::Binary(_, a, b) => {
            lemma_sty_prefix(*a, types, n);
            lemma_sty_prefix(*b, types, n);
        },
        _ => {},
    }
}

} // verus!
