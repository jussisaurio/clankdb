//! The byte encoding of a leaf, for a page file.
//!
//! A leaf encodes as its row count and its column count (u64 each), its keys,
//! then each column: a tag byte (0 integer, 1 text), one flag byte per row (1
//! for a value, 0 for null), then the values (i64 each), or the text offsets
//! (u64 each, one more than the rows) and the text bytes. The keys start with
//! a format byte: 0 when every key is a word ([`Key::W`], so every leaf of an
//! integer-keyed tree), each key then a u64; 1 otherwise, each key then its
//! length (u64) and its bytes. Format 1 is only for a leaf with rows. A
//! decoded format-0 key is a word, a format-1 key is bytes ([`Key::B`]).
//! Integers are little-endian. [`Leaf::encode`] appends [`Leaf::bytes`];
//! [`Leaf::decode`] accepts exactly the encodings of leaves and returns a
//! leaf with the rows and schema of the leaf that was encoded.
use super::*;
use crate::storage::StorageError;
use vstd::bytes::*;
use vstd::slice::*;

/// Little-endian round-trip facts, as a broadcast lemma. It lives in its own
/// module because a module-level `broadcast use` must not cover the lemma's
/// own definition.
mod le {
    // Used only by ghost code, which rustc builds erase.
    #[cfg(verus_keep_ghost)]
    use vstd::bytes::*;
    use vstd::prelude::*;

    verus! {

    pub broadcast proof fn lemma_u64_le(x: u64)
        ensures
            (#[trigger] spec_u64_to_le_bytes(x)).len() == 8,
            spec_u64_from_le_bytes(spec_u64_to_le_bytes(x)) == x,
    {
        lemma_auto_spec_u64_to_from_le_bytes();
    }

    } // verus!
}

verus! {

broadcast use {le::lemma_u64_le, group_bytes_lt};

// ---------------------------------------------------------------- encoding

/// The spec view of a column: its fields as sequences.
pub enum ColV {
    Int { vals: Seq<i64>, valid: Seq<bool> },
    Text { offsets: Seq<usize>, data: Seq<u8>, valid: Seq<bool> },
}

pub open spec fn colv(c: Column) -> ColV {
    match c {
        Column::Int { vals, valid } => ColV::Int { vals: vals@, valid: valid@ },
        Column::Text { offsets, data, valid } => ColV::Text {
            offsets: offsets@,
            data: data@,
            valid: valid@,
        },
    }
}

pub open spec fn colvs(cs: Seq<Column>) -> Seq<ColV> {
    cs.map_values(|c: Column| colv(c))
}

/// A well-formed column view with `n` rows (`Column::wf`).
pub open spec fn colv_ok(c: ColV, n: nat) -> bool {
    match c {
        ColV::Int { vals, valid } => vals.len() == n && valid.len() == n,
        ColV::Text { offsets, data, valid } => {
            &&& valid.len() == n
            &&& offsets.len() == n + 1
            &&& offsets[0] == 0
            &&& offsets[n as int] == data.len()
            &&& forall|i: int, j: int|
                0 <= i <= j < offsets.len() ==> #[trigger] offsets[i] <= #[trigger] offsets[j]
        },
    }
}

pub open spec fn colvs_ok(s: Seq<ColV>, n: nat) -> bool {
    forall|c: int| 0 <= c < s.len() ==> colv_ok(#[trigger] s[c], n)
}

pub open spec fn enc_u64(x: u64) -> Seq<u8> {
    spec_u64_to_le_bytes(x)
}

/// Two's-complement bit pattern of an i64.
pub open spec fn i64_bits(x: i64) -> u64 {
    (if x >= 0 {
        x as int
    } else {
        x + 0x1_0000_0000_0000_0000
    }) as u64
}

pub open spec fn flag(x: bool) -> u8 {
    if x {
        1u8
    } else {
        0u8
    }
}

/// The concatenated encodings `f` of the items of `s`.
pub open spec fn bcat<A>(s: Seq<A>, f: spec_fn(A) -> Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        bcat(s.drop_last(), f) + f(s.last())
    }
}

pub open spec fn int_enc() -> spec_fn(i64) -> Seq<u8> {
    |k: i64| enc_u64(i64_bits(k))
}

pub open spec fn off_enc() -> spec_fn(usize) -> Seq<u8> {
    |o: usize| enc_u64(o as u64)
}

pub open spec fn flag_enc() -> spec_fn(bool) -> Seq<u8> {
    |x: bool| seq![flag(x)]
}

pub open spec fn col_enc() -> spec_fn(ColV) -> Seq<u8> {
    |c: ColV| enc_col(c)
}

pub open spec fn enc_col(c: ColV) -> Seq<u8> {
    match c {
        ColV::Int { vals, valid } => seq![0u8] + bcat(valid, flag_enc()) + bcat(vals, int_enc()),
        ColV::Text { offsets, data, valid } => seq![1u8] + bcat(valid, flag_enc()) + bcat(
            offsets,
            off_enc(),
        ) + data,
    }
}

/// Every key is a word.
pub open spec fn all_w(k: Seq<Key>) -> bool {
    forall|i: int| 0 <= i < k.len() ==> (#[trigger] k[i]) is W
}

/// A word key as a u64 (format 0, whose keys are all words).
pub open spec fn wkey_enc() -> spec_fn(Key) -> Seq<u8> {
    |k: Key|
        match k {
            Key::W(w) => enc_u64(w),
            Key::B(_) => enc_u64(0),
        }
}

/// A key as its length and its bytes (format 1).
pub open spec fn bkey_enc() -> spec_fn(Key) -> Seq<u8> {
    |k: Key| enc_u64(k@.len() as u64) + k@
}

pub open spec fn enc_keys(k: Seq<Key>) -> Seq<u8> {
    if all_w(k) {
        seq![0u8] + bcat(k, wkey_enc())
    } else {
        seq![1u8] + bcat(k, bkey_enc())
    }
}

/// The byte strings of keys.
pub open spec fn kviews(k: Seq<Key>) -> Seq<Seq<u8>> {
    k.map_values(|x: Key| x@)
}

pub open spec fn enc_leaf(keys: Seq<Key>, cols: Seq<ColV>) -> Seq<u8> {
    enc_u64(keys.len() as u64) + enc_u64(cols.len() as u64) + enc_keys(keys) + bcat(
        cols,
        col_enc(),
    )
}

impl Leaf {
    /// The encoding of this leaf.
    pub closed spec fn bytes(&self) -> Seq<u8> {
        enc_leaf(self.keys@, colvs(self.cols@))
    }
}

// ------------------------------------------------------------ byte lemmas

/// `e` occurs in `b` at offset `p`.
pub open spec fn prefix_at(b: Seq<u8>, p: int, e: Seq<u8>) -> bool {
    0 <= p && p + e.len() <= b.len() && b.subrange(p, p + e.len()) == e
}

/// An occurrence of `x + y` is an occurrence of `x` followed by one of `y`.
proof fn lemma_prefix_cat(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>)
    ensures
        prefix_at(b, p, x + y) <==> (prefix_at(b, p, x) && prefix_at(b, p + x.len(), y)),
{
    let xy = x + y;
    if prefix_at(b, p, xy) {
        assert(b.subrange(p, p + x.len()) =~= x) by {
            assert forall|i: int| 0 <= i < x.len() implies b.subrange(p, p + x.len())[i] == x[i] by {
                assert(b.subrange(p, p + xy.len())[i] == xy[i]);
            }
        }
        assert(b.subrange(p + x.len(), p + x.len() + y.len()) =~= y) by {
            assert forall|i: int| 0 <= i < y.len() implies b.subrange(
                p + x.len(),
                p + x.len() + y.len(),
            )[i] == y[i] by {
                assert(b.subrange(p, p + xy.len())[x.len() + i] == xy[x.len() + i]);
            }
        }
    }
    if prefix_at(b, p, x) && prefix_at(b, p + x.len(), y) {
        assert(b.subrange(p, p + xy.len()) =~= xy) by {
            assert forall|i: int| 0 <= i < xy.len() implies b.subrange(p, p + xy.len())[i]
                == xy[i] by {
                if i < x.len() {
                    assert(b.subrange(p, p + x.len())[i] == x[i]);
                } else {
                    assert(b.subrange(p + x.len(), p + x.len() + y.len())[i - x.len()] == y[i
                        - x.len()]);
                }
            }
        }
    }
}

proof fn lemma_prefix_cat3(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>, z: Seq<u8>)
    ensures
        prefix_at(b, p, x + y + z) <==> (prefix_at(b, p, x) && prefix_at(b, p + x.len(), y)
            && prefix_at(b, p + x.len() + y.len(), z)),
{
    lemma_prefix_cat(b, p, x + y, z);
    lemma_prefix_cat(b, p, x, y);
}

proof fn lemma_prefix_cat4(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>, z: Seq<u8>, w: Seq<u8>)
    ensures
        prefix_at(b, p, x + y + z + w) <==> (prefix_at(b, p, x) && prefix_at(b, p + x.len(), y)
            && prefix_at(b, p + x.len() + y.len(), z) && prefix_at(
            b,
            p + x.len() + y.len() + z.len(),
            w,
        )),
{
    lemma_prefix_cat(b, p, x + y + z, w);
    lemma_prefix_cat3(b, p, x, y, z);
}

proof fn lemma_prefix_byte(b: Seq<u8>, p: int, t: u8)
    ensures
        prefix_at(b, p, seq![t]) <==> (0 <= p < b.len() && b[p] == t),
{
    if 0 <= p < b.len() && b[p] == t {
        assert(b.subrange(p, p + 1) =~= seq![t]);
    }
    if prefix_at(b, p, seq![t]) {
        assert(b.subrange(p, p + 1)[0] == b[p]);
    }
}

proof fn lemma_prefix_eq(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>)
    ensures
        prefix_at(b, p, x) && prefix_at(b, p, y) && x.len() == y.len() ==> x == y,
{
}

proof fn lemma_i64_bits_inj(a: i64, b: i64)
    requires
        i64_bits(a) == i64_bits(b),
    ensures
        a == b,
{
}

// ------------------------------------------------------------ list lemmas

proof fn lemma_bcat_push<A>(s: Seq<A>, f: spec_fn(A) -> Seq<u8>, a: A)
    ensures
        bcat(s.push(a), f) == bcat(s, f) + f(a),
{
    assert(s.push(a).drop_last() =~= s);
}

proof fn lemma_bcat_snoc<A>(s: Seq<A>, f: spec_fn(A) -> Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        bcat(s.take(i + 1), f) == bcat(s.take(i), f) + f(s[i]),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

proof fn lemma_bcat_prefix<A>(b: Seq<u8>, p: int, s: Seq<A>, f: spec_fn(A) -> Seq<u8>, i: int)
    requires
        prefix_at(b, p, bcat(s, f)),
        0 <= i <= s.len(),
    ensures
        prefix_at(b, p, bcat(s.take(i), f)),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_prefix_cat(b, p, bcat(s.drop_last(), f), f(s.last()));
        lemma_bcat_prefix(b, p, s.drop_last(), f, i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

/// Item `i` of an encoded list sits right after the first `i` items.
proof fn lemma_bcat_step<A>(b: Seq<u8>, p: int, s: Seq<A>, f: spec_fn(A) -> Seq<u8>, i: int)
    requires
        prefix_at(b, p, bcat(s, f)),
        0 <= i < s.len(),
    ensures
        bcat(s.take(i + 1), f) == bcat(s.take(i), f) + f(s[i]),
        prefix_at(b, p + bcat(s.take(i), f).len(), f(s[i])),
{
    lemma_bcat_prefix(b, p, s, f, i + 1);
    lemma_bcat_snoc(s, f, i);
    lemma_prefix_cat(b, p, bcat(s.take(i), f), f(s[i]));
}

proof fn lemma_bcat_width<A>(s: Seq<A>, f: spec_fn(A) -> Seq<u8>, w: nat)
    requires
        forall|a: A| #[trigger] f(a).len() == w,
    ensures
        bcat(s, f).len() == w * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_bcat_width(s.drop_last(), f, w);
        assert(f(s.last()).len() == w);
        assert(w * (s.len() - 1) + w == w * s.len()) by (nonlinear_arith);
    }
}

proof fn lemma_bcat_min<A>(s: Seq<A>, f: spec_fn(A) -> Seq<u8>)
    requires
        forall|a: A| #[trigger] f(a).len() >= 1,
    ensures
        bcat(s, f).len() >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_bcat_min(s.drop_last(), f);
        assert(f(s.last()).len() >= 1);
    }
}

proof fn lemma_wkey_len(k: Key)
    ensures
        wkey_enc()(k).len() == 8,
{
    match k {
        Key::W(w) => assert(enc_u64(w).len() == 8),
        Key::B(_) => assert(enc_u64(0).len() == 8),
    }
}

proof fn lemma_bkey_len(k: Key)
    ensures
        bkey_enc()(k).len() == 8 + k@.len(),
{
    assert(enc_u64(k@.len() as u64).len() == 8);
}

proof fn lemma_keys_min(k: Seq<Key>)
    ensures
        enc_keys(k).len() >= 1 + k.len(),
{
    assert forall|x: Key| #[trigger] wkey_enc()(x).len() >= 1 by {
        lemma_wkey_len(x);
    }
    assert forall|x: Key| #[trigger] bkey_enc()(x).len() >= 1 by {
        lemma_bkey_len(x);
    }
    lemma_bcat_min(k, wkey_enc());
    lemma_bcat_min(k, bkey_enc());
}

/// Keys with equal byte strings have equal format-1 encodings.
proof fn lemma_bcat_kviews(a: Seq<Key>, c: Seq<Key>)
    requires
        kviews(a) == kviews(c),
    ensures
        bcat(a, bkey_enc()) == bcat(c, bkey_enc()),
    decreases a.len(),
{
    assert(a.len() == kviews(a).len());
    assert(c.len() == kviews(c).len());
    if a.len() > 0 {
        assert(kviews(a.drop_last()) =~= kviews(c.drop_last())) by {
            assert forall|i: int| 0 <= i < a.len() - 1 implies #[trigger] kviews(a.drop_last())[i]
                == kviews(c.drop_last())[i] by {
                assert(kviews(a)[i] == kviews(c)[i]);
            }
        }
        lemma_bcat_kviews(a.drop_last(), c.drop_last());
        assert(kviews(a)[a.len() - 1] == kviews(c)[a.len() - 1]);
    }
}

/// The parts of encoded keys.
proof fn lemma_keys_split(b: Seq<u8>, p: int, s: Seq<Key>)
    requires
        0 <= p,
    ensures
        all_w(s) ==> (prefix_at(b, p, enc_keys(s)) <==> (p < b.len() && b[p] == 0
            && prefix_at(b, p + 1, bcat(s, wkey_enc())))),
        !all_w(s) ==> s.len() > 0 && (prefix_at(b, p, enc_keys(s)) <==> (p < b.len() && b[p]
            == 1 && prefix_at(b, p + 1, bcat(s, bkey_enc())))),
{
    lemma_prefix_cat(b, p, seq![0u8], bcat(s, wkey_enc()));
    lemma_prefix_cat(b, p, seq![1u8], bcat(s, bkey_enc()));
    lemma_prefix_byte(b, p, 0u8);
    lemma_prefix_byte(b, p, 1u8);
}

proof fn lemma_flag_width(s: Seq<bool>)
    ensures
        bcat(s, flag_enc()).len() == s.len(),
{
    assert forall|x: bool| #[trigger] flag_enc()(x).len() == 1 by {}
    lemma_bcat_width(s, flag_enc(), 1);
}

proof fn lemma_col_min(s: Seq<ColV>)
    ensures
        bcat(s, col_enc()).len() >= s.len(),
{
    assert forall|c: ColV| #[trigger] col_enc()(c).len() >= 1 by {
        match c {
            ColV::Int { vals, valid } => {
                assert(enc_col(c) == seq![0u8] + bcat(valid, flag_enc()) + bcat(vals, int_enc()));
            },
            ColV::Text { offsets, data, valid } => {
                assert(enc_col(c) == seq![1u8] + bcat(valid, flag_enc()) + bcat(offsets, off_enc())
                    + data);
            },
        }
    }
    lemma_bcat_min(s, col_enc());
}

// ------------------------------------------------------------ meaning lemmas

proof fn lemma_colv_ok(c: Column, n: nat)
    ensures
        colv_ok(colv(c), n) <==> (c.wf() && c.spec_len() == n),
{
}

proof fn lemma_colvs_ok(cs: Seq<Column>, n: nat)
    ensures
        colvs_ok(colvs(cs), n) <==> cols_ok(cs, n),
{
    if colvs_ok(colvs(cs), n) {
        assert forall|c: int| 0 <= c < cs.len() implies #[trigger] cs[c].wf() && cs[c].spec_len() == n by {
            lemma_colv_ok(cs[c], n);
            assert(colvs(cs)[c] == colv(cs[c]));
        }
    }
    if cols_ok(cs, n) {
        assert forall|c: int| 0 <= c < colvs(cs).len() implies colv_ok(#[trigger] colvs(cs)[c], n) by {
            lemma_colv_ok(cs[c], n);
        }
    }
}

proof fn lemma_colvs_push(cs: Seq<Column>, c: Column)
    ensures
        colvs(cs.push(c)) == colvs(cs).push(colv(c)),
{
    assert(colvs(cs.push(c)) =~= colvs(cs).push(colv(c)));
}

/// Columns with equal views have equal values and types.
proof fn lemma_colv_same(a: Column, b: Column)
    requires
        colv(a) == colv(b),
    ensures
        forall|i: int| a.val(i) == b.val(i),
        a.ty() == b.ty(),
{
    match a {
        Column::Int { vals, valid } => match b {
            Column::Int { vals: v2, valid: f2 } => {
                assert(vals@ == v2@ && valid@ == f2@);
            },
            Column::Text { .. } => {},
        },
        Column::Text { offsets, data, valid } => match b {
            Column::Int { .. } => {},
            Column::Text { offsets: o2, data: d2, valid: f2 } => {
                assert(offsets@ == o2@ && data@ == d2@ && valid@ == f2@);
            },
        },
    }
}

/// Leaves with equal key and column views have equal rows and schemas.
proof fn lemma_leaf_same(l: Leaf, x: Leaf)
    requires
        kviews(l.keys@) == kviews(x.keys@),
        colvs(l.cols@) == colvs(x.cols@),
    ensures
        l.entries() == x.entries(),
        l.schema() == x.schema(),
{
    let a = l.cols@;
    let b = x.cols@;
    assert(a.len() == colvs(a).len());
    assert(b.len() == colvs(b).len());
    assert forall|c: int| #![trigger a[c]] 0 <= c < a.len() implies (forall|i: int| #[trigger] a[c].val(i)
        == b[c].val(i)) && a[c].ty() == b[c].ty() by {
        assert(colvs(a)[c] == colv(a[c]));
        assert(colvs(b)[c] == colv(b[c]));
        lemma_colv_same(a[c], b[c]);
    }
    assert(l.keys@.len() == kviews(l.keys@).len());
    assert(x.keys@.len() == kviews(x.keys@).len());
    assert forall|i: int| #![trigger row_at(a, i)] 0 <= i < l.keys@.len() implies row_at(a, i)
        == row_at(b, i) && l.keys@[i]@ == x.keys@[i]@ by {
        assert(row_at(a, i) =~= row_at(b, i));
        assert(kviews(l.keys@)[i] == kviews(x.keys@)[i]);
    }
    if keys_strict(l.keys@) {
        lemma_kviews_strict(l.keys@, x.keys@);
    }
    if keys_strict(x.keys@) {
        lemma_kviews_strict(x.keys@, l.keys@);
    }
    assert(raw_entries(l.keys@, a) =~= raw_entries(x.keys@, b));
    assert(l.schema() =~= x.schema());
}

// ------------------------------------------------------------ exec: write

fn push_u64(out: &mut Vec<u8>, x: u64)
    ensures
        final(out)@ == old(out)@ + enc_u64(x),
{
    proof {
        spec_u64_to_le_bytes_to_open(x);
    }
    out.push((x & 0xff) as u8);
    out.push(((x >> 8) & 0xff) as u8);
    out.push(((x >> 16) & 0xff) as u8);
    out.push(((x >> 24) & 0xff) as u8);
    out.push(((x >> 32) & 0xff) as u8);
    out.push(((x >> 40) & 0xff) as u8);
    out.push(((x >> 48) & 0xff) as u8);
    out.push(((x >> 56) & 0xff) as u8);
    assert(out@ =~= old(out)@ + spec_u64_to_le_bytes(x));
}

fn i64_to_bits(k: i64) -> (r: u64)
    ensures
        r == i64_bits(k),
{
    if k >= 0 {
        k as u64
    } else {
        u64::MAX - ((-(k + 1)) as u64)
    }
}

fn bits_to_i64(u: u64) -> (r: i64)
    ensures
        i64_bits(r) == u,
{
    if u <= i64::MAX as u64 {
        u as i64
    } else {
        -((u64::MAX - u) as i64) - 1
    }
}

fn push_ints(out: &mut Vec<u8>, v: &Vec<i64>)
    ensures
        final(out)@ == old(out)@ + bcat(v@, int_enc()),
{
    let mut i: usize = 0;
    assert(v@.take(0) =~= Seq::<i64>::empty());
    assert(out@ =~= old(out)@ + bcat(v@.take(0), int_enc()));
    while i < v.len()
        invariant
            i <= v@.len(),
            out@ == old(out)@ + bcat(v@.take(i as int), int_enc()),
        decreases v@.len() - i,
    {
        let ghost pre = out@;
        push_u64(out, i64_to_bits(v[i]));
        proof {
            lemma_bcat_snoc(v@, int_enc(), i as int);
            assert(out@ =~= old(out)@ + bcat(v@.take(i + 1), int_enc()));
        }
        i += 1;
    }
    assert(v@.take(v@.len() as int) =~= v@);
}

fn push_offs(out: &mut Vec<u8>, v: &Vec<usize>)
    ensures
        final(out)@ == old(out)@ + bcat(v@, off_enc()),
{
    let mut i: usize = 0;
    assert(v@.take(0) =~= Seq::<usize>::empty());
    assert(out@ =~= old(out)@ + bcat(v@.take(0), off_enc()));
    while i < v.len()
        invariant
            i <= v@.len(),
            out@ == old(out)@ + bcat(v@.take(i as int), off_enc()),
        decreases v@.len() - i,
    {
        push_u64(out, v[i] as u64);
        proof {
            lemma_bcat_snoc(v@, off_enc(), i as int);
            assert(out@ =~= old(out)@ + bcat(v@.take(i + 1), off_enc()));
        }
        i += 1;
    }
    assert(v@.take(v@.len() as int) =~= v@);
}

fn push_flags(out: &mut Vec<u8>, v: &Vec<bool>)
    ensures
        final(out)@ == old(out)@ + bcat(v@, flag_enc()),
{
    let mut i: usize = 0;
    assert(v@.take(0) =~= Seq::<bool>::empty());
    assert(out@ =~= old(out)@ + bcat(v@.take(0), flag_enc()));
    while i < v.len()
        invariant
            i <= v@.len(),
            out@ == old(out)@ + bcat(v@.take(i as int), flag_enc()),
        decreases v@.len() - i,
    {
        out.push(if v[i] {
            1u8
        } else {
            0u8
        });
        proof {
            lemma_bcat_snoc(v@, flag_enc(), i as int);
            assert(out@ =~= old(out)@ + bcat(v@.take(i + 1), flag_enc()));
        }
        i += 1;
    }
    assert(v@.take(v@.len() as int) =~= v@);
}

/// Every key is a word.
fn keys_all_w(k: &Keys) -> (r: bool)
    ensures
        r == all_w(k@),
{
    let v = match k {
        Keys::W(_) => {
            assert forall|j: int| 0 <= j < k@.len() implies (#[trigger] k@[j]) is W by {
                assert(k@[j] == Key::W(k->W_0@[j]));
            }
            return true;
        },
        Keys::B(v) => v,
    };
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            k@ == v@,
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]) is W,
        decreases v@.len() - i,
    {
        if let Key::B(_) = &v[i] {
            assert(!(k@[i as int] is W));
            return false;
        }
        i += 1;
    }
    true
}

fn push_wkeys(out: &mut Vec<u8>, k: &Keys)
    ensures
        final(out)@ == old(out)@ + bcat(k@, wkey_enc()),
{
    match k {
        Keys::W(v) => push_words(out, v),
        Keys::B(v) => push_wkey_vec(out, v),
    }
}

fn push_words(out: &mut Vec<u8>, v: &Vec<u64>)
    ensures
        final(out)@ == old(out)@ + bcat(wkeys(v@), wkey_enc()),
{
    let ghost k = wkeys(v@);
    let mut i: usize = 0;
    assert(k.take(0) =~= Seq::<Key>::empty());
    assert(out@ =~= old(out)@ + bcat(k.take(0), wkey_enc()));
    while i < v.len()
        invariant
            i <= v@.len(),
            k == wkeys(v@),
            out@ == old(out)@ + bcat(k.take(i as int), wkey_enc()),
        decreases v@.len() - i,
    {
        push_u64(out, v[i]);
        proof {
            lemma_bcat_snoc(k, wkey_enc(), i as int);
            assert(k[i as int] == Key::W(v@[i as int]));
            assert(wkey_enc()(k[i as int]) == enc_u64(v@[i as int]));
            assert(out@ =~= old(out)@ + bcat(k.take(i + 1), wkey_enc()));
        }
        i += 1;
    }
    assert(k.take(k.len() as int) =~= k);
}

fn push_wkey_vec(out: &mut Vec<u8>, v: &Vec<Key>)
    ensures
        final(out)@ == old(out)@ + bcat(v@, wkey_enc()),
{
    let mut i: usize = 0;
    assert(v@.take(0) =~= Seq::<Key>::empty());
    assert(out@ =~= old(out)@ + bcat(v@.take(0), wkey_enc()));
    while i < v.len()
        invariant
            i <= v@.len(),
            out@ == old(out)@ + bcat(v@.take(i as int), wkey_enc()),
        decreases v@.len() - i,
    {
        let w = match &v[i] {
            Key::W(w) => *w,
            Key::B(_) => 0,
        };
        push_u64(out, w);
        proof {
            lemma_bcat_snoc(v@, wkey_enc(), i as int);
            assert(wkey_enc()(v@[i as int]) == enc_u64(w));
            assert(out@ =~= old(out)@ + bcat(v@.take(i + 1), wkey_enc()));
        }
        i += 1;
    }
    assert(v@.take(v@.len() as int) =~= v@);
}

/// Appends a length and the bytes `b`.
fn push_bytes(out: &mut Vec<u8>, b: &[u8])
    ensures
        final(out)@ == old(out)@ + (enc_u64(b@.len() as u64) + b@),
{
    push_u64(out, b.len() as u64);
    let ghost pre = out@;
    out.extend_from_slice(b);
    assert(out@ =~= pre + b@);
    assert(out@ =~= old(out)@ + (enc_u64(b@.len() as u64) + b@));
}

fn push_bkeys(out: &mut Vec<u8>, k: &Keys)
    requires
        !all_w(k@),
    ensures
        final(out)@ == old(out)@ + bcat(k@, bkey_enc()),
{
    let v = match k {
        Keys::W(_) => {
            proof {
                assert forall|j: int| 0 <= j < k@.len() implies (#[trigger] k@[j]) is W by {
                    assert(k@[j] == Key::W(k->W_0@[j]));
                }
                assert(false);
            }
            return;
        },
        Keys::B(v) => v,
    };
    let mut i: usize = 0;
    assert(v@.take(0) =~= Seq::<Key>::empty());
    assert(out@ =~= old(out)@ + bcat(v@.take(0), bkey_enc()));
    while i < v.len()
        invariant
            i <= v@.len(),
            out@ == old(out)@ + bcat(v@.take(i as int), bkey_enc()),
        decreases v@.len() - i,
    {
        match &v[i] {
            Key::B(b) => push_bytes(out, b.as_slice()),
            Key::W(_) => {
                // A word in a leaf that also holds byte keys (not in a tree
                // of words): rare, so it may allocate.
                let b = v[i].to_bytes();
                push_bytes(out, b.as_slice());
            },
        }
        proof {
            lemma_bcat_snoc(v@, bkey_enc(), i as int);
            assert(out@ =~= old(out)@ + bcat(v@.take(i + 1), bkey_enc()));
        }
        i += 1;
    }
    assert(v@.take(v@.len() as int) =~= v@);
}

fn push_col(out: &mut Vec<u8>, c: &Column)
    ensures
        final(out)@ == old(out)@ + enc_col(colv(*c)),
{
    match c {
        Column::Int { vals, valid } => {
            out.push(0u8);
            push_flags(out, valid);
            push_ints(out, vals);
            assert(out@ =~= old(out)@ + enc_col(colv(*c)));
        },
        Column::Text { offsets, data, valid } => {
            out.push(1u8);
            push_flags(out, valid);
            push_offs(out, offsets);
            let ghost pre = out@;
            out.extend_from_slice(data.as_slice());
            assert(out@ =~= pre + data@);
            assert(out@ =~= old(out)@ + enc_col(colv(*c)));
        },
    }
}

impl Leaf {
    /// Appends the encoding of this leaf to `out`.
    pub fn encode(&self, out: &mut Vec<u8>)
        ensures
            final(out)@ == old(out)@ + self.bytes(),
    {
        push_u64(out, self.keys.len() as u64);
        push_u64(out, self.cols.len() as u64);
        let ghost pre = out@;
        if keys_all_w(&self.keys) {
            out.push(0u8);
            push_wkeys(out, &self.keys);
        } else {
            out.push(1u8);
            push_bkeys(out, &self.keys);
        }
        assert(out@ =~= pre + enc_keys(self.keys@));
        let ghost head = out@;
        let ghost cv = colvs(self.cols@);
        let mut i: usize = 0;
        assert(cv.take(0) =~= Seq::<ColV>::empty());
        assert(out@ =~= head + bcat(cv.take(0), col_enc()));
        while i < self.cols.len()
            invariant
                i <= self.cols@.len(),
                cv == colvs(self.cols@),
                out@ == head + bcat(cv.take(i as int), col_enc()),
            decreases self.cols@.len() - i,
        {
            push_col(out, &self.cols[i]);
            proof {
                lemma_bcat_snoc(cv, col_enc(), i as int);
                assert(cv[i as int] == colv(self.cols@[i as int]));
                assert(out@ =~= head + bcat(cv.take(i + 1), col_enc()));
            }
            i += 1;
        }
        assert(cv.take(cv.len() as int) =~= cv);
        assert(out@ =~= old(out)@ + self.bytes());
    }
}

// ------------------------------------------------------------- exec: read

/// Reads a little-endian u64 at `p`.
fn read_u64(b: &[u8], p: usize) -> (r: Option<(u64, usize)>)
    ensures
        r is None <==> p + 8 > b@.len(),
        r matches Some((x, q)) ==> q == p + 8 && prefix_at(b@, p as int, enc_u64(x)),
{
    proof {
        lemma_auto_spec_u64_to_from_le_bytes();
    }
    if p > b.len() || b.len() - p < 8 {
        return None;
    }
    let x = u64_from_le_bytes(slice_subrange(b, p, p + 8));
    assert(spec_u64_to_le_bytes(x) == b@.subrange(p as int, p + 8));
    Some((x, p + 8))
}

fn parse_ints(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<i64>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> v@.len() == n && q == p + bcat(v@, int_enc()).len() && q
            <= b@.len() && prefix_at(b@, p as int, bcat(v@, int_enc())),
        forall|s: Seq<i64>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, int_enc())) ==> (r matches Some(
                (v, q),
            ) && v@ == s),
{
    let mut v: Vec<i64> = Vec::new();
    let mut q = p;
    let mut i: usize = 0;
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            v@.len() == i,
            q == p + bcat(v@, int_enc()).len(),
            prefix_at(b@, p as int, bcat(v@, int_enc())),
            forall|s: Seq<i64>|
                s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, int_enc())) ==> v@
                    == s.take(i as int),
        decreases n - i,
    {
        match read_u64(b, q) {
            None => {
                proof {
                    assert forall|s: Seq<i64>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, int_enc()),
                        ) implies false by {
                        lemma_bcat_step(b@, p as int, s, int_enc(), i as int);
                        assert(enc_u64(i64_bits(s[i as int])).len() == 8);
                    }
                }
                return None;
            },
            Some((x, q2)) => {
                let k = bits_to_i64(x);
                let ghost old_v = v@;
                v.push(k);
                proof {
                    lemma_bcat_push(old_v, int_enc(), k);
                    assert(v@ == old_v.push(k));
                    lemma_prefix_cat(b@, p as int, bcat(old_v, int_enc()), enc_u64(i64_bits(k)));
                    assert forall|s: Seq<i64>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, int_enc()),
                        ) implies v@ == s.take(i + 1) by {
                        lemma_bcat_step(b@, p as int, s, int_enc(), i as int);
                        lemma_prefix_eq(b@, q as int, enc_u64(i64_bits(s[i as int])), enc_u64(x));
                        lemma_i64_bits_inj(s[i as int], k);
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<i64>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, int_enc())) implies v@
            == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((v, q))
}

/// Reads `n` format-0 keys at `p`.
fn parse_wkeys(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<u64>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> wkeys(v@).len() == n && q == p + bcat(wkeys(v@), wkey_enc()).len()
            && q <= b@.len() && prefix_at(b@, p as int, bcat(wkeys(v@), wkey_enc())),
        forall|s: Seq<Key>|
            s.len() == n && all_w(s) && #[trigger] prefix_at(b@, p as int, bcat(s, wkey_enc()))
                ==> (r matches Some((v, q)) && wkeys(v@) == s),
{
    let mut w: Vec<u64> = Vec::with_capacity(n);
    let ghost mut v = wkeys(w@);
    let mut q = p;
    let mut i: usize = 0;
    assert(v =~= Seq::<Key>::empty());
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            v == wkeys(w@),
            v.len() == i,
            q == p + bcat(v, wkey_enc()).len(),
            prefix_at(b@, p as int, bcat(v, wkey_enc())),
            forall|s: Seq<Key>|
                s.len() == n && all_w(s) && #[trigger] prefix_at(b@, p as int, bcat(s, wkey_enc()))
                    ==> v == s.take(i as int),
        decreases n - i,
    {
        match read_u64(b, q) {
            None => {
                proof {
                    assert forall|s: Seq<Key>|
                        s.len() == n && all_w(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, wkey_enc()),
                        ) implies false by {
                        lemma_bcat_step(b@, p as int, s, wkey_enc(), i as int);
                        lemma_wkey_len(s[i as int]);
                    }
                }
                return None;
            },
            Some((x, q2)) => {
                let ghost k = Key::W(x);
                let ghost old_v = v;
                w.push(x);
                proof {
                    v = wkeys(w@);
                    assert(v =~= old_v.push(k));
                    lemma_bcat_push(old_v, wkey_enc(), k);
                    assert(wkey_enc()(k) == enc_u64(x));
                    lemma_prefix_cat(b@, p as int, bcat(old_v, wkey_enc()), enc_u64(x));
                    assert forall|s: Seq<Key>|
                        s.len() == n && all_w(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, wkey_enc()),
                        ) implies v == s.take(i + 1) by {
                        lemma_bcat_step(b@, p as int, s, wkey_enc(), i as int);
                        assert(s[i as int] is W);
                        let w = s[i as int]->W_0;
                        assert(wkey_enc()(s[i as int]) == enc_u64(w));
                        lemma_prefix_eq(b@, q as int, enc_u64(w), enc_u64(x));
                        assert(w == x);
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<Key>|
            s.len() == n && all_w(s) && #[trigger] prefix_at(b@, p as int, bcat(s, wkey_enc()))
                implies v == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((w, q))
}

/// Reads `n` format-1 keys at `p`.
fn parse_bkeys(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<Key>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> v@.len() == n && (forall|i: int|
            0 <= i < n ==> (#[trigger] v@[i]) is B) && q == p + bcat(v@, bkey_enc()).len() && q
            <= b@.len() && prefix_at(b@, p as int, bcat(v@, bkey_enc())),
        forall|s: Seq<Key>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, bkey_enc())) ==> (r matches Some(
                (v, q),
            ) && kviews(v@) == kviews(s)),
{
    let len = b.len();
    let mut v: Vec<Key> = Vec::with_capacity(n);
    let mut q = p;
    let mut i: usize = 0;
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    assert(kviews(v@) =~= kviews(Seq::<Key>::empty()));
    while i < n
        invariant
            i <= n,
            len == b@.len(),
            p <= q <= b@.len(),
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]) is B,
            q == p + bcat(v@, bkey_enc()).len(),
            prefix_at(b@, p as int, bcat(v@, bkey_enc())),
            forall|s: Seq<Key>|
                s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, bkey_enc())) ==> kviews(
                    v@,
                ) == kviews(s.take(i as int)),
        decreases n - i,
    {
        let ghost old_v = v@;
        // Where key `i` of an encoding of `s` sits.
        assert forall|s: Seq<Key>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, bkey_enc())) implies prefix_at(
            b@,
            q as int,
            enc_u64(s[i as int]@.len() as u64),
        ) && prefix_at(b@, q + 8, s[i as int]@) && q + 8 + s[i as int]@.len() <= b@.len() by {
            lemma_bcat_step(b@, p as int, s, bkey_enc(), i as int);
            lemma_bcat_kviews(old_v, s.take(i as int));
            lemma_prefix_cat(b@, q as int, enc_u64(s[i as int]@.len() as u64), s[i as int]@);
        }
        let (l, q1) = match read_u64(b, q) {
            None => {
                proof {
                    assert forall|s: Seq<Key>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, bkey_enc()),
                        ) implies false by {
                        assert(enc_u64(s[i as int]@.len() as u64).len() == 8);
                    }
                }
                return None;
            },
            Some(x) => x,
        };
        if l > (len - q1) as u64 {
            proof {
                assert forall|s: Seq<Key>|
                    s.len() == n && #[trigger] prefix_at(
                        b@,
                        p as int,
                        bcat(s, bkey_enc()),
                    ) implies false by {
                    lemma_prefix_eq(b@, q as int, enc_u64(s[i as int]@.len() as u64), enc_u64(l));
                }
            }
            return None;
        }
        let e = q1 + l as usize;
        let mut kb: Vec<u8> = Vec::with_capacity(l as usize);
        kb.extend_from_slice(slice_subrange(b, q1, e));
        assert(kb@ =~= b@.subrange(q1 as int, e as int));
        let k = Key::B(kb);
        v.push(k);
        proof {
            assert(k@ == b@.subrange(q1 as int, e as int));
            assert(prefix_at(b@, q1 as int, k@));
            assert(k@.len() as u64 == l);
            lemma_prefix_cat(b@, q as int, enc_u64(l), k@);
            assert(bkey_enc()(k) == enc_u64(l) + k@);
            lemma_bcat_push(old_v, bkey_enc(), k);
            assert(v@ == old_v.push(k));
            lemma_prefix_cat(b@, p as int, bcat(old_v, bkey_enc()), bkey_enc()(k));
            assert forall|s: Seq<Key>|
                s.len() == n && #[trigger] prefix_at(
                    b@,
                    p as int,
                    bcat(s, bkey_enc()),
                ) implies kviews(v@) == kviews(s.take(i + 1)) by {
                lemma_prefix_eq(b@, q as int, enc_u64(s[i as int]@.len() as u64), enc_u64(l));
                lemma_prefix_eq(b@, q1 as int, s[i as int]@, k@);
                assert(kviews(old_v) == kviews(s.take(i as int)));
                assert forall|j: int| 0 <= j < i + 1 implies #[trigger] kviews(v@)[j] == kviews(
                    s.take(i + 1),
                )[j] by {
                    if j < i {
                        assert(kviews(old_v)[j] == kviews(s.take(i as int))[j]);
                    }
                }
                assert(kviews(v@) =~= kviews(s.take(i + 1)));
            }
        }
        q = e;
        i += 1;
    }
    proof {
        assert forall|s: Seq<Key>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, bkey_enc())) implies kviews(
            v@,
        ) == kviews(s) by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((v, q))
}

/// Reads the keys of a leaf of `n` rows at `p`.
fn parse_keys(b: &[u8], p: usize, n: usize) -> (r: Option<(Keys, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> v@.len() == n && q == p + enc_keys(v@).len() && q <= b@.len()
            && prefix_at(b@, p as int, enc_keys(v@)),
        forall|s: Seq<Key>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, enc_keys(s)) ==> (r matches Some(
                (v, q),
            ) && enc_keys(v@) == enc_keys(s) && kviews(v@) == kviews(s)),
{
    proof {
        assert forall|s: Seq<Key>| #[trigger] prefix_at(b@, p as int, enc_keys(s)) implies (all_w(s)
            ==> (p < b@.len() && b@[p as int] == 0 && prefix_at(b@, p + 1, bcat(s, wkey_enc()))))
            && (!all_w(s) ==> (s.len() > 0 && p < b@.len() && b@[p as int] == 1 && prefix_at(
            b@,
            p + 1,
            bcat(s, bkey_enc()),
        ))) by {
            lemma_keys_split(b@, p as int, s);
        }
    }
    if p >= b.len() {
        return None;
    }
    let t = b[p];
    if t == 0 {
        match parse_wkeys(b, p + 1, n) {
            None => None,
            Some((w, q)) => {
                let v = Keys::W(w);
                proof {
                    assert forall|j: int| 0 <= j < v@.len() implies (#[trigger] v@[j]) is W by {
                        assert(v@[j] == Key::W(w@[j]));
                    }
                    lemma_keys_split(b@, p as int, v@);
                    assert(enc_keys(v@).len() == 1 + bcat(v@, wkey_enc()).len());
                }
                Some((v, q))
            },
        }
    } else if t == 1 && n > 0 {
        match parse_bkeys(b, p + 1, n) {
            None => None,
            Some((bv, q)) => {
                let v = Keys::B(bv);
                proof {
                    assert(v@[0] is B);
                    assert(!all_w(v@));
                    lemma_keys_split(b@, p as int, v@);
                    assert(enc_keys(v@).len() == 1 + bcat(v@, bkey_enc()).len());
                    assert forall|s: Seq<Key>|
                        s.len() == n && #[trigger] prefix_at(b@, p as int, enc_keys(s)) implies enc_keys(
                        v@,
                    ) == enc_keys(s) by {
                        lemma_bcat_kviews(v@, s);
                    }
                }
                Some((v, q))
            },
        }
    } else {
        None
    }
}

fn parse_offs(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<usize>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> v@.len() == n && q == p + bcat(v@, off_enc()).len() && q
            <= b@.len() && prefix_at(b@, p as int, bcat(v@, off_enc())),
        forall|s: Seq<usize>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, off_enc())) ==> (r matches Some(
                (v, q),
            ) && v@ == s),
{
    let mut v: Vec<usize> = Vec::new();
    let mut q = p;
    let mut i: usize = 0;
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            v@.len() == i,
            q == p + bcat(v@, off_enc()).len(),
            prefix_at(b@, p as int, bcat(v@, off_enc())),
            forall|s: Seq<usize>|
                s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, off_enc())) ==> v@
                    == s.take(i as int),
        decreases n - i,
    {
        match read_u64(b, q) {
            None => {
                proof {
                    assert forall|s: Seq<usize>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, off_enc()),
                        ) implies false by {
                        lemma_bcat_step(b@, p as int, s, off_enc(), i as int);
                        assert(enc_u64(s[i as int] as u64).len() == 8);
                    }
                }
                return None;
            },
            Some((x, q2)) => {
                if x > usize::MAX as u64 {
                    proof {
                        assert forall|s: Seq<usize>|
                            s.len() == n && #[trigger] prefix_at(
                                b@,
                                p as int,
                                bcat(s, off_enc()),
                            ) implies false by {
                            lemma_bcat_step(b@, p as int, s, off_enc(), i as int);
                            lemma_prefix_eq(b@, q as int, enc_u64(s[i as int] as u64), enc_u64(x));
                        }
                    }
                    return None;
                }
                let o = x as usize;
                let ghost old_v = v@;
                v.push(o);
                proof {
                    lemma_bcat_push(old_v, off_enc(), o);
                    assert(v@ == old_v.push(o));
                    lemma_prefix_cat(b@, p as int, bcat(old_v, off_enc()), enc_u64(o as u64));
                    assert forall|s: Seq<usize>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, off_enc()),
                        ) implies v@ == s.take(i + 1) by {
                        lemma_bcat_step(b@, p as int, s, off_enc(), i as int);
                        lemma_prefix_eq(b@, q as int, enc_u64(s[i as int] as u64), enc_u64(x));
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<usize>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, off_enc())) implies v@
            == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((v, q))
}

fn parse_flags(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<bool>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> v@.len() == n && q == p + n && q <= b@.len() && prefix_at(
            b@,
            p as int,
            bcat(v@, flag_enc()),
        ),
        forall|s: Seq<bool>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, flag_enc())) ==> (r matches Some(
                (v, q),
            ) && v@ == s),
{
    let mut v: Vec<bool> = Vec::new();
    let mut q = p;
    let mut i: usize = 0;
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            v@.len() == i,
            q == p + i,
            q == p + bcat(v@, flag_enc()).len(),
            prefix_at(b@, p as int, bcat(v@, flag_enc())),
            forall|s: Seq<bool>|
                s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, flag_enc())) ==> v@
                    == s.take(i as int),
        decreases n - i,
    {
        if q >= b.len() || b[q] > 1 {
            proof {
                assert forall|s: Seq<bool>|
                    s.len() == n && #[trigger] prefix_at(
                        b@,
                        p as int,
                        bcat(s, flag_enc()),
                    ) implies false by {
                    lemma_bcat_step(b@, p as int, s, flag_enc(), i as int);
                    lemma_prefix_byte(b@, q as int, flag(s[i as int]));
                }
            }
            return None;
        }
        let x = b[q] == 1;
        let ghost old_v = v@;
        v.push(x);
        proof {
            lemma_bcat_push(old_v, flag_enc(), x);
            assert(v@ == old_v.push(x));
            lemma_prefix_byte(b@, q as int, flag(x));
            lemma_prefix_cat(b@, p as int, bcat(old_v, flag_enc()), seq![flag(x)]);
            assert forall|s: Seq<bool>|
                s.len() == n && #[trigger] prefix_at(
                    b@,
                    p as int,
                    bcat(s, flag_enc()),
                ) implies v@ == s.take(i + 1) by {
                lemma_bcat_step(b@, p as int, s, flag_enc(), i as int);
                lemma_prefix_byte(b@, q as int, flag(s[i as int]));
                assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
            }
        }
        q += 1;
        i += 1;
    }
    proof {
        assert forall|s: Seq<bool>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, bcat(s, flag_enc())) implies v@
            == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((v, q))
}

/// Text offsets start at 0 and never decrease.
fn offsets_ok(o: &Vec<usize>) -> (r: bool)
    requires
        o@.len() >= 1,
    ensures
        r == (o@[0] == 0 && forall|i: int, j: int|
            0 <= i <= j < o@.len() ==> #[trigger] o@[i] <= #[trigger] o@[j]),
{
    if o[0] != 0 {
        return false;
    }
    let mut i: usize = 0;
    while i < o.len() - 1
        invariant
            i < o@.len(),
            forall|a: int, c: int| 0 <= a <= c <= i ==> #[trigger] o@[a] <= #[trigger] o@[c],
        decreases o@.len() - i,
    {
        if o[i] > o[i + 1] {
            return false;
        }
        proof {
            assert forall|a: int, c: int| 0 <= a <= c <= i + 1 implies #[trigger] o@[a]
                <= #[trigger] o@[c] by {
                if c == i + 1 && a <= i {
                    assert(o@[a] <= o@[i as int]);
                }
            }
        }
        i += 1;
    }
    true
}

/// The column tag is the first byte of a column's encoding.
proof fn lemma_col_tag(b: Seq<u8>, p: int, s: ColV)
    requires
        prefix_at(b, p, enc_col(s)),
    ensures
        0 <= p < b.len(),
        b[p] == (if s is Int {
            0u8
        } else {
            1u8
        }),
{
    match s {
        ColV::Int { vals, valid } => {
            lemma_prefix_cat3(b, p, seq![0u8], bcat(valid, flag_enc()), bcat(vals, int_enc()));
            lemma_prefix_byte(b, p, 0u8);
        },
        ColV::Text { offsets, data, valid } => {
            lemma_prefix_cat4(
                b,
                p,
                seq![1u8],
                bcat(valid, flag_enc()),
                bcat(offsets, off_enc()),
                data,
            );
            lemma_prefix_byte(b, p, 1u8);
        },
    }
}

fn parse_col(b: &[u8], p: usize, n: usize) -> (r: Option<(Column, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((c, q)) ==> colv_ok(colv(c), n as nat) && q == p + enc_col(colv(c)).len()
            && q <= b@.len() && prefix_at(b@, p as int, enc_col(colv(c))),
        forall|s: ColV|
            colv_ok(s, n as nat) && #[trigger] prefix_at(b@, p as int, enc_col(s)) ==> (r matches Some(
                (c, q),
            ) && colv(c) == s),
{
    if p >= b.len() || b[p] > 1 {
        proof {
            assert forall|s: ColV|
                colv_ok(s, n as nat) && #[trigger] prefix_at(b@, p as int, enc_col(s)) implies false by {
                lemma_col_tag(b@, p as int, s);
            }
        }
        return None;
    }
    let tag = b[p];
    proof {
        lemma_prefix_byte(b@, p as int, tag);
    }
    let r1 = parse_flags(b, p + 1, n);
    let (valid, q1) = match r1 {
        None => {
            proof {
                assert forall|s: ColV|
                    colv_ok(s, n as nat) && #[trigger] prefix_at(b@, p as int, enc_col(s)) implies false by {
                    match s {
                        ColV::Int { vals, valid } => {
                            lemma_prefix_cat3(
                                b@,
                                p as int,
                                seq![0u8],
                                bcat(valid, flag_enc()),
                                bcat(vals, int_enc()),
                            );
                        },
                        ColV::Text { offsets, data, valid } => {
                            lemma_prefix_cat4(
                                b@,
                                p as int,
                                seq![1u8],
                                bcat(valid, flag_enc()),
                                bcat(offsets, off_enc()),
                                data,
                            );
                        },
                    }
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        lemma_flag_width(valid@);
    }
    if tag == 0 {
        let r2 = parse_ints(b, q1, n);
        match r2 {
            None => {
                proof {
                    assert forall|s: ColV|
                        colv_ok(s, n as nat) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_col(s),
                        ) implies false by {
                        lemma_col_tag(b@, p as int, s);
                        match s {
                            ColV::Int { vals, valid: sv } => {
                                lemma_prefix_cat3(
                                    b@,
                                    p as int,
                                    seq![0u8],
                                    bcat(sv, flag_enc()),
                                    bcat(vals, int_enc()),
                                );
                                assert(valid@ == sv);
                            },
                            ColV::Text { .. } => {},
                        }
                    }
                }
                None
            },
            Some((vals, q2)) => {
                let c = Column::Int { vals, valid };
                proof {
                    lemma_prefix_cat3(
                        b@,
                        p as int,
                        seq![0u8],
                        bcat(valid@, flag_enc()),
                        bcat(vals@, int_enc()),
                    );
                    assert forall|s: ColV|
                        colv_ok(s, n as nat) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_col(s),
                        ) implies colv(c) == s by {
                        lemma_col_tag(b@, p as int, s);
                        match s {
                            ColV::Int { vals: sx, valid: sv } => {
                                lemma_prefix_cat3(
                                    b@,
                                    p as int,
                                    seq![0u8],
                                    bcat(sv, flag_enc()),
                                    bcat(sx, int_enc()),
                                );
                                assert(valid@ == sv);
                                assert(vals@ == sx);
                            },
                            ColV::Text { .. } => {},
                        }
                    }
                }
                Some((c, q2))
            },
        }
    } else {
        // q1 == p + 1 + n <= b.len(), so n + 1 does not overflow.
        let r2 = parse_offs(b, q1, n + 1);
        let (offsets, q2) = match r2 {
            None => {
                proof {
                    assert forall|s: ColV|
                        colv_ok(s, n as nat) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_col(s),
                        ) implies false by {
                        lemma_col_tag(b@, p as int, s);
                        match s {
                            ColV::Int { .. } => {},
                            ColV::Text { offsets, data, valid: sv } => {
                                lemma_prefix_cat4(
                                    b@,
                                    p as int,
                                    seq![1u8],
                                    bcat(sv, flag_enc()),
                                    bcat(offsets, off_enc()),
                                    data,
                                );
                                assert(valid@ == sv);
                            },
                        }
                    }
                }
                return None;
            },
            Some(x) => x,
        };
        if !offsets_ok(&offsets) || offsets[n] > b.len() - q2 {
            proof {
                assert forall|s: ColV|
                    colv_ok(s, n as nat) && #[trigger] prefix_at(b@, p as int, enc_col(s)) implies false by {
                    lemma_col_tag(b@, p as int, s);
                    match s {
                        ColV::Int { .. } => {},
                        ColV::Text { offsets: so, data, valid: sv } => {
                            lemma_prefix_cat4(
                                b@,
                                p as int,
                                seq![1u8],
                                bcat(sv, flag_enc()),
                                bcat(so, off_enc()),
                                data,
                            );
                            assert(valid@ == sv);
                            assert(offsets@ == so);
                        },
                    }
                }
            }
            return None;
        }
        let d = offsets[n];
        let data = slice_to_vec(slice_subrange(b, q2, q2 + d));
        let c = Column::Text { offsets, data, valid };
        proof {
            assert(data@ == b@.subrange(q2 as int, q2 + d));
            lemma_prefix_cat4(
                b@,
                p as int,
                seq![1u8],
                bcat(valid@, flag_enc()),
                bcat(offsets@, off_enc()),
                data@,
            );
            assert forall|s: ColV|
                colv_ok(s, n as nat) && #[trigger] prefix_at(b@, p as int, enc_col(s)) implies colv(c)
                == s by {
                lemma_col_tag(b@, p as int, s);
                match s {
                    ColV::Int { .. } => {},
                    ColV::Text { offsets: so, data: sd, valid: sv } => {
                        lemma_prefix_cat4(
                            b@,
                            p as int,
                            seq![1u8],
                            bcat(sv, flag_enc()),
                            bcat(so, off_enc()),
                            sd,
                        );
                        assert(valid@ == sv);
                        assert(offsets@ == so);
                        assert(data@ == sd);
                    },
                }
            }
        }
        Some((c, q2 + d))
    }
}

fn parse_cols(b: &[u8], p: usize, m: usize, n: usize) -> (r: Option<(Vec<Column>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((cs, q)) ==> cs@.len() == m && cols_ok(cs@, n as nat) && q == p + bcat(
            colvs(cs@),
            col_enc(),
        ).len() && q <= b@.len() && prefix_at(b@, p as int, bcat(colvs(cs@), col_enc())),
        forall|s: Seq<ColV>|
            s.len() == m && colvs_ok(s, n as nat) && #[trigger] prefix_at(
                b@,
                p as int,
                bcat(s, col_enc()),
            ) ==> (r matches Some((cs, q)) && colvs(cs@) == s),
{
    let mut cs: Vec<Column> = Vec::new();
    let mut q = p;
    let mut i: usize = 0;
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    assert(colvs(cs@) =~= Seq::<ColV>::empty());
    while i < m
        invariant
            i <= m,
            p <= q <= b@.len(),
            cs@.len() == i,
            cols_ok(cs@, n as nat),
            q == p + bcat(colvs(cs@), col_enc()).len(),
            prefix_at(b@, p as int, bcat(colvs(cs@), col_enc())),
            forall|s: Seq<ColV>|
                s.len() == m && colvs_ok(s, n as nat) && #[trigger] prefix_at(
                    b@,
                    p as int,
                    bcat(s, col_enc()),
                ) ==> colvs(cs@) == s.take(i as int),
        decreases m - i,
    {
        match parse_col(b, q, n) {
            None => {
                proof {
                    assert forall|s: Seq<ColV>|
                        s.len() == m && colvs_ok(s, n as nat) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, col_enc()),
                        ) implies false by {
                        lemma_bcat_step(b@, p as int, s, col_enc(), i as int);
                        assert(colv_ok(s[i as int], n as nat));
                        assert(prefix_at(b@, q as int, enc_col(s[i as int])));
                    }
                }
                return None;
            },
            Some((c, q2)) => {
                let ghost old_cs = cs@;
                cs.push(c);
                proof {
                    lemma_colvs_push(old_cs, c);
                    assert(cs@ == old_cs.push(c));
                    lemma_bcat_push(colvs(old_cs), col_enc(), colv(c));
                    lemma_prefix_cat(
                        b@,
                        p as int,
                        bcat(colvs(old_cs), col_enc()),
                        enc_col(colv(c)),
                    );
                    lemma_colv_ok(c, n as nat);
                    assert forall|j: int| 0 <= j < cs@.len() implies #[trigger] cs@[j].wf()
                        && cs@[j].spec_len() == n by {
                        if j < i {
                            assert(cs@[j] == old_cs[j]);
                        }
                    }
                    assert forall|s: Seq<ColV>|
                        s.len() == m && colvs_ok(s, n as nat) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            bcat(s, col_enc()),
                        ) implies colvs(cs@) == s.take(i + 1) by {
                        lemma_bcat_step(b@, p as int, s, col_enc(), i as int);
                        assert(colv_ok(s[i as int], n as nat));
                        assert(prefix_at(b@, q as int, enc_col(s[i as int])));
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<ColV>|
            s.len() == m && colvs_ok(s, n as nat) && #[trigger] prefix_at(
                b@,
                p as int,
                bcat(s, col_enc()),
            ) implies colvs(cs@) == s by {
            assert(s.take(m as int) =~= s);
        }
    }
    Some((cs, q))
}

/// Strictly increasing.
fn keys_ok(k: &Keys) -> (r: bool)
    ensures
        r == keys_strict(k@),
{
    match k {
        Keys::W(w) => words_ok(w),
        Keys::B(v) => key_vec_ok(v),
    }
}

/// Strictly increasing words.
fn words_ok(v: &Vec<u64>) -> (r: bool)
    ensures
        r == keys_strict(wkeys(v@)),
{
    let ghost k = wkeys(v@);
    let mut i: usize = 1;
    while i < v.len()
        invariant
            1 <= i,
            k == wkeys(v@),
            forall|a: int, c: int|
                0 <= a < c < i && c < k.len() ==> bytes_lt((#[trigger] k[a])@, (#[trigger] k[c])@),
        decreases v@.len() - i,
    {
        proof {
            lemma_word_order(v@[i - 1], v@[i as int]);
            assert(k[i - 1] == Key::W(v@[i - 1]));
            assert(k[i as int] == Key::W(v@[i as int]));
        }
        if v[i - 1] >= v[i] {
            return false;
        }
        proof {
            assert forall|a: int, c: int| 0 <= a < c < i + 1 && c < k.len() implies bytes_lt(
                (#[trigger] k[a])@,
                (#[trigger] k[c])@,
            ) by {
                if c == i && a < i - 1 {
                    assert(bytes_lt(k[a]@, k[i - 1]@));
                }
            }
        }
        i += 1;
    }
    true
}

/// Strictly increasing keys.
fn key_vec_ok(v: &Vec<Key>) -> (r: bool)
    ensures
        r == keys_strict(v@),
{
    let mut i: usize = 1;
    while i < v.len()
        invariant
            1 <= i,
            forall|a: int, c: int|
                0 <= a < c < i && c < v@.len() ==> bytes_lt((#[trigger] v@[a])@, (#[trigger] v@[c])@),
        decreases v@.len() - i,
    {
        if !key_less(&v[i - 1], &v[i]) {
            return false;
        }
        proof {
            assert forall|a: int, c: int| 0 <= a < c < i + 1 && c < v@.len() implies bytes_lt(
                (#[trigger] v@[a])@,
                (#[trigger] v@[c])@,
            ) by {
                if c == i && a < i - 1 {
                    assert(bytes_lt(v@[a]@, v@[i - 1]@));
                }
            }
        }
        i += 1;
    }
    true
}

/// Keys with the byte strings of strictly increasing keys are strictly
/// increasing.
proof fn lemma_kviews_strict(a: Seq<Key>, c: Seq<Key>)
    requires
        keys_strict(a),
        kviews(a) == kviews(c),
    ensures
        keys_strict(c),
{
    assert(a.len() == kviews(a).len());
    assert(c.len() == kviews(c).len());
    assert forall|i: int, j: int| 0 <= i < j < c.len() implies bytes_lt(
        (#[trigger] c[i])@,
        (#[trigger] c[j])@,
    ) by {
        assert(kviews(a)[i] == kviews(c)[i]);
        assert(kviews(a)[j] == kviews(c)[j]);
        assert(bytes_lt(a[i]@, a[j]@));
    }
}

/// The parts of an encoded leaf.
proof fn lemma_leaf_split(b: Seq<u8>, k: Seq<Key>, c: Seq<ColV>)
    requires
        b == enc_leaf(k, c),
    ensures
        prefix_at(b, 0, enc_u64(k.len() as u64)),
        prefix_at(b, 8, enc_u64(c.len() as u64)),
        prefix_at(b, 16, enc_keys(k)),
        prefix_at(b, 16 + enc_keys(k).len() as int, bcat(c, col_enc())),
        b.len() == 16 + enc_keys(k).len() + bcat(c, col_enc()).len(),
        k.len() <= b.len(),
        c.len() <= b.len(),
{
    assert(b.subrange(0, b.len() as int) =~= b);
    lemma_keys_min(k);
    lemma_col_min(c);
    lemma_prefix_cat4(
        b,
        0,
        enc_u64(k.len() as u64),
        enc_u64(c.len() as u64),
        enc_keys(k),
        bcat(c, col_enc()),
    );
}

fn parse_leaf(b: &[u8]) -> (r: Option<(Keys, Vec<Column>)>)
    ensures
        r matches Some((k, c)) ==> keys_strict(k@) && cols_ok(c@, k@.len()) && enc_leaf(
            k@,
            colvs(c@),
        ) == b@,
        forall|k: Seq<Key>, c: Seq<ColV>|
            keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c) == b@ ==> (r matches Some(
                (k2, c2),
            ) && kviews(k2@) == kviews(k) && colvs(c2@) == c),
{
    let len = b.len();
    let (n64, q0) = match read_u64(b, 0) {
        None => {
            proof {
                assert forall|k: Seq<Key>, c: Seq<ColV>|
                    keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                        == b@ implies false by {
                    lemma_leaf_split(b@, k, c);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    let (m64, q1) = match read_u64(b, q0) {
        None => {
            proof {
                assert forall|k: Seq<Key>, c: Seq<ColV>|
                    keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                        == b@ implies false by {
                    lemma_leaf_split(b@, k, c);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    if n64 > len as u64 || m64 > len as u64 {
        proof {
            assert forall|k: Seq<Key>, c: Seq<ColV>|
                keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                    == b@ implies false by {
                lemma_leaf_split(b@, k, c);
                lemma_prefix_eq(b@, 0, enc_u64(k.len() as u64), enc_u64(n64));
                lemma_prefix_eq(b@, 8, enc_u64(c.len() as u64), enc_u64(m64));
            }
        }
        return None;
    }
    let n = n64 as usize;
    let m = m64 as usize;
    let (keys, q2) = match parse_keys(b, q1, n) {
        None => {
            proof {
                assert forall|k: Seq<Key>, c: Seq<ColV>|
                    keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                        == b@ implies false by {
                    lemma_leaf_split(b@, k, c);
                    lemma_prefix_eq(b@, 0, enc_u64(k.len() as u64), enc_u64(n64));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    if !keys_ok(&keys) {
        proof {
            assert forall|k: Seq<Key>, c: Seq<ColV>|
                keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                    == b@ implies false by {
                lemma_leaf_split(b@, k, c);
                lemma_prefix_eq(b@, 0, enc_u64(k.len() as u64), enc_u64(n64));
                lemma_kviews_strict(k, keys@);
            }
        }
        return None;
    }
    let (cols, q3) = match parse_cols(b, q2, m, n) {
        None => {
            proof {
                assert forall|k: Seq<Key>, c: Seq<ColV>|
                    keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                        == b@ implies false by {
                    lemma_leaf_split(b@, k, c);
                    lemma_prefix_eq(b@, 0, enc_u64(k.len() as u64), enc_u64(n64));
                    lemma_prefix_eq(b@, 8, enc_u64(c.len() as u64), enc_u64(m64));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    if q3 != len {
        proof {
            assert forall|k: Seq<Key>, c: Seq<ColV>|
                keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c)
                    == b@ implies false by {
                lemma_leaf_split(b@, k, c);
                lemma_prefix_eq(b@, 0, enc_u64(k.len() as u64), enc_u64(n64));
                lemma_prefix_eq(b@, 8, enc_u64(c.len() as u64), enc_u64(m64));
            }
        }
        return None;
    }
    proof {
        let e = enc_leaf(keys@, colvs(cols@));
        assert(colvs(cols@).len() == cols@.len());
        lemma_prefix_cat4(
            b@,
            0,
            enc_u64(keys@.len() as u64),
            enc_u64(colvs(cols@).len() as u64),
            enc_keys(keys@),
            bcat(colvs(cols@), col_enc()),
        );
        assert(b@.subrange(0, b@.len() as int) =~= b@);
        assert(e == b@);
        assert forall|k: Seq<Key>, c: Seq<ColV>|
            keys_strict(k) && colvs_ok(c, k.len()) && #[trigger] enc_leaf(k, c) == b@ implies kviews(
            keys@,
        ) == kviews(k) && colvs(cols@) == c by {
            lemma_leaf_split(b@, k, c);
            lemma_prefix_eq(b@, 0, enc_u64(k.len() as u64), enc_u64(n64));
            lemma_prefix_eq(b@, 8, enc_u64(c.len() as u64), enc_u64(m64));
        }
    }
    Some((keys, cols))
}

impl Leaf {
    /// The leaf whose encoding is `b`.
    pub fn decode(b: &[u8]) -> (r: Result<Leaf, StorageError>)
        ensures
            r matches Ok(l) ==> l.bytes() == b@,
            forall|x: Leaf|
                x.inv() && #[trigger] x.bytes() == b@ ==> (r matches Ok(l) && l.entries()
                    == x.entries() && l.schema() == x.schema()),
            r matches Err(e) ==> e == StorageError::Corrupt,
    {
        match parse_leaf(b) {
            None => {
                proof {
                    assert forall|x: Leaf| x.inv() && #[trigger] x.bytes() == b@ implies false by {
                        lemma_colvs_ok(x.cols@, x.keys@.len());
                        assert(enc_leaf(x.keys@, colvs(x.cols@)) == b@);
                    }
                }
                Err(StorageError::Corrupt)
            },
            Some((keys, cols)) => {
                let l = Leaf { keys, cols };
                proof {
                    assert forall|x: Leaf| x.inv() && #[trigger] x.bytes() == b@ implies l.entries()
                        == x.entries() && l.schema() == x.schema() by {
                        lemma_colvs_ok(x.cols@, x.keys@.len());
                        assert(enc_leaf(x.keys@, colvs(x.cols@)) == b@);
                        lemma_leaf_same(l, x);
                    }
                }
                Ok(l)
            },
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(n: i64) -> Leaf {
        let schema = vec![ColType::Int, ColType::Text];
        let ints: Vec<i64> = (0..n).map(|k| k * 7 - 100).collect();
        let keys: Vec<Key> = ints.iter().map(|k| Key::int(*k)).collect();
        let rows: Vec<Vec<Value>> = ints
            .iter()
            .map(|k| {
                vec![
                    if k % 3 == 0 { Value::Null } else { Value::Int(k * (i64::MAX / 1000)) },
                    if k % 4 == 0 { Value::Null } else { Value::Text(format!("t{}", k).into_bytes()) },
                ]
            })
            .collect();
        Leaf::from_rows(&schema, &keys, &rows)
    }

    fn same(a: &Leaf, b: &Leaf) {
        assert_eq!(a.len(), b.len());
        for i in 0..a.len() {
            assert_eq!(a.key(i), b.key(i));
        }
        assert_eq!(a.ncols(), b.ncols());
        for i in 0..a.len() {
            assert_eq!(a.row(i).unwrap(), b.row(i).unwrap());
        }
        for c in 0..a.ncols() {
            let text = |c: &Column| matches!(c, Column::Text { .. });
            assert_eq!(text(a.column(c)), text(b.column(c)));
        }
    }

    fn byte_sample(n: usize, word: Option<usize>) -> Leaf {
        let schema = vec![ColType::Int];
        let keys: Vec<Key> = (0..n)
            .map(|i| if Some(i) == word { Key::W(0x6161_6161_6161_6161) } else { Key::B(vec![b'a'; i]) })
            .collect();
        let rows: Vec<Vec<Value>> = (0..n).map(|i| vec![Value::Int(i as i64)]).collect();
        Leaf::from_rows(&schema, &keys, &rows)
    }

    #[test]
    fn round_trip() {
        for n in [0, 1, 2, 300] {
            let l = sample(n);
            let mut out = vec![9u8];
            l.encode(&mut out);
            assert_eq!(out[17], 0);
            let d = Leaf::decode(&out[1..]).unwrap();
            same(&l, &d);
        }
    }

    #[test]
    fn round_trip_bytes() {
        for n in [1, 2, 40] {
            let l = byte_sample(n, None);
            let mut out = Vec::new();
            l.encode(&mut out);
            assert_eq!(out[16], 1);
            let d = Leaf::decode(&out).unwrap();
            same(&l, &d);
        }
        // A word among byte keys: decodes to the same bytes, as a byte key.
        let l = byte_sample(12, Some(8));
        let mut out = Vec::new();
        l.encode(&mut out);
        assert_eq!(out[16], 1);
        let d = Leaf::decode(&out).unwrap();
        assert_eq!(d.key(8), Key::B(vec![b'a'; 8]));
        for i in 0..12 {
            assert_eq!(d.row(i).unwrap(), l.row(i).unwrap());
        }
        // Format 1 needs a row.
        let mut empty = Vec::new();
        sample(0).encode(&mut empty);
        empty[16] = 1;
        assert_eq!(Leaf::decode(&empty).err(), Some(StorageError::Corrupt));
        // A key length past the end.
        let mut long = Vec::new();
        byte_sample(3, None).encode(&mut long);
        long[17] = 0xff;
        assert_eq!(Leaf::decode(&long).err(), Some(StorageError::Corrupt));
    }

    #[test]
    fn rejects_bad_input() {
        let l = sample(20);
        let mut b = Vec::new();
        l.encode(&mut b);
        for cut in [0, 7, 15, 16, 17, b.len() / 2, b.len() - 1] {
            assert_eq!(Leaf::decode(&b[..cut]).err(), Some(StorageError::Corrupt));
        }
        let mut long = b.clone();
        long.push(0);
        assert_eq!(Leaf::decode(&long).err(), Some(StorageError::Corrupt));
        // The first column's tag sits after the header and the keys.
        let mut tag = b.clone();
        tag[17 + 8 * 20] = 2;
        assert_eq!(Leaf::decode(&tag).err(), Some(StorageError::Corrupt));
        // An unknown key format.
        let mut fmt = b.clone();
        fmt[16] = 2;
        assert_eq!(Leaf::decode(&fmt).err(), Some(StorageError::Corrupt));
        // Keys out of order.
        let mut order = b.clone();
        order.swap(17, 25);
        assert_eq!(Leaf::decode(&order).err(), Some(StorageError::Corrupt));
    }
}
