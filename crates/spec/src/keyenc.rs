//! Keys of any type (DESIGN.md, The storage and query cores, S1).
//!
//! Every tree, a table or an index, is keyed by a byte string: the
//! order-preserving encoding of a tuple of values. The tree compares keys
//! as bytes (`bytes_lt`); the encoding makes that the order of the tuples
//! (`key_lt`). The obligations are `enc_keeps_order` and `enc_injective`,
//! proven by `proof_enc_keeps_order` and `proof_enc_injective`.
//!
//! The proofs go through `diverge`: two byte strings diverge when they
//! differ at a position that both have, so neither is a prefix of the
//! other. Then whatever follows them cannot change their order
//! (`lemma_diverge_cat`). Two different values of a key column have
//! encodings that diverge, in the order of the values (`lemma_val_order`),
//! and so do two different tuples (`lemma_enc_key_order`).
use crate::value::*;
use vstd::prelude::*;

verus! {

/// One column of a key: its type, its direction, and whether it can hold
/// NULL. A column that cannot hold NULL has no tag byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeyCol {
    pub ty: ColType,
    pub desc: bool,
    pub nullable: bool,
}

/// Strict lexicographic order on byte strings: the first byte that differs
/// decides, and a proper prefix comes first.
pub open spec fn bytes_lt(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len(),
{
    if b.len() == 0 {
        false
    } else if a.len() == 0 {
        true
    } else if a[0] != b[0] {
        a[0] < b[0]
    } else {
        bytes_lt(a.drop_first(), b.drop_first())
    }
}

/// The last `n` bytes of `u` in big-endian order.
pub open spec fn be_bytes(n: nat, u: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        seq![]
    } else {
        be_bytes((n - 1) as nat, u / 256) + seq![(u % 256) as u8]
    }
}

/// An integer: the 8 big-endian bytes of `x + 2^63`, so that signed order
/// is byte order.
pub open spec fn enc_int(x: i64) -> Seq<u8> {
    be_bytes(8, (x as int + 0x8000_0000_0000_0000int) as nat)
}

/// The bytes of a text with each 0x00 written as 0x00 0xFF.
pub open spec fn escape(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![]
    } else {
        (if s[0] == 0 {
            seq![0u8, 0xffu8]
        } else {
            seq![s[0]]
        }) + escape(s.drop_first())
    }
}

/// A text: escaped, then 0x00 0x00. No encoding of a text is a proper
/// prefix of another, so the next component of a tuple cannot change the
/// order that a text decides.
pub open spec fn enc_text(s: Seq<u8>) -> Seq<u8> {
    escape(s) + seq![0u8, 0u8]
}

/// The bytes of a non-NULL value.
pub open spec fn enc_payload(v: Val) -> Seq<u8> {
    match v {
        Val::Int(x) => enc_int(x),
        Val::Text(t) => enc_text(t),
        Val::Bool(b) => seq![if b { 1u8 } else { 0u8 }],
        Val::Null => seq![],
    }
}

/// The complement of each byte. It reverses the order of a code in which
/// no word is a proper prefix of another.
pub open spec fn flip(s: Seq<u8>) -> Seq<u8> {
    s.map_values(|b: u8| (255 - b) as u8)
}

/// One component of a key: in a column that can hold NULL, the tag 0x00
/// for NULL or 0x01 before a value; then the value. A DESC column
/// complements all of it, so NULL comes first in ASC and last in DESC.
pub open spec fn enc_val(c: KeyCol, v: Val) -> Seq<u8> {
    let plain = if c.nullable {
        if v is Null {
            seq![0u8]
        } else {
            seq![1u8] + enc_payload(v)
        }
    } else {
        enc_payload(v)
    };
    if c.desc {
        flip(plain)
    } else {
        plain
    }
}

/// The key of a tuple: its components' encodings, concatenated.
pub open spec fn enc_key(cols: Seq<KeyCol>, vals: Seq<Val>) -> Seq<u8>
    decreases cols.len(),
{
    if cols.len() == 0 || vals.len() == 0 {
        seq![]
    } else {
        enc_val(cols[0], vals[0]) + enc_key(cols.drop_first(), vals.drop_first())
    }
}

/// `v` can be a component in column `c`.
pub open spec fn key_val_fits(c: KeyCol, v: Val) -> bool {
    match v {
        Val::Null => c.nullable,
        Val::Int(_) => c.ty == ColType::Int,
        Val::Text(_) => c.ty == ColType::Text,
        Val::Bool(_) => false,
    }
}

pub open spec fn key_fits(cols: Seq<KeyCol>, vals: Seq<Val>) -> bool {
    vals.len() == cols.len() && forall|i: int|
        0 <= i < cols.len() ==> key_val_fits(#[trigger] cols[i], vals[i])
}

/// The ascending order of values: NULL < BOOLEAN < INTEGER < TEXT, false
/// before true, integers by value, text by `bytes_lt`. MIN, MAX, ORDER BY
/// and keys use it.
pub open spec fn val_asc_lt(a: Val, b: Val) -> bool {
    match (a, b) {
        (Val::Null, Val::Null) => false,
        (Val::Null, _) => true,
        (_, Val::Null) => false,
        (Val::Bool(x), Val::Bool(y)) => !x && y,
        (Val::Bool(_), _) => true,
        (_, Val::Bool(_)) => false,
        (Val::Int(x), Val::Int(y)) => x < y,
        (Val::Int(_), _) => true,
        (_, Val::Int(_)) => false,
        (Val::Text(x), Val::Text(y)) => bytes_lt(x, y),
    }
}

/// The order of one key column, reversed for DESC.
pub open spec fn col_lt(c: KeyCol, a: Val, b: Val) -> bool {
    if c.desc {
        val_asc_lt(b, a)
    } else {
        val_asc_lt(a, b)
    }
}

/// The order of tuples: the first component that differs decides.
pub open spec fn key_lt(cols: Seq<KeyCol>, a: Seq<Val>, b: Seq<Val>) -> bool
    decreases cols.len(),
{
    if cols.len() == 0 || a.len() == 0 || b.len() == 0 {
        false
    } else if a[0] != b[0] {
        col_lt(cols[0], a[0], b[0])
    } else {
        key_lt(cols.drop_first(), a.drop_first(), b.drop_first())
    }
}

/// The values of `row` at the positions `cols`, in that order: the key
/// columns of a table, or the columns of an index followed by the key.
pub open spec fn project(row: Seq<Val>, cols: Seq<nat>) -> Seq<Val> {
    cols.map_values(|i: nat| row[i as int])
}

/// The obligation of the encoding: on tuples that fit the key columns,
/// byte order is tuple order.
pub open spec fn enc_keeps_order() -> bool {
    forall|cols: Seq<KeyCol>, a: Seq<Val>, b: Seq<Val>|
        key_fits(cols, a) && key_fits(cols, b) ==> (bytes_lt(
            #[trigger] enc_key(cols, a),
            #[trigger] enc_key(cols, b),
        ) <==> key_lt(cols, a, b))
}

/// Two tuples that fit the key columns have the same key only if they are
/// equal.
pub open spec fn enc_injective() -> bool {
    forall|cols: Seq<KeyCol>, a: Seq<Val>, b: Seq<Val>|
        key_fits(cols, a) && key_fits(cols, b) && #[trigger] enc_key(cols, a) == #[trigger] enc_key(
            cols,
            b,
        ) ==> a == b
}

// ---------------------------------------------------------------------
// The order of byte strings.

proof fn lemma_lt_irrefl(a: Seq<u8>)
    ensures
        !bytes_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lt_irrefl(a.drop_first());
    }
}

proof fn lemma_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        bytes_lt(a, b),
        bytes_lt(b, c),
    ensures
        bytes_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_lt_trans(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

proof fn lemma_lt_total(a: Seq<u8>, b: Seq<u8>)
    ensures
        a == b || bytes_lt(a, b) || bytes_lt(b, a),
    decreases a.len(),
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_lt_total(a.drop_first(), b.drop_first());
        if a.drop_first() == b.drop_first() {
            assert(a =~= seq![a[0]] + a.drop_first());
            assert(b =~= seq![b[0]] + b.drop_first());
        }
    }
}

/// No byte string comes before itself.
pub broadcast proof fn lemma_bytes_lt_irrefl(a: Seq<u8>)
    ensures
        !#[trigger] bytes_lt(a, a),
{
    lemma_lt_irrefl(a);
}

/// The order of byte strings is transitive.
pub broadcast proof fn lemma_bytes_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        #[trigger] bytes_lt(a, b),
        #[trigger] bytes_lt(b, c),
    ensures
        bytes_lt(a, c),
{
    lemma_lt_trans(a, b, c);
}

/// The order of byte strings is total.
pub broadcast proof fn lemma_bytes_lt_total(a: Seq<u8>, b: Seq<u8>)
    ensures
        a == b || #[trigger] bytes_lt(a, b) || bytes_lt(b, a),
{
    lemma_lt_total(a, b);
}

/// `bytes_lt` is a strict total order.
pub broadcast group group_bytes_lt {
    lemma_bytes_lt_irrefl,
    lemma_bytes_lt_trans,
    lemma_bytes_lt_total,
}

/// The empty string comes first.
pub proof fn lemma_bytes_lt_empty(a: Seq<u8>)
    ensures
        !bytes_lt(a, seq![]),
        bytes_lt(seq![], a) == (a.len() > 0),
{
}

/// `k` followed by 0x00 is the next byte string after `k`: every string
/// after `k` is at or after it. So `[lo, k.push(0))` holds `k` and nothing
/// after it.
pub proof fn lemma_bytes_lt_succ(k: Seq<u8>, x: Seq<u8>)
    ensures
        bytes_lt(k, k.push(0)),
        bytes_lt(k, x) <==> !bytes_lt(x, k.push(0)),
    decreases k.len(),
{
    if k.len() > 0 {
        let s = k.push(0);
        assert(s[0] == k[0]);
        assert(s.drop_first() =~= k.drop_first().push(0));
        lemma_bytes_lt_succ(k.drop_first(), seq![]);
        if x.len() == 0 {
            assert(!bytes_lt(k, x));
            assert(bytes_lt(x, s));
        } else if x[0] == k[0] {
            lemma_bytes_lt_succ(k.drop_first(), x.drop_first());
            assert(bytes_lt(k, x) == bytes_lt(k.drop_first(), x.drop_first()));
            assert(bytes_lt(x, s) == bytes_lt(x.drop_first(), s.drop_first()));
        } else {
            assert(bytes_lt(k, x) == (k[0] < x[0]));
            assert(bytes_lt(x, s) == (x[0] < s[0]));
        }
    } else {
        let s = k.push(0);
        assert(s =~= seq![0u8]);
        assert(s.drop_first() =~= Seq::<u8>::empty());
        if x.len() > 0 {
            assert(bytes_lt(k, x));
            if x[0] == 0 {
                assert(bytes_lt(x, s) == bytes_lt(x.drop_first(), s.drop_first()));
            }
            assert(!bytes_lt(x, s));
        } else {
            assert(bytes_lt(x, s));
        }
    }
}

// ---------------------------------------------------------------------
// Divergence.

/// `a` and `b` differ at a position that both have: neither is a prefix
/// of the other.
pub open spec fn diverge(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len(),
{
    a.len() > 0 && b.len() > 0 && (a[0] != b[0] || diverge(a.drop_first(), b.drop_first()))
}

/// What follows two diverging strings does not change their order.
pub proof fn lemma_diverge_cat(a: Seq<u8>, b: Seq<u8>, r1: Seq<u8>, r2: Seq<u8>)
    requires
        diverge(a, b),
    ensures
        diverge(a + r1, b + r2),
        bytes_lt(a + r1, b + r2) == bytes_lt(a, b),
    decreases a.len(),
{
    assert((a + r1)[0] == a[0]);
    assert((b + r2)[0] == b[0]);
    if a[0] == b[0] {
        assert((a + r1).drop_first() =~= a.drop_first() + r1);
        assert((b + r2).drop_first() =~= b.drop_first() + r2);
        lemma_diverge_cat(a.drop_first(), b.drop_first(), r1, r2);
    }
}

/// A common prefix does not change order or divergence.
pub proof fn lemma_common_prefix(p: Seq<u8>, x: Seq<u8>, y: Seq<u8>)
    ensures
        bytes_lt(p + x, p + y) == bytes_lt(x, y),
        diverge(p + x, p + y) == diverge(x, y),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + x =~= x);
        assert(p + y =~= y);
    } else {
        assert((p + x)[0] == p[0]);
        assert((p + y)[0] == p[0]);
        assert((p + x).drop_first() =~= p.drop_first() + x);
        assert((p + y).drop_first() =~= p.drop_first() + y);
        lemma_common_prefix(p.drop_first(), x, y);
    }
}

pub proof fn lemma_diverge_sym(a: Seq<u8>, b: Seq<u8>)
    ensures
        diverge(a, b) == diverge(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_diverge_sym(a.drop_first(), b.drop_first());
    }
}

/// Of two diverging strings, exactly one comes first, so they differ.
pub proof fn lemma_diverge_lt(a: Seq<u8>, b: Seq<u8>)
    requires
        diverge(a, b),
    ensures
        bytes_lt(a, b) != bytes_lt(b, a),
        a != b,
    decreases a.len(),
{
    if a[0] == b[0] {
        lemma_diverge_lt(a.drop_first(), b.drop_first());
    }
}

/// Complementing the bytes of two diverging strings reverses their order.
pub proof fn lemma_flip_order(a: Seq<u8>, b: Seq<u8>)
    requires
        diverge(a, b),
    ensures
        diverge(flip(a), flip(b)),
        bytes_lt(flip(a), flip(b)) == bytes_lt(b, a),
    decreases a.len(),
{
    assert(flip(a)[0] == 255 - a[0]);
    assert(flip(b)[0] == 255 - b[0]);
    if a[0] == b[0] {
        assert(flip(a).drop_first() =~= flip(a.drop_first()));
        assert(flip(b).drop_first() =~= flip(b.drop_first()));
        lemma_flip_order(a.drop_first(), b.drop_first());
    }
}

pub proof fn lemma_flip_cat(a: Seq<u8>, b: Seq<u8>)
    ensures
        flip(a + b) == flip(a) + flip(b),
{
    assert(flip(a + b) =~= flip(a) + flip(b));
}

// ---------------------------------------------------------------------
// Integers.

/// 256 to the power `n`.
pub open spec fn pow256(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        256 * pow256((n - 1) as nat)
    }
}

pub proof fn lemma_be_len(n: nat, u: nat)
    ensures
        be_bytes(n, u).len() == n,
    decreases n,
{
    if n > 0 {
        lemma_be_len((n - 1) as nat, u / 256);
    }
}

/// Two different numbers below `256^n` have diverging big-endian bytes, in
/// the order of the numbers.
pub proof fn lemma_be_order(n: nat, u: nat, v: nat)
    requires
        u < pow256(n),
        v < pow256(n),
        u != v,
    ensures
        diverge(be_bytes(n, u), be_bytes(n, v)),
        bytes_lt(be_bytes(n, u), be_bytes(n, v)) == (u < v),
    decreases n,
{
    let m = (n - 1) as nat;
    let p = pow256(m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u as int, 256);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(v as int, 256);
    assert(u / 256 < p);
    assert(v / 256 < p);
    let su = seq![(u % 256) as u8];
    let sv = seq![(v % 256) as u8];
    if u / 256 != v / 256 {
        lemma_be_order(m, u / 256, v / 256);
        lemma_diverge_cat(be_bytes(m, u / 256), be_bytes(m, v / 256), su, sv);
    } else {
        lemma_common_prefix(be_bytes(m, u / 256), su, sv);
        assert(su[0] != sv[0]);
    }
}

/// `2^64` is `256^8`.
pub proof fn lemma_pow256_8()
    ensures
        pow256(8) == 0x1_0000_0000_0000_0000nat,
{
    reveal_with_fuel(pow256, 9);
}

pub proof fn lemma_int_order(x: i64, y: i64)
    requires
        x != y,
    ensures
        diverge(enc_int(x), enc_int(y)),
        bytes_lt(enc_int(x), enc_int(y)) == (x < y),
{
    lemma_pow256_8();
    lemma_be_order(
        8,
        (x as int + 0x8000_0000_0000_0000int) as nat,
        (y as int + 0x8000_0000_0000_0000int) as nat,
    );
}

// ---------------------------------------------------------------------
// Text.

/// The escape of one byte.
pub open spec fn esc1(b: u8) -> Seq<u8> {
    if b == 0 {
        seq![0u8, 0xffu8]
    } else {
        seq![b]
    }
}

proof fn lemma_enc_text_first(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        enc_text(s) == esc1(s[0]) + enc_text(s.drop_first()),
        enc_text(s)[0] == s[0],
        enc_text(s).len() > 0,
{
    assert(enc_text(s) =~= esc1(s[0]) + enc_text(s.drop_first()));
}

/// The encoding of the empty text comes before that of any other text,
/// and they diverge.
proof fn lemma_text_empty(t: Seq<u8>)
    requires
        t.len() > 0,
    ensures
        diverge(enc_text(seq![]), enc_text(t)),
        bytes_lt(enc_text(seq![]), enc_text(t)),
{
    lemma_enc_text_first(t);
    let e = enc_text(seq![]);
    assert(e =~= seq![0u8, 0u8]);
    if t[0] == 0 {
        let rest = enc_text(t.drop_first());
        assert(enc_text(t) =~= seq![0u8] + (seq![0xffu8] + rest));
        assert(e =~= seq![0u8] + seq![0u8]);
        assert((seq![0xffu8] + rest)[0] == 0xff);
        lemma_common_prefix(seq![0u8], seq![0u8], seq![0xffu8] + rest);
    }
}

/// Two different texts have diverging encodings, in the order of the
/// texts.
pub proof fn lemma_text_order(s: Seq<u8>, t: Seq<u8>)
    requires
        s != t,
    ensures
        diverge(enc_text(s), enc_text(t)),
        bytes_lt(enc_text(s), enc_text(t)) == bytes_lt(s, t),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= seq![]);
        if t.len() == 0 {
            assert(s =~= t);
        }
        lemma_text_empty(t);
    } else if t.len() == 0 {
        assert(t =~= seq![]);
        lemma_text_empty(s);
        lemma_diverge_sym(enc_text(t), enc_text(s));
        lemma_diverge_lt(enc_text(t), enc_text(s));
    } else {
        lemma_enc_text_first(s);
        lemma_enc_text_first(t);
        if s[0] == t[0] {
            if s.drop_first() == t.drop_first() {
                assert(s =~= seq![s[0]] + s.drop_first());
                assert(t =~= seq![t[0]] + t.drop_first());
            }
            lemma_text_order(s.drop_first(), t.drop_first());
            lemma_common_prefix(esc1(s[0]), enc_text(s.drop_first()), enc_text(t.drop_first()));
        }
    }
}

// ---------------------------------------------------------------------
// One component, then tuples.

/// A component before DESC complements it.
pub open spec fn enc_plain(c: KeyCol, v: Val) -> Seq<u8> {
    if c.nullable {
        if v is Null {
            seq![0u8]
        } else {
            seq![1u8] + enc_payload(v)
        }
    } else {
        enc_payload(v)
    }
}

proof fn lemma_payload_order(c: KeyCol, x: Val, y: Val)
    requires
        key_val_fits(c, x),
        key_val_fits(c, y),
        !(x is Null),
        !(y is Null),
        x != y,
    ensures
        diverge(enc_payload(x), enc_payload(y)),
        bytes_lt(enc_payload(x), enc_payload(y)) == val_asc_lt(x, y),
{
    match (x, y) {
        (Val::Int(a), Val::Int(b)) => lemma_int_order(a, b),
        (Val::Text(a), Val::Text(b)) => lemma_text_order(a, b),
        _ => {},
    }
}

proof fn lemma_plain_order(c: KeyCol, x: Val, y: Val)
    requires
        key_val_fits(c, x),
        key_val_fits(c, y),
        x != y,
    ensures
        diverge(enc_plain(c, x), enc_plain(c, y)),
        bytes_lt(enc_plain(c, x), enc_plain(c, y)) == val_asc_lt(x, y),
{
    if c.nullable {
        if x is Null {
            assert((seq![1u8] + enc_payload(y))[0] == 1);
        } else if y is Null {
            assert((seq![1u8] + enc_payload(x))[0] == 1);
        } else {
            lemma_payload_order(c, x, y);
            lemma_common_prefix(seq![1u8], enc_payload(x), enc_payload(y));
        }
    } else {
        lemma_payload_order(c, x, y);
    }
}

/// `enc_val` is `enc_plain`, complemented in a DESC column.
pub proof fn lemma_enc_val_plain(c: KeyCol, v: Val)
    ensures
        enc_val(c, v) == (if c.desc {
            flip(enc_plain(c, v))
        } else {
            enc_plain(c, v)
        }),
{
}

/// Two different values of a key column have diverging encodings, in the
/// column's order.
pub proof fn lemma_val_order(c: KeyCol, x: Val, y: Val)
    requires
        key_val_fits(c, x),
        key_val_fits(c, y),
        x != y,
    ensures
        diverge(enc_val(c, x), enc_val(c, y)),
        bytes_lt(enc_val(c, x), enc_val(c, y)) == col_lt(c, x, y),
{
    if c.desc {
        lemma_plain_order(c, y, x);
        lemma_diverge_sym(enc_plain(c, y), enc_plain(c, x));
        lemma_flip_order(enc_plain(c, x), enc_plain(c, y));
    } else {
        lemma_plain_order(c, x, y);
    }
}

proof fn lemma_key_fits_rest(cols: Seq<KeyCol>, a: Seq<Val>)
    requires
        key_fits(cols, a),
        cols.len() > 0,
    ensures
        key_fits(cols.drop_first(), a.drop_first()),
        key_val_fits(cols[0], a[0]),
{
    assert(key_val_fits(cols[0], a[0]));
    assert forall|i: int| 0 <= i < cols.drop_first().len() implies key_val_fits(
        #[trigger] cols.drop_first()[i],
        a.drop_first()[i],
    ) by {
        assert(key_val_fits(cols[i + 1], a[i + 1]));
    }
}

/// Two different tuples that fit the key columns have diverging keys, in
/// the order of the tuples.
pub proof fn lemma_enc_key_order(cols: Seq<KeyCol>, a: Seq<Val>, b: Seq<Val>)
    requires
        key_fits(cols, a),
        key_fits(cols, b),
        a != b,
    ensures
        diverge(enc_key(cols, a), enc_key(cols, b)),
        bytes_lt(enc_key(cols, a), enc_key(cols, b)) == key_lt(cols, a, b),
    decreases cols.len(),
{
    if cols.len() == 0 {
        assert(a =~= b);
    } else {
        lemma_key_fits_rest(cols, a);
        lemma_key_fits_rest(cols, b);
        let ea = enc_val(cols[0], a[0]);
        let eb = enc_val(cols[0], b[0]);
        let ra = enc_key(cols.drop_first(), a.drop_first());
        let rb = enc_key(cols.drop_first(), b.drop_first());
        if a[0] != b[0] {
            lemma_val_order(cols[0], a[0], b[0]);
            lemma_diverge_cat(ea, eb, ra, rb);
        } else {
            if a.drop_first() == b.drop_first() {
                assert(a =~= seq![a[0]] + a.drop_first());
                assert(b =~= seq![b[0]] + b.drop_first());
            }
            lemma_enc_key_order(cols.drop_first(), a.drop_first(), b.drop_first());
            lemma_common_prefix(ea, ra, rb);
        }
    }
}

pub proof fn lemma_key_lt_irrefl(cols: Seq<KeyCol>, a: Seq<Val>)
    ensures
        !key_lt(cols, a, a),
    decreases cols.len(),
{
    if cols.len() > 0 && a.len() > 0 {
        lemma_key_lt_irrefl(cols.drop_first(), a.drop_first());
    }
}

/// `enc_keeps_order` holds.
pub proof fn proof_enc_keeps_order()
    ensures
        enc_keeps_order(),
{
    assert forall|cols: Seq<KeyCol>, a: Seq<Val>, b: Seq<Val>|
        key_fits(cols, a) && key_fits(cols, b) implies (bytes_lt(
        #[trigger] enc_key(cols, a),
        #[trigger] enc_key(cols, b),
    ) <==> key_lt(cols, a, b)) by {
        if a == b {
            lemma_lt_irrefl(enc_key(cols, a));
            lemma_key_lt_irrefl(cols, a);
        } else {
            lemma_enc_key_order(cols, a, b);
        }
    }
}

/// `enc_injective` holds.
pub proof fn proof_enc_injective()
    ensures
        enc_injective(),
{
    assert forall|cols: Seq<KeyCol>, a: Seq<Val>, b: Seq<Val>|
        key_fits(cols, a) && key_fits(cols, b) && #[trigger] enc_key(cols, a) == #[trigger] enc_key(
            cols,
            b,
        ) implies a == b by {
        if a != b {
            lemma_enc_key_order(cols, a, b);
            lemma_diverge_lt(enc_key(cols, a), enc_key(cols, b));
        }
    }
}

} // verus!
