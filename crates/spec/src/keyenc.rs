//! Keys of any type (DESIGN.md, The storage and query cores, S1).
//!
//! Every tree, a table or an index, is keyed by a byte string: the
//! order-preserving encoding of a tuple of values. The tree compares keys
//! as bytes (`bytes_lt`); the encoding makes that the order of the tuples
//! (`key_lt`). The obligations are `enc_keeps_order` and `enc_injective`
//! (`backlog/keys-and-indexes.md` proves them).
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

} // verus!
