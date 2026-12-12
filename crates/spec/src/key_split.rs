//! Locate the primary suffix of a secondary key without decoding values.
//! The suffix is opaque and can have any length. lemma_split_encoded
//! ties the parser to the actual order-preserving encoder.
use crate::*;
use vstd::prelude::*;

verus! {

spec fn offset(n: nat, end: Option<nat>) -> Option<nat> {
    match end { Some(m) => Some(n + m), None => None }
}

// A text terminator is two zeros. A literal zero escapes as zero, 255.
// Both bytes are complemented in a descending column.
spec fn text_end(s: Seq<u8>, z: u8) -> Option<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] != z {
        offset(1, text_end(s.skip(1), z))
    } else if s.len() < 2 {
        None
    } else if s[1] == z {
        Some(2)
    } else if s[1] == 255 - z {
        offset(2, text_end(s.skip(2), z))
    } else {
        None
    }
}

fn scan_text(data: &[u8], z: u8) -> (r: Option<usize>)
    ensures
        match r {
            Some(n) => n <= data.len() && text_end(data@, z) == Some(n as nat),
            None => text_end(data@, z) is None,
        },
{
    let mut i = 0usize;
    assert(data@.skip(0) =~= data@);
    while i < data.len()
        invariant
            i <= data.len(),
            text_end(data@, z) == offset(i as nat, text_end(data@.skip(i as int), z)),
        decreases data.len() - i,
    {
        let ghost rest = data@.skip(i as int);
        assert(rest[0] == data@[i as int]);
        if data[i] != z {
            assert(rest.skip(1) =~= data@.skip(i + 1));
            i += 1;
        } else {
            if data.len() - i < 2 {
                return None;
            }
            assert(rest[1] == data@[i + 1]);
            if data[i + 1] == z {
                return Some(i + 2);
            }
            if data[i + 1] != 255 - z {
                return None;
            }
            assert(rest.skip(2) =~= data@.skip(i + 2));
            i += 2;
        }
    }
    None
}

spec fn component(c: KeyCol, s: Seq<u8>) -> Option<(nat, bool)> {
    let z = if c.desc { 255u8 } else { 0u8 };
    let tag = if c.desc { 254u8 } else { 1u8 };
    let start = if c.nullable { 1nat } else { 0nat };
    if c.nullable && s.len() == 0 {
        None
    } else if c.nullable && s[0] == z {
        Some((1, true))
    } else if c.nullable && s[0] != tag {
        None
    } else {
        match c.ty {
            ColType::Int => if s.len() >= start + 8 { Some((start + 8, false)) } else { None },
            ColType::Text => match text_end(s.skip(start as int), z) {
                Some(n) => Some((start + n, false)),
                None => None,
            },
        }
    }
}

spec fn matches_end(r: Option<(usize, bool)>, end: Option<(nat, bool)>, len: nat) -> bool {
    match r {
        Some((n, nulls)) => n <= len && end == Some((n as nat, nulls)),
        None => end is None,
    }
}

fn scan_component(c: KeyCol, data: &[u8]) -> (r: Option<(usize, bool)>)
    ensures matches_end(r, component(c, data@), data@.len()),
{
    let z = if c.desc { 255u8 } else { 0u8 };
    let mut start = 0usize;
    if c.nullable {
        if data.len() == 0 { return None; }
        if data[0] == z { return Some((1, true)); }
        let tag = if c.desc { 254u8 } else { 1u8 };
        if data[0] != tag { return None; }
        start = 1;
    }
    match c.ty {
        ColType::Int => if data.len() - start >= 8 { Some((start + 8, false)) } else { None },
        ColType::Text => {
            let rest = vstd::slice::slice_subrange(data, start, data.len());
            assert(rest@ =~= data@.skip(start as int));
            let n = scan_text(rest, z)?;
            Some((start + n, false))
        },
    }
}

spec fn advance(n: nat, nulls: bool, result: Option<(nat, bool)>) -> Option<(nat, bool)> {
    match result {
        Some((m, more)) => Some((n + m, nulls || more)),
        None => None,
    }
}

pub closed spec fn tuple_end(cols: Seq<KeyCol>, data: Seq<u8>) -> Option<(nat, bool)>
    decreases cols.len(),
{
    if cols.len() == 0 {
        Some((0, false))
    } else {
        match component(cols[0], data) {
            Some((n, b)) => advance(n, b, tuple_end(cols.drop_first(), data.skip(n as int))),
            None => None,
        }
    }
}

/// Byte count and presence of NULL in the leading tuple. None means a
/// malformed or incomplete component. The suffix is never interpreted.
pub fn split_key(cols: &[KeyCol], data: &[u8]) -> (r: Option<(usize, bool)>)
    ensures
        match r {
            Some((n, b)) => n <= data.len() && tuple_end(cols@, data@) == Some((n as nat, b)),
            None => tuple_end(cols@, data@) is None,
        },
{
    let mut i = 0usize;
    let mut pos = 0usize;
    let mut nulls = false;
    assert(cols@.skip(0) =~= cols@);
    assert(data@.skip(0) =~= data@);
    while i < cols.len()
        invariant
            i <= cols.len(),
            pos <= data.len(),
            tuple_end(cols@, data@) == advance(pos as nat, nulls,
                tuple_end(cols@.skip(i as int), data@.skip(pos as int))),
        decreases cols.len() - i,
    {
        let rest = vstd::slice::slice_subrange(data, pos, data.len());
        assert(rest@ =~= data@.skip(pos as int));
        assert(cols@.skip(i as int)[0] == cols@[i as int]);
        let (n, b) = scan_component(cols[i], rest)?;
        assert(cols@.skip(i as int).drop_first() =~= cols@.skip(i + 1));
        assert(rest@.skip(n as int) =~= data@.skip(pos + n));
        pos += n;
        nulls = nulls || b;
        i += 1;
    }
    Some((pos, nulls))
}

proof fn text_roundtrip(s: Seq<u8>, desc: bool, tail: Seq<u8>)
    ensures
        text_end(key_dir(desc, enc_text(s)) + tail, if desc { 255u8 } else { 0u8 })
            == Some(enc_text(s).len()),
    decreases s.len(),
{
    let data = key_dir(desc, enc_text(s)) + tail;
    let z = if desc { 255u8 } else { 0u8 };
    if s.len() == 0 {
        assert(data[0] == z && data[1] == z);
    } else {
        let t = s.drop_first();
        text_roundtrip(t, desc, tail);
        let head = esc1(s[0]);
        assert(enc_text(s) =~= head + enc_text(t));
        lemma_flip_cat(head, enc_text(t));
        let rest = key_dir(desc, enc_text(t)) + tail;
        if s[0] == 0 {
            assert(data[0] == z && data[1] == 255 - z);
            assert(data.skip(2) =~= rest);
        } else {
            assert(data[0] != z);
            assert(data.skip(1) =~= rest);
        }
    }
}

proof fn component_roundtrip(c: KeyCol, v: Val, tail: Seq<u8>)
    requires key_val_fits(c, v),
    ensures component(c, enc_val(c, v) + tail) == Some((enc_val(c, v).len(), v is Null)),
{
    let data = enc_val(c, v) + tail;
    if v is Null {
        assert(data[0] == if c.desc { 255u8 } else { 0u8 });
    } else {
        let start = if c.nullable { 1int } else { 0int };
        if c.nullable {
            lemma_flip_cat(seq![1u8], enc_payload(v));
            assert(data[0] == if c.desc { 254u8 } else { 1u8 });
        }
        assert(data.skip(start) =~= key_dir(c.desc, enc_payload(v)) + tail);
        match v {
            Val::Text(t) => text_roundtrip(t, c.desc, tail),
            Val::Int(x) => lemma_be_len(8, (x as int + 0x8000_0000_0000_0000int) as nat),
            _ => {},
        }
    }
}

/// For any well-typed projected key the split is exact, regardless of
/// the length or contents of the appended primary key.
pub proof fn lemma_split_encoded(cols: Seq<KeyCol>, vals: Seq<Val>, suffix: Seq<u8>)
    requires key_fits(cols, vals),
    ensures tuple_end(cols, enc_key(cols, vals) + suffix)
        == Some((enc_key(cols, vals).len(), vals.contains(Val::Null))),
    decreases cols.len(),
{
    if cols.len() > 0 {
        let cs = cols.drop_first();
        let vs = vals.drop_first();
        assert forall|i: int| 0 <= i < cs.len() implies key_val_fits(#[trigger] cs[i], vs[i]) by {
            assert(cs[i] == cols[i + 1] && vs[i] == vals[i + 1]);
        }
        lemma_split_encoded(cs, vs, suffix);
        let tail = enc_key(cs, vs) + suffix;
        let head = enc_val(cols[0], vals[0]);
        component_roundtrip(cols[0], vals[0], tail);
        let data = enc_key(cols, vals) + suffix;
        assert(data =~= head + tail);
        assert(data.skip(head.len() as int) =~= tail);
        assert(vals == seq![vals[0]] + vs);
        assert(vals.contains(Val::Null) == (vals[0] is Null || vs.contains(Val::Null))) by {
            if vals.contains(Val::Null) {
                let i = choose|i: int| 0 <= i < vals.len() && vals[i] == Val::Null;
                if i > 0 { assert(vs[i - 1] == Val::Null); }
            } else if vs.contains(Val::Null) {
                let i = choose|i: int| 0 <= i < vs.len() && vs[i] == Val::Null;
                assert(vals[i + 1] == Val::Null);
            }
        }
    }
}

/// The earlier entry lies in the later entry's non-NULL index range.
pub open spec fn unique_conflict(cols: Seq<KeyCol>, a: Seq<u8>, b: Seq<u8>) -> bool {
    match tuple_end(cols, b) {
        Some((n, false)) => n <= b.len() && has_prefix(a, b.take(n as int)),
        _ => false,
    }
}

proof fn divergent_prefix(a: Seq<u8>, b: Seq<u8>, tail: Seq<u8>)
    requires diverge(a, b),
    ensures !has_prefix(a + tail, b),
    decreases a.len(),
{
    if has_prefix(a + tail, b) {
        assert((a + tail)[0] == b[0]);
        assert(a[0] == b[0]);
        assert((a.drop_first() + tail).take(b.len() - 1) =~= b.drop_first());
        divergent_prefix(a.drop_first(), b.drop_first(), tail);
    }
}

/// A conflict means equality of the projected values with no NULLs,
/// even for unequal variable-width primary keys.
pub proof fn lemma_unique_conflict(cols: Seq<KeyCol>, x: Seq<Val>, y: Seq<Val>, p: Seq<u8>, q: Seq<u8>)
    requires key_fits(cols, x), key_fits(cols, y),
    ensures unique_conflict(cols, enc_key(cols, x) + p, enc_key(cols, y) + q)
        == (x == y && !y.contains(Val::Null)),
{
    lemma_split_encoded(cols, y, q);
    let a = enc_key(cols, x);
    let b = enc_key(cols, y);
    assert((b + q).take(b.len() as int) =~= b);
    if x == y {
        assert((a + p).take(b.len() as int) =~= b);
    } else {
        lemma_enc_key_order(cols, x, y);
        divergent_prefix(a, b, p);
    }
}

proof fn prefix_between(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, p: Seq<u8>)
    requires bytes_lt(a, b), bytes_lt(b, c), has_prefix(a, p), has_prefix(c, p),
    ensures has_prefix(b, p),
    decreases p.len(),
{
    if p.len() > 0 {
        assert(a[0] == p[0] && c[0] == p[0]);
        assert(b[0] == p[0]);
        assert(a.drop_first().take(p.len() - 1) =~= p.drop_first());
        assert(c.drop_first().take(p.len() - 1) =~= p.drop_first());
        prefix_between(a.drop_first(), b.drop_first(), c.drop_first(), p.drop_first());
        assert(b.take(p.len() as int) =~= p) by {
            assert forall|i: int| 0 <= i < p.len() implies b[i] == p[i] by {
                if i > 0 {
                    assert(b.drop_first().take(p.len() - 1)[i - 1] == p.drop_first()[i - 1]);
                }
            }
        }
    } else {
        assert(b.take(0) =~= p);
    }
}

pub open spec fn unique_entries(cols: Seq<KeyCol>, entries: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < entries.len() ==>
        !unique_conflict(cols, (#[trigger] entries[i]).0, (#[trigger] entries[j]).0)
}

pub open spec fn adjacent_unique(cols: Seq<KeyCol>, entries: Seq<Entry>, n: int) -> bool {
    forall|j: int| 0 < j < n ==>
        !unique_conflict(cols, entries[j - 1].0, (#[trigger] entries[j]).0)
}

/// In a sorted index, any conflicting pair implies a conflicting
/// adjacent pair ending at the same later entry.
pub proof fn lemma_unique_neighbors(cols: Seq<KeyCol>, entries: Seq<Entry>)
    requires keys_sorted(entries),
    ensures unique_entries(cols, entries) == adjacent_unique(cols, entries, entries.len() as int),
{
    if adjacent_unique(cols, entries, entries.len() as int) {
        assert forall|i: int, j: int| 0 <= i < j < entries.len() implies
            !unique_conflict(cols, (#[trigger] entries[i]).0, (#[trigger] entries[j]).0) by {
            let a = entries[i].0;
            let b = entries[j - 1].0;
            let c = entries[j].0;
            if unique_conflict(cols, a, c) && i < j - 1 {
                let n = (tuple_end(cols, c)->0).0;
                prefix_between(a, b, c, c.take(n as int));
            }
        }
    }
}

} // verus!
