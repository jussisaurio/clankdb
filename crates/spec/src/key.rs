//! Keys at run time (DESIGN.md, The storage and query cores, S1).
//!
//! A key is a byte string (`keyenc::enc_key` of a tuple), compared by
//! `bytes_lt`. `Key::W(w)` holds the 8 big-endian bytes of `w` in one
//! machine word: the key of a tree keyed by one INTEGER NOT NULL ASC column,
//! which compares with one `u64` compare and does not allocate. `Key::B`
//! holds any other key. A tree holds keys of one shape (`KeyDef::word`
//! decides it), so the derived `Ord` is the byte order within a tree;
//! verified code compares with `key_less` and `key_same`, which hold for
//! any two keys.
use crate::keyenc::*;
use crate::value::*;
use vstd::prelude::*;

verus! {

/// A key: the bytes of `view`.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Key {
    W(u64),
    B(Vec<u8>),
}

impl View for Key {
    type V = Seq<u8>;

    open spec fn view(&self) -> Seq<u8> {
        match self {
            Key::W(w) => be_bytes(8, *w as nat),
            Key::B(v) => v@,
        }
    }
}

impl DeepView for Key {
    type V = Seq<u8>;

    open spec fn deep_view(&self) -> Seq<u8> {
        self@
    }
}

/// The bytes of `n` big-endian bytes of `u`.
fn be_vec(n: usize, u: u64) -> (r: Vec<u8>)
    ensures
        r@ == be_bytes(n as nat, u as nat),
    decreases n,
{
    if n == 0 {
        Vec::new()
    } else {
        let mut v = be_vec(n - 1, u / 256);
        v.push((u % 256) as u8);
        v
    }
}

/// One more byte of a big-endian number.
proof fn lemma_be_step(w: Seq<u8>, k: nat, v: nat)
    requires
        k < w.len(),
        be_bytes(k, v) == w.take(k as int),
    ensures
        be_bytes(k + 1, v * 256 + w[k as int] as nat) == w.take(k + 1 as int),
{
    let l = w[k as int] as nat;
    assert((v * 256 + l) / 256 == v && (v * 256 + l) % 256 == l) by (nonlinear_arith)
        requires
            l < 256,
    ;
    assert(w.take(k + 1 as int) =~= w.take(k as int) + seq![w[k as int]]);
}

/// The word whose 8 big-endian bytes are `w`.
#[inline]
fn be_word(w: &[u8]) -> (r: u64)
    requires
        w@.len() == 8,
    ensures
        be_bytes(8, r as nat) == w@,
{
    proof {
        assert(w@.take(0) =~= Seq::<u8>::empty());
        lemma_be_step(w@, 0, 0);
    }
    let x0 = w[0] as u64;
    proof {
        lemma_be_step(w@, 1, x0 as nat);
    }
    let x1 = x0 * 256 + w[1] as u64;
    proof {
        lemma_be_step(w@, 2, x1 as nat);
    }
    let x2 = x1 * 256 + w[2] as u64;
    proof {
        lemma_be_step(w@, 3, x2 as nat);
    }
    let x3 = x2 * 256 + w[3] as u64;
    proof {
        lemma_be_step(w@, 4, x3 as nat);
    }
    let x4 = x3 * 256 + w[4] as u64;
    proof {
        lemma_be_step(w@, 5, x4 as nat);
    }
    let x5 = x4 * 256 + w[5] as u64;
    proof {
        lemma_be_step(w@, 6, x5 as nat);
    }
    let x6 = x5 * 256 + w[6] as u64;
    proof {
        lemma_be_step(w@, 7, x6 as nat);
    }
    let x7 = x6 * 256 + w[7] as u64;
    proof {
        assert(w@.take(8) =~= w@);
    }
    x7
}

/// `bytes_lt` on slices: past the common prefix eight bytes at a time,
/// then byte by byte.
#[inline]
pub fn bytes_less(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == bytes_lt(a@, b@),
{
    let mut i: usize = 0;
    assert(a@.skip(0) =~= a@);
    assert(b@.skip(0) =~= b@);
    while a.len() - i >= 8 && b.len() - i >= 8
        invariant
            i <= a.len(),
            i <= b.len(),
            bytes_lt(a@, b@) == bytes_lt(a@.skip(i as int), b@.skip(i as int)),
        decreases a.len() - i,
    {
        let x = vstd::bytes::u64_from_le_bytes(vstd::slice::slice_subrange(a, i, i + 8));
        let y = vstd::bytes::u64_from_le_bytes(vstd::slice::slice_subrange(b, i, i + 8));
        let ghost ca = a@.subrange(i as int, i + 8);
        let ghost cb = b@.subrange(i as int, i + 8);
        if x != y {
            // The first difference is in these eight bytes: their order as
            // big-endian words is the order of the strings.
            let u = be_word(vstd::slice::slice_subrange(a, i, i + 8));
            let v = be_word(vstd::slice::slice_subrange(b, i, i + 8));
            proof {
                assert(u != v);
                lemma_pow256_8();
                lemma_be_order(8, u as nat, v as nat);
                lemma_diverge_cat(ca, cb, a@.skip(i + 8), b@.skip(i + 8));
                assert(a@.skip(i as int) =~= ca + a@.skip(i + 8));
                assert(b@.skip(i as int) =~= cb + b@.skip(i + 8));
            }
            return u < v;
        }
        proof {
            vstd::bytes::lemma_auto_spec_u64_to_from_le_bytes();
            assert(vstd::bytes::spec_u64_to_le_bytes(vstd::bytes::spec_u64_from_le_bytes(ca))
                == ca);
            assert(vstd::bytes::spec_u64_to_le_bytes(vstd::bytes::spec_u64_from_le_bytes(cb))
                == cb);
            assert(a@.skip(i as int) =~= ca + a@.skip(i + 8));
            assert(b@.skip(i as int) =~= ca + b@.skip(i + 8));
            lemma_common_prefix(ca, a@.skip(i + 8), b@.skip(i + 8));
        }
        i += 8;
    }
    while i < a.len() && i < b.len()
        invariant
            i <= a.len(),
            i <= b.len(),
            bytes_lt(a@, b@) == bytes_lt(a@.skip(i as int), b@.skip(i as int)),
        decreases a.len() - i,
    {
        assert(a@.skip(i as int)[0] == a@[i as int]);
        assert(b@.skip(i as int)[0] == b@[i as int]);
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        assert(a@.skip(i as int).drop_first() =~= a@.skip(i + 1));
        assert(b@.skip(i as int).drop_first() =~= b@.skip(i + 1));
        i += 1;
    }
    i < b.len()
}

/// Equality on slices.
pub fn bytes_same(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            a@.take(i as int) == b@.take(i as int),
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        assert(a@.take(i + 1) =~= a@.take(i as int).push(a@[i as int]));
        assert(b@.take(i + 1) =~= b@.take(i as int).push(b@[i as int]));
        i += 1;
    }
    assert(a@ =~= a@.take(i as int));
    assert(b@ =~= b@.take(i as int));
    true
}

/// Two words compare as their bytes do.
pub proof fn lemma_word_order(x: u64, y: u64)
    ensures
        bytes_lt(be_bytes(8, x as nat), be_bytes(8, y as nat)) == (x < y),
        (be_bytes(8, x as nat) == be_bytes(8, y as nat)) == (x == y),
{
    if x != y {
        lemma_pow256_8();
        lemma_be_order(8, x as nat, y as nat);
        lemma_diverge_lt(be_bytes(8, x as nat), be_bytes(8, y as nat));
    } else {
        lemma_bytes_lt_irrefl(be_bytes(8, x as nat));
    }
}

/// The order of keys: `bytes_lt` of their bytes.
#[inline]
pub fn key_less(a: &Key, b: &Key) -> (r: bool)
    ensures
        r == bytes_lt(a@, b@),
{
    if let (Key::W(x), Key::W(y)) = (a, b) {
        proof {
            lemma_word_order(*x, *y);
        }
        *x < *y
    } else {
        key_less_any(a, b)
    }
}

/// `key_less` off the word path.
#[inline(never)]
fn key_less_any(a: &Key, b: &Key) -> (r: bool)
    ensures
        r == bytes_lt(a@, b@),
{
    match (a, b) {
        (Key::W(x), Key::W(y)) => {
            proof {
                lemma_word_order(*x, *y);
            }
            *x < *y
        },
        (Key::B(u), Key::B(v)) => bytes_less(u.as_slice(), v.as_slice()),
        // The empty key (a scan's lower bound) is before every word; no
        // allocation.
        (Key::W(x), Key::B(v)) => {
            if v.len() == 0 {
                proof {
                    assert(v@ =~= Seq::<u8>::empty());
                    lemma_bytes_lt_empty(a@);
                }
                return false;
            }
            let u = be_vec(8, *x);
            bytes_less(u.as_slice(), v.as_slice())
        },
        (Key::B(u), Key::W(y)) => {
            if u.len() == 0 {
                proof {
                    assert(u@ =~= Seq::<u8>::empty());
                    lemma_be_len(8, *y as nat);
                    lemma_bytes_lt_empty(b@);
                }
                return true;
            }
            let v = be_vec(8, *y);
            bytes_less(u.as_slice(), v.as_slice())
        },
    }
}

/// Equality of keys: equality of their bytes.
#[inline]
pub fn key_same(a: &Key, b: &Key) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if let (Key::W(x), Key::W(y)) = (a, b) {
        proof {
            lemma_word_order(*x, *y);
        }
        *x == *y
    } else {
        key_same_any(a, b)
    }
}

/// `key_same` off the word path.
#[inline(never)]
fn key_same_any(a: &Key, b: &Key) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    match (a, b) {
        (Key::W(x), Key::W(y)) => {
            proof {
                lemma_word_order(*x, *y);
            }
            *x == *y
        },
        (Key::B(u), Key::B(v)) => bytes_same(u.as_slice(), v.as_slice()),
        (Key::W(x), Key::B(v)) => {
            let u = be_vec(8, *x);
            bytes_same(u.as_slice(), v.as_slice())
        },
        (Key::B(u), Key::W(y)) => {
            let v = be_vec(8, *y);
            bytes_same(u.as_slice(), v.as_slice())
        },
    }
}

/// `k` is below the exclusive upper bound `hi` (`None`: no bound).
pub open spec fn below(k: Seq<u8>, hi: Option<Seq<u8>>) -> bool {
    match hi {
        Some(h) => bytes_lt(k, h),
        None => true,
    }
}

/// `k` lies in the half-open range `[lo, hi)`.
pub open spec fn key_in(k: Seq<u8>, lo: Seq<u8>, hi: Option<Seq<u8>>) -> bool {
    !bytes_lt(k, lo) && below(k, hi)
}

pub open spec fn opt_key_view(k: Option<Key>) -> Option<Seq<u8>> {
    match k {
        Some(k) => Some(k@),
        None => None,
    }
}

/// `below` at run time.
#[inline]
pub fn key_below(k: &Key, hi: Option<&Key>) -> (r: bool)
    ensures
        r == below(
            k@,
            match hi {
                Some(h) => Some(h@),
                None => None,
            },
        ),
{
    match hi {
        Some(h) => key_less(k, h),
        None => true,
    }
}

impl Key {
    /// A verified clone, of the same shape.
    pub fn clone_key(&self) -> (r: Key)
        ensures
            r@ == self@,
            self is W ==> r == *self,
            r is B <==> self is B,
    {
        match self {
            Key::W(w) => Key::W(*w),
            Key::B(v) => {
                let c = v.clone();
                assert(c@ =~= v@);
                Key::B(c)
            },
        }
    }

    /// The empty key, before every other.
    pub fn empty() -> (k: Key)
        ensures
            k@ == Seq::<u8>::empty(),
    {
        Key::B(Vec::new())
    }

    /// The key of the integer `x` in a tree keyed by one INTEGER NOT NULL
    /// ASC column.
    pub fn int(x: i64) -> (k: Key)
        ensures
            k@ == enc_int(x),
            k is W,
    {
        let w: u64 = if x >= 0 {
            (x as u64) + 0x8000_0000_0000_0000u64
        } else {
            ((x + 0x7fff_ffff_ffff_ffffi64) + 1) as u64
        };
        assert(w as int == x as int + 0x8000_0000_0000_0000int);
        Key::W(w)
    }

    /// The integer whose key this is, if it is a word.
    pub fn as_int(&self) -> (r: Option<i64>)
        ensures
            r matches Some(x) ==> self@ == enc_int(x),
            self is W ==> r is Some,
    {
        match self {
            Key::W(w) => {
                let x: i64 = if *w >= 0x8000_0000_0000_0000u64 {
                    (*w - 0x8000_0000_0000_0000u64) as i64
                } else {
                    ((*w as i64) - 0x7fff_ffff_ffff_ffffi64) - 1
                };
                assert(x as int + 0x8000_0000_0000_0000int == *w as int);
                Some(x)
            },
            Key::B(_) => None,
        }
    }

    /// The bytes of the key.
    pub fn to_bytes(&self) -> (r: Vec<u8>)
        ensures
            r@ == self@,
    {
        match self {
            Key::W(w) => be_vec(8, *w),
            Key::B(v) => {
                let c = v.clone();
                assert(c@ =~= v@);
                c
            },
        }
    }

    /// The next key after this one in a tree of word keys, or `None` after
    /// the last word: an exclusive upper bound that holds this key and no
    /// other word.
    pub fn next_word(&self) -> (r: Option<Key>)
        requires
            self is W,
        ensures
            r matches Some(k) ==> k is W && forall|w: u64|
                #![trigger be_bytes(8, w as nat)]
                (bytes_lt(be_bytes(8, w as nat), k@) <==> !bytes_lt(self@, be_bytes(8, w as nat))),
            r is None ==> forall|w: u64|
                #![trigger be_bytes(8, w as nat)]
                !bytes_lt(self@, be_bytes(8, w as nat)),
    {
        match self {
            Key::W(w) => {
                if *w == u64::MAX {
                    proof {
                        assert forall|v: u64| #![trigger be_bytes(8, v as nat)] true implies !bytes_lt(
                            be_bytes(8, *w as nat),
                            be_bytes(8, v as nat),
                        ) by {
                            lemma_word_order(*w, v);
                        }
                    }
                    None
                } else {
                    let n = *w + 1;
                    proof {
                        assert forall|v: u64| #![trigger be_bytes(8, v as nat)] true implies (bytes_lt(
                            be_bytes(8, v as nat),
                            be_bytes(8, n as nat),
                        ) <==> !bytes_lt(be_bytes(8, *w as nat), be_bytes(8, v as nat))) by {
                            lemma_word_order(*w, v);
                            lemma_word_order(v, n);
                        }
                    }
                    Some(Key::W(n))
                }
            },
            Key::B(_) => None,
        }
    }
}

impl Clone for Key {
    fn clone(&self) -> Self {
        self.clone_key()
    }
}

// ---------------------------------------------------------------------
// The key of a row.

/// The key of a table or an index: the positions of its key columns in a
/// row (`idx`) and how each is encoded (`cols`).
#[derive(Debug)]
pub struct KeyDef {
    pub cols: Vec<KeyCol>,
    pub idx: Vec<usize>,
}

pub struct KeyDefV {
    pub cols: Seq<KeyCol>,
    pub idx: Seq<nat>,
}

impl View for KeyDef {
    type V = KeyDefV;

    open spec fn view(&self) -> KeyDefV {
        KeyDefV { cols: self.cols@, idx: self.idx@.map_values(|i: usize| i as nat) }
    }
}

/// The key of `row`, or `None` if its key values do not fit the key
/// columns (a NULL in a NOT NULL key column, a value of another type).
pub open spec fn row_key(d: KeyDefV, row: Seq<Val>) -> Option<Seq<u8>> {
    if d.idx.len() == d.cols.len() && (forall|i: int| 0 <= i < d.idx.len() ==> #[trigger] d.idx[i]
        < row.len()) && key_fits(d.cols, project(row, d.idx)) {
        Some(enc_key(d.cols, project(row, d.idx)))
    } else {
        None
    }
}

/// The keys of a tree keyed by `d` are words: one INTEGER NOT NULL ASC
/// column.
pub open spec fn word_key(d: KeyDefV) -> bool {
    d.cols.len() == 1 && d.cols[0] == KeyCol { ty: ColType::Int, desc: false, nullable: false }
}

/// The escape of the first `i` bytes, one more byte.
proof fn lemma_escape_push(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        escape(s.take(i + 1)) == escape(s.take(i)) + esc1(s[i]),
    decreases i,
{
    if i == 0 {
        assert(s.take(1).drop_first() =~= Seq::<u8>::empty());
        assert(escape(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
        assert(s.take(1)[0] == s[0]);
        assert(escape(s.take(1)) =~= esc1(s[0]) + escape(s.take(1).drop_first()));
        assert(escape(s.take(1)) =~= esc1(s[0]));
        assert(s.take(0) =~= Seq::<u8>::empty());
        assert(escape(s.take(0)) =~= Seq::<u8>::empty());
    } else {
        let t = s.drop_first();
        lemma_escape_push(t, i - 1);
        assert(s.take(i + 1).drop_first() =~= t.take(i));
        assert(s.take(i).drop_first() =~= t.take(i - 1));
        assert(s.take(i + 1)[0] == s[0]);
        assert(s.take(i)[0] == s[0]);
        assert(t[i - 1] == s[i]);
        assert(escape(s.take(i + 1)) =~= esc1(s[0]) + escape(t.take(i)));
        assert(escape(s.take(i)) =~= esc1(s[0]) + escape(t.take(i - 1)));
    }
}

/// `s`, complemented if `desc`.
pub open spec fn key_dir(desc: bool, s: Seq<u8>) -> Seq<u8> {
    if desc {
        flip(s)
    } else {
        s
    }
}

proof fn lemma_dir_cat(desc: bool, a: Seq<u8>, b: Seq<u8>)
    ensures
        key_dir(desc, a + b) == key_dir(desc, a) + key_dir(desc, b),
{
    lemma_flip_cat(a, b);
}

fn push_byte(out: &mut Vec<u8>, b: u8, desc: bool)
    ensures
        final(out)@ == old(out)@ + key_dir(desc, seq![b]),
{
    if desc {
        out.push(255 - b);
        assert(flip(seq![b]) =~= seq![(255 - b) as u8]);
    } else {
        out.push(b);
    }
    assert(out@ =~= old(out)@ + key_dir(desc, seq![b]));
}

fn push_be(out: &mut Vec<u8>, n: usize, u: u64, desc: bool)
    ensures
        final(out)@ == old(out)@ + key_dir(desc, be_bytes(n as nat, u as nat)),
    decreases n,
{
    if n > 0 {
        push_be(out, n - 1, u / 256, desc);
        push_byte(out, (u % 256) as u8, desc);
        proof {
            lemma_dir_cat(desc, be_bytes((n - 1) as nat, (u / 256) as nat), seq![(u % 256) as u8]);
        }
        assert(out@ =~= old(out)@ + key_dir(desc, be_bytes(n as nat, u as nat)));
    } else {
        assert(out@ =~= old(out)@ + key_dir(desc, be_bytes(n as nat, u as nat)));
    }
}

fn push_text(out: &mut Vec<u8>, t: &Vec<u8>, desc: bool)
    ensures
        final(out)@ == old(out)@ + key_dir(desc, enc_text(t@)),
{
    let ghost o0 = out@;
    let mut i: usize = 0;
    assert(t@.take(0) =~= Seq::<u8>::empty());
    assert(escape(t@.take(0)) =~= Seq::<u8>::empty());
    assert(out@ =~= o0 + key_dir(desc, escape(t@.take(0))));
    while i < t.len()
        invariant
            i <= t.len(),
            out@ == o0 + key_dir(desc, escape(t@.take(i as int))),
        decreases t.len() - i,
    {
        let ghost before = out@;
        proof {
            lemma_escape_push(t@, i as int);
            lemma_dir_cat(desc, escape(t@.take(i as int)), esc1(t@[i as int]));
        }
        if t[i] == 0 {
            push_byte(out, 0, desc);
            push_byte(out, 0xff, desc);
            proof {
                lemma_dir_cat(desc, seq![0u8], seq![0xffu8]);
                assert(seq![0u8] + seq![0xffu8] =~= esc1(t@[i as int]));
            }
        } else {
            push_byte(out, t[i], desc);
        }
        assert(out@ =~= o0 + key_dir(desc, escape(t@.take(i + 1))));
        i += 1;
    }
    assert(t@.take(i as int) =~= t@);
    push_byte(out, 0, desc);
    push_byte(out, 0, desc);
    proof {
        lemma_dir_cat(desc, seq![0u8], seq![0u8]);
        lemma_dir_cat(desc, escape(t@), seq![0u8, 0u8]);
        assert(seq![0u8] + seq![0u8] =~= seq![0u8, 0u8]);
    }
    assert(out@ =~= o0 + key_dir(desc, enc_text(t@)));
}

/// Append the encoding of `v` in key column `c`.
fn push_val(out: &mut Vec<u8>, c: KeyCol, v: &Value)
    requires
        key_val_fits(c, v@),
    ensures
        final(out)@ == old(out)@ + enc_val(c, v@),
{
    let ghost o0 = out@;
    proof {
        lemma_enc_val_plain(c, v@);
    }
    let d = c.desc;
    if c.nullable {
        match v {
            Value::Null => {
                push_byte(out, 0, d);
                return;
            },
            _ => {
                push_byte(out, 1, d);
            },
        }
    }
    let ghost o1 = out@;
    match v {
        Value::Int(x) => {
            let k = Key::int(*x);
            match k {
                Key::W(w) => push_be(out, 8, w, d),
                Key::B(_) => {},
            }
        },
        Value::Text(t) => push_text(out, t, d),
        _ => {},
    }
    proof {
        if c.nullable {
            lemma_dir_cat(d, seq![1u8], enc_payload(v@));
        }
    }
    assert(out@ =~= o0 + enc_val(c, v@));
}

proof fn lemma_enc_key_push(cols: Seq<KeyCol>, vals: Seq<Val>, i: int)
    requires
        0 <= i < cols.len(),
        cols.len() == vals.len(),
    ensures
        enc_key(cols.take(i + 1), vals.take(i + 1)) == enc_key(cols.take(i), vals.take(i)) + enc_val(
            cols[i],
            vals[i],
        ),
    decreases i,
{
    if i == 0 {
        assert(cols.take(1).drop_first() =~= Seq::<KeyCol>::empty());
        assert(vals.take(1).drop_first() =~= Seq::<Val>::empty());
        assert(enc_key(cols.take(0), vals.take(0)) =~= Seq::<u8>::empty());
        assert(enc_key(Seq::<KeyCol>::empty(), Seq::<Val>::empty()) =~= Seq::<u8>::empty());
        assert(cols.take(1)[0] == cols[0]);
        assert(vals.take(1)[0] == vals[0]);
        assert(enc_key(cols.take(1), vals.take(1)) =~= enc_val(cols[0], vals[0]) + enc_key(
            cols.take(1).drop_first(),
            vals.take(1).drop_first(),
        ));
        assert(enc_key(cols.take(1), vals.take(1)) =~= enc_val(cols[0], vals[0]));
    } else {
        lemma_enc_key_push(cols.drop_first(), vals.drop_first(), i - 1);
        assert(cols.take(i + 1).drop_first() =~= cols.drop_first().take(i));
        assert(vals.take(i + 1).drop_first() =~= vals.drop_first().take(i));
        assert(cols.take(i).drop_first() =~= cols.drop_first().take(i - 1));
        assert(vals.take(i).drop_first() =~= vals.drop_first().take(i - 1));
        assert(enc_key(cols.take(i + 1), vals.take(i + 1)) =~= enc_val(cols[0], vals[0]) + enc_key(
            cols.drop_first().take(i),
            vals.drop_first().take(i),
        ));
        assert(enc_key(cols.take(i), vals.take(i)) =~= enc_val(cols[0], vals[0]) + enc_key(
            cols.drop_first().take(i - 1),
            vals.drop_first().take(i - 1),
        ));
    }
}

impl KeyDef {
    pub fn clone_def(&self) -> (r: KeyDef)
        ensures
            r@ == self@,
    {
        let cols = self.cols.clone();
        let idx = self.idx.clone();
        assert(cols@ =~= self.cols@);
        assert(idx@ =~= self.idx@);
        KeyDef { cols, idx }
    }

    /// The keys of this definition are words.
    pub fn word(&self) -> (r: bool)
        ensures
            r == word_key(self@),
    {
        self.cols.len() == 1 && match self.cols[0].ty {
            ColType::Int => true,
            ColType::Text => false,
        } && !self.cols[0].desc && !self.cols[0].nullable
    }

    /// The key of `row` (`row_key`). A word key (one INTEGER column, the
    /// common case) takes a short path.
    #[inline]
    pub fn key_of(&self, row: &[Value]) -> (r: Option<Key>)
        ensures
            opt_key_view(r) == row_key(self@, row@.map_values(|v: Value| v@)),
            r matches Some(k) ==> (k is W <==> word_key(self@)),
    {
        let ghost rv = row@.map_values(|v: Value| v@);
        let ghost d = self@;
        if self.idx.len() == 1 && self.word() {
            let x = self.idx[0];
            if x < row.len() {
                if let Value::Int(v) = &row[x] {
                    let k = Key::int(*v);
                    proof {
                        let p = project(rv, d.idx);
                        assert(d.idx[0] == x as nat);
                        assert(rv[x as int] == row@[x as int]@);
                        assert(p[0] == Val::Int(*v));
                        assert(key_fits(d.cols, p));
                        assert(d.cols.drop_first() =~= Seq::<KeyCol>::empty());
                        assert(enc_key(d.cols.drop_first(), p.drop_first()) =~= Seq::<u8>::empty());
                        assert(enc_val(d.cols[0], p[0]) == enc_int(*v));
                        assert(enc_key(d.cols, p) =~= enc_int(*v));
                    }
                    return Some(k);
                }
            }
        }
        self.key_of_any(row)
    }

    /// [`KeyDef::key_of`] for any definition.
    #[inline(never)]
    fn key_of_any(&self, row: &[Value]) -> (r: Option<Key>)
        ensures
            opt_key_view(r) == row_key(self@, row@.map_values(|v: Value| v@)),
            r matches Some(k) ==> (k is W <==> word_key(self@)),
    {
        let ghost rv = row@.map_values(|v: Value| v@);
        let ghost d = self@;
        let room = match self.fit_room(row) {
            Some(n) => n,
            None => {
                return None;
            },
        };
        if self.word() {
            let x = self.idx[0];
            proof {
                assert(d.idx[0] == x as nat);
                assert(d.idx[0] < rv.len());
                assert(key_val_fits(d.cols[0], project(rv, d.idx)[0]));
                assert(project(rv, d.idx)[0] == rv[x as int]);
                assert(rv[x as int] == row@[x as int]@);
            }
            match &row[x] {
                Value::Int(v) => {
                    let k = Key::int(*v);
                    proof {
                        let p = project(rv, d.idx);
                        assert(p[0] == Val::Int(*v));
                        assert(d.cols.drop_first() =~= Seq::<KeyCol>::empty());
                        assert(enc_key(d.cols.drop_first(), p.drop_first()) =~= Seq::<u8>::empty());
                        assert(enc_val(d.cols[0], p[0]) == enc_int(*v));
                        assert(enc_key(d.cols, p) =~= enc_int(*v));
                    }
                    return Some(k);
                },
                _ => {
                    return None;
                },
            }
        }
        let mut out: Vec<u8> = Vec::with_capacity(room);
        self.push_key(row, &mut out);
        assert(out@ =~= enc_key(d.cols, project(rv, d.idx)));
        Some(Key::B(out))
    }

    /// Whether the key values of `row` fit the key columns (`row_key` is
    /// `Some`), and if so about the bytes of their encoding: the room to
    /// reserve.
    #[inline]
    fn fit_room(&self, row: &[Value]) -> (r: Option<usize>)
        ensures
            r is Some <==> row_key(self@, row@.map_values(|v: Value| v@)) is Some,
    {
        let ghost rv = row@.map_values(|v: Value| v@);
        let ghost d = self@;
        let n = self.cols.len();
        if self.idx.len() != n {
            return None;
        }
        let mut room: usize = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == self.cols.len(),
                n == self.idx.len(),
                d == self@,
                rv == row@.map_values(|v: Value| v@),
                forall|j: int| 0 <= j < i ==> #[trigger] d.idx[j] < rv.len() && key_val_fits(
                    d.cols[j],
                    rv[d.idx[j] as int],
                ),
            decreases n - i,
        {
            let x = self.idx[i];
            proof {
                assert(d.idx[i as int] == x as nat);
            }
            if x >= row.len() || !key_val_fits_exec(self.cols[i], &row[x]) {
                proof {
                    if x < row.len() {
                        assert(rv[x as int] == row@[x as int]@);
                        assert(project(rv, d.idx)[i as int] == rv[x as int]);
                        assert(!key_fits(d.cols, project(rv, d.idx)));
                    }
                }
                return None;
            }
            // The encoding of a value: a NULL byte, 8 bytes of an integer, or
            // the text and its two-byte end, more if it holds zero bytes.
            let w = match &row[x] {
                Value::Text(t) => t.len().saturating_add(3),
                _ => 9,
            };
            room = room.saturating_add(w);
            i += 1;
        }
        proof {
            assert forall|j: int| 0 <= j < d.idx.len() implies #[trigger] d.idx[j] < rv.len() by {}
            assert forall|j: int| 0 <= j < d.cols.len() implies key_val_fits(
                #[trigger] d.cols[j],
                project(rv, d.idx)[j],
            ) by {
                assert(project(rv, d.idx)[j] == rv[d.idx[j] as int]);
            }
        }
        Some(room)
    }

    /// Append the key of `row`, whose key values fit the key columns.
    #[inline]
    fn push_key(&self, row: &[Value], out: &mut Vec<u8>)
        requires
            row_key(self@, row@.map_values(|v: Value| v@)) is Some,
        ensures
            final(out)@ == old(out)@ + enc_key(
                self@.cols,
                project(row@.map_values(|v: Value| v@), self@.idx),
            ),
    {
        let ghost rv = row@.map_values(|v: Value| v@);
        let ghost d = self@;
        let ghost o0 = out@;
        let n = self.cols.len();
        let mut i: usize = 0;
        let ghost p = project(rv, d.idx);
        assert(d.cols.take(0) =~= Seq::<KeyCol>::empty());
        assert(out@ =~= o0 + enc_key(d.cols.take(0), p.take(0)));
        while i < n
            invariant
                i <= n,
                n == self.cols.len(),
                n == self.idx.len(),
                d == self@,
                p == project(rv, d.idx),
                rv == row@.map_values(|v: Value| v@),
                key_fits(d.cols, p),
                forall|j: int| 0 <= j < n ==> #[trigger] d.idx[j] < rv.len(),
                out@ == o0 + enc_key(d.cols.take(i as int), p.take(i as int)),
            decreases n - i,
        {
            let x = self.idx[i];
            proof {
                assert(d.idx[i as int] == x as nat);
                assert(p[i as int] == rv[x as int]);
                assert(rv[x as int] == row@[x as int]@);
                assert(key_val_fits(d.cols[i as int], p[i as int]));
                lemma_enc_key_push(d.cols, p, i as int);
            }
            push_val(out, self.cols[i], &row[x]);
            assert(out@ =~= o0 + enc_key(d.cols.take(i + 1), p.take(i + 1)));
            i += 1;
        }
        assert(d.cols.take(n as int) =~= d.cols);
        assert(p.take(n as int) =~= p);
    }

    /// The row column of the key, when the keys are words.
    #[inline]
    pub fn word_col(&self) -> (r: Option<usize>)
        ensures
            r is Some <==> (word_key(self@) && self@.idx.len() == 1),
            r matches Some(x) ==> self@.idx[0] == x,
    {
        if self.idx.len() == 1 && self.word() {
            Some(self.idx[0])
        } else {
            None
        }
    }

    /// [`KeyDef::row_has_key`] for keys that are words in row column `x`
    /// ([`KeyDef::word_col`]): one compare.
    #[inline]
    pub fn row_has_word(&self, x: usize, row: &[Value], k: &Key) -> (r: bool)
        requires
            word_key(self@),
            self@.idx.len() == 1,
            self@.idx[0] == x,
        ensures
            r == (row_key(self@, row@.map_values(|v: Value| v@)) == Some(k@)),
    {
        let ghost rv = row@.map_values(|v: Value| v@);
        let ghost d = self@;
        if x < row.len() {
            proof {
                assert(rv[x as int] == row@[x as int]@);
                assert(project(rv, d.idx)[0] == rv[x as int]);
            }
            if let Value::Int(v) = &row[x] {
                let rk = Key::int(*v);
                proof {
                    let p = project(rv, d.idx);
                    assert(p[0] == Val::Int(*v));
                    assert(key_fits(d.cols, p));
                    assert(d.cols.drop_first() =~= Seq::<KeyCol>::empty());
                    assert(enc_key(d.cols.drop_first(), p.drop_first()) =~= Seq::<u8>::empty());
                    assert(enc_val(d.cols[0], p[0]) == enc_int(*v));
                    assert(enc_key(d.cols, p) =~= enc_int(*v));
                }
                return key_same(&rk, k);
            }
            proof {
                assert(!key_val_fits(d.cols[0], project(rv, d.idx)[0]));
            }
        }
        false
    }

    /// Whether `row` has key `k` (`row_key(row) == Some(k)`). `buf` is a
    /// buffer for the encoding, so a caller that checks many rows allocates
    /// it once; a word key takes no buffer.
    pub fn row_has_key(&self, row: &[Value], k: &Key, buf: &mut Vec<u8>) -> (r: bool)
        ensures
            r == (row_key(self@, row@.map_values(|v: Value| v@)) == Some(k@)),
    {
        if let Some(x) = self.word_col() {
            return self.row_has_word(x, row, k);
        }
        let room = match self.fit_room(row) {
            Some(n) => n,
            None => {
                return false;
            },
        };
        buf.clear();
        buf.reserve(room);
        self.push_key(row, buf);
        assert(buf@ =~= enc_key(self@.cols, project(row@.map_values(|v: Value| v@), self@.idx)));
        match k {
            Key::B(v) => bytes_same(buf.as_slice(), v.as_slice()),
            Key::W(w) => {
                let u = be_vec(8, *w);
                bytes_same(buf.as_slice(), u.as_slice())
            },
        }
    }
}

/// `key_val_fits` at run time.
pub fn key_val_fits_exec(c: KeyCol, v: &Value) -> (r: bool)
    ensures
        r == key_val_fits(c, v@),
{
    match v {
        Value::Null => c.nullable,
        Value::Int(_) => match c.ty {
            ColType::Int => true,
            ColType::Text => false,
        },
        Value::Text(_) => match c.ty {
            ColType::Int => false,
            ColType::Text => true,
        },
        Value::Bool(_) => false,
    }
}

// ---------------------------------------------------------------------
// Ranges of keys.

impl Key {
    /// An exclusive upper bound just above this key, so `[self, r)` holds
    /// it: for a word the next word (`None` after the last), which holds no
    /// other word; otherwise the key followed by 0x00, its successor in
    /// byte order.
    pub fn point_hi(&self) -> (r: Option<Key>)
        ensures
            below(self@, opt_key_view(r)),
            self is W ==> (r matches Some(k) ==> k is W),
            self is B ==> opt_key_view(r) == Some(self@.push(0)),
    {
        match self {
            Key::W(_) => {
                let r = self.next_word();
                proof {
                    match self {
                        Key::W(w) => {
                            lemma_word_order(*w, *w);
                        },
                        _ => {},
                    }
                }
                r
            },
            Key::B(v) => {
                let mut c: Vec<u8> = Vec::with_capacity(v.len().saturating_add(1));
                c.extend_from_slice(v.as_slice());
                assert(c@ =~= v@);
                c.push(0);
                proof {
                    lemma_bytes_lt_succ(v@, v@);
                }
                Some(Key::B(c))
            },
        }
    }

    /// The end of the range of keys that start with this one
    /// (`prefix_end`).
    pub fn prefix_end(&self) -> (r: Option<Key>)
        ensures
            opt_key_view(r) == prefix_end(self@),
            r matches Some(k) ==> k is B,
    {
        let v = self.to_bytes();
        let mut n: usize = v.len();
        assert(v@.take(n as int) =~= v@);
        while n > 0 && v[n - 1] == 255
            invariant
                n <= v.len(),
                prefix_end(v@) == prefix_end(v@.take(n as int)),
            decreases n,
        {
            assert(v@.take(n as int).drop_last() =~= v@.take(n - 1));
            n -= 1;
        }
        if n == 0 {
            assert(v@.take(0) =~= Seq::<u8>::empty());
            None
        } else {
            let mut out: Vec<u8> = Vec::with_capacity(n);
            let mut i: usize = 0;
            while i < n - 1
                invariant
                    0 < n <= v.len(),
                    i <= n - 1,
                    out@ =~= v@.take(i as int),
                decreases n - 1 - i,
            {
                out.push(v[i]);
                assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int]));
                i += 1;
            }
            out.push(v[n - 1] + 1);
            assert(v@.take(n as int).drop_last() =~= v@.take(n - 1));
            Some(Key::B(out))
        }
    }
}

/// `p` is a prefix of `k`.
pub open spec fn has_prefix(k: Seq<u8>, p: Seq<u8>) -> bool {
    p.len() <= k.len() && k.take(p.len() as int) == p
}

/// The least byte string after every string that starts with `p`: `p`
/// with its trailing 0xFF bytes dropped and its last byte incremented;
/// `None` (no bound) if every byte of `p` is 0xFF.
pub open spec fn prefix_end(p: Seq<u8>) -> Option<Seq<u8>>
    decreases p.len(),
{
    if p.len() == 0 {
        None
    } else if p.last() < 255 {
        Some(p.drop_last().push((p.last() + 1) as u8))
    } else {
        prefix_end(p.drop_last())
    }
}

/// A string is not before its prefix.
pub proof fn lemma_prefix_not_lt(p: Seq<u8>, k: Seq<u8>)
    requires
        has_prefix(k, p),
    ensures
        !bytes_lt(k, p),
    decreases p.len(),
{
    if p.len() > 0 {
        assert(k[0] == k.take(p.len() as int)[0]);
        assert(k.drop_first().take(p.len() - 1) =~= p.drop_first());
        lemma_prefix_not_lt(p.drop_first(), k.drop_first());
    }
}

/// Every key that starts with `p` lies in `[p, prefix_end(p))`.
pub proof fn lemma_prefix_range(p: Seq<u8>, k: Seq<u8>)
    requires
        has_prefix(k, p),
    ensures
        key_in(k, p, prefix_end(p)),
    decreases p.len(),
{
    lemma_prefix_not_lt(p, k);
    if p.len() > 0 {
        let n = p.len() - 1;
        let q = p.drop_last();
        assert(k.take(n) =~= q);
        if p.last() < 255 {
            let e = q.push((p.last() + 1) as u8);
            assert(k[n] == p.last());
            assert(k =~= q + k.skip(n));
            assert(e =~= q + seq![(p.last() + 1) as u8]);
            lemma_common_prefix(q, k.skip(n), seq![(p.last() + 1) as u8]);
            assert(k.skip(n)[0] == k[n]);
            assert(bytes_lt(k.skip(n), seq![(p.last() + 1) as u8]));
        } else {
            lemma_prefix_range(q, k);
        }
    }
}

/// The interval cannot admit unrelated keys, even when the prefix ends
/// in a run of 0xff bytes and its exclusive bound is shorter or absent.
pub proof fn lemma_range_prefix(p: Seq<u8>, k: Seq<u8>)
    requires key_in(k, p, prefix_end(p)),
    ensures has_prefix(k, p),
    decreases p.len(),
{
    broadcast use group_bytes_lt;
    if p.len() == 0 {
        assert(k.take(0) =~= p);
        return;
    }
    let q = p.drop_last();
    let n = p.len() - 1;
    assert(p.take(n) =~= q);
    lemma_prefix_range(q, p);
    if p.last() < 255 {
        let e = q.push((p.last() + 1) as u8);
        assert(e.take(n) =~= q);
        lemma_prefix_range(q, e);
        assert(bytes_lt(k, e));
    }
    assert(key_in(k, q, prefix_end(q)));
    lemma_range_prefix(q, k);
    let s = k.skip(n);
    assert(k =~= q + s);
    assert(p =~= q + seq![p.last()]);
    lemma_common_prefix(q, s, seq![p.last()]);
    assert(!bytes_lt(s, seq![p.last()]));
    assert(s.len() > 0);
    if p.last() < 255 {
        let b = (p.last() + 1) as u8;
        assert(q.push(b) =~= q + seq![b]);
        lemma_common_prefix(q, s, seq![b]);
        assert(bytes_lt(s, seq![b]));
        assert(seq![b].drop_first().len() == 0);
        assert(!bytes_lt(s.drop_first(), seq![b].drop_first()));
        assert(s[0] < b);
    }
    assert(s[0] >= p.last());
    assert(s[0] == p.last());
    assert(k[n] == s[0]);
    assert(k.take(p.len() as int) =~= p);
}

/// Decode a primary key from a borrowed secondary entry. Copy only the
/// suffix for byte keys. Word keys need no allocation.
#[inline]
pub fn key_suffix(data: &[u8], start: usize, word: bool) -> (r: Option<Key>)
    ensures
        r is Some <==> start <= data.len() && (!word || data.len() == start + 8),
        r matches Some(k) ==> k@ == data@.skip(start as int) && (k is W <==> word),
{
    if start > data.len() { return None; }
    let rest = vstd::slice::slice_subrange(data, start, data.len());
    if word {
        if rest.len() != 8 { return None; }
        Some(Key::W(be_word(rest)))
    } else {
        let mut bytes = Vec::with_capacity(rest.len());
        bytes.extend_from_slice(rest);
        Some(Key::B(bytes))
    }
}

/// The encoding of a tuple is the encoding of its first `j` components
/// followed by the encoding of the rest.
pub proof fn lemma_enc_key_split(cols: Seq<KeyCol>, vals: Seq<Val>, j: int)
    requires
        cols.len() == vals.len(),
        0 <= j <= cols.len(),
    ensures
        enc_key(cols, vals) == enc_key(cols.take(j), vals.take(j)) + enc_key(
            cols.skip(j),
            vals.skip(j),
        ),
    decreases j,
{
    if j == 0 {
        assert(cols.take(0) =~= Seq::<KeyCol>::empty());
        assert(vals.take(0) =~= Seq::<Val>::empty());
        assert(cols.skip(0) =~= cols);
        assert(vals.skip(0) =~= vals);
        assert(enc_key(cols.take(0), vals.take(0)) =~= Seq::<u8>::empty());
        assert(enc_key(cols, vals) =~= Seq::<u8>::empty() + enc_key(cols, vals));
    } else {
        lemma_enc_key_split(cols.drop_first(), vals.drop_first(), j - 1);
        assert(cols.take(j).drop_first() =~= cols.drop_first().take(j - 1));
        assert(vals.take(j).drop_first() =~= vals.drop_first().take(j - 1));
        assert(cols.drop_first().skip(j - 1) =~= cols.skip(j));
        assert(vals.drop_first().skip(j - 1) =~= vals.skip(j));
        assert(cols.take(j)[0] == cols[0]);
        assert(vals.take(j)[0] == vals[0]);
        assert(enc_key(cols.take(j), vals.take(j)) == enc_val(cols[0], vals[0]) + enc_key(
            cols.drop_first().take(j - 1),
            vals.drop_first().take(j - 1),
        ));
        assert(enc_key(cols, vals) =~= enc_key(cols.take(j), vals.take(j)) + enc_key(
            cols.skip(j),
            vals.skip(j),
        ));
    }
}

impl Clone for KeyDef {
    fn clone(&self) -> Self {
        self.clone_def()
    }
}

} // verus!
