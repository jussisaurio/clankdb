// Used only by ghost code, which rustc builds erase.
#[cfg(verus_keep_ghost)]
use crate::lemmas::*;
use clank_spec::*;
use std::sync::Arc;
use vstd::prelude::*;

mod codec;
pub use codec::*;

verus! {

broadcast use group_bytes_lt;

/// Maximum rows per leaf; leaves produced by `Tree::apply` never exceed it.
pub const LEAF_MAX: usize = 1024;

/// Target rows per leaf when splitting.
pub const LEAF_TARGET: usize = 512;

/// An immutable columnar leaf block: a sorted key vector plus one typed
/// column vector per table column (PAX layout).
pub struct Leaf {
    keys: Keys,
    cols: LeafColumns,
}

/// A leaf owns its columns contiguously, or holds each independently
/// behind an immutable reference. Neither the page codec nor the scan
/// kernels need to distinguish their ownership.
enum LeafColumns {
    Fresh(Vec<Column>),
    Shared(Vec<Arc<Column>>),
}

impl View for LeafColumns {
    type V = Seq<Column>;

    closed spec fn view(&self) -> Seq<Column> {
        match self {
            Self::Fresh(v) => v@,
            Self::Shared(v) => v@.map_values(|c: Arc<Column>| *c),
        }
    }
}

impl LeafColumns {
    #[inline]
    fn len(&self) -> (n: usize)
        ensures n == self@.len(),
    {
        match self {
            Self::Fresh(v) => v.len(),
            Self::Shared(v) => v.len(),
        }
    }

    #[inline]
    fn at(&self, i: usize) -> (c: &Column)
        requires i < self@.len(),
        ensures *c == self@[i as int],
    {
        match self {
            Self::Fresh(v) => &v[i],
            Self::Shared(v) => &*v[i],
        }
    }
}

/// The keys of a leaf. A leaf whose keys are all words (every leaf of a tree
/// keyed by one INTEGER) holds them as `u64`s, which copy, search and drop as
/// a vector of integers does; any other leaf holds their bytes in one buffer.
pub enum Keys {
    W(Vec<u64>),
    B(BKeys),
}

/// Byte keys in one buffer: key `i` is `data[offsets[i]..offsets[i + 1]]`.
/// The layout of a page: one byte buffer and an array of fixed-width ends,
/// with no pointer into another allocation, so a copy is two allocations
/// whatever the number of keys.
pub struct BKeys {
    offsets: Vec<usize>,
    data: Vec<u8>,
}

/// `o` cuts a buffer of `len` bytes: it starts at 0, ends at `len` and never
/// decreases.
pub open spec fn offs_ok(o: Seq<usize>, len: nat) -> bool {
    &&& o.len() >= 1
    &&& o[0] == 0
    &&& o[o.len() - 1] == len
    &&& forall|i: int, j: int| 0 <= i <= j < o.len() ==> #[trigger] o[i] <= #[trigger] o[j]
}

/// The pieces of `d` between consecutive offsets of `o`.
pub open spec fn cuts(o: Seq<usize>, d: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new((o.len() - 1) as nat, |i: int| d.subrange(o[i] as int, o[i + 1] as int))
}

impl View for BKeys {
    type V = Seq<Seq<u8>>;

    closed spec fn view(&self) -> Seq<Seq<u8>> {
        cuts(self.offsets@, self.data@)
    }
}

/// A key borrowed from where it is kept: a word, or its bytes in place.
pub enum KeyRef<'a> {
    W(u64),
    B(&'a [u8]),
}

impl<'a> View for KeyRef<'a> {
    type V = Seq<u8>;

    open spec fn view(&self) -> Seq<u8> {
        match self {
            KeyRef::W(w) => be_bytes(8, *w as nat),
            KeyRef::B(s) => s@,
        }
    }
}

impl<'a> KeyRef<'a> {
    /// `k`, borrowed.
    #[inline]
    pub fn of(k: &'a Key) -> (r: KeyRef<'a>)
        ensures
            r@ == k@,
    {
        match k {
            Key::W(w) => KeyRef::W(*w),
            Key::B(v) => KeyRef::B(v.as_slice()),
        }
    }
}

/// The bytes of words.
pub open spec fn wbytes(v: Seq<u64>) -> Seq<Seq<u8>> {
    v.map_values(|w: u64| be_bytes(8, w as nat))
}

impl View for Keys {
    type V = Seq<Seq<u8>>;

    closed spec fn view(&self) -> Seq<Seq<u8>> {
        match self {
            Keys::W(v) => wbytes(v@),
            Keys::B(b) => b@,
        }
    }
}

/// Strictly increasing on `[lo, hi)`.
pub open spec fn keys_strict_in(k: Seq<Seq<u8>>, lo: int, hi: int) -> bool {
    forall|i: int, j: int| lo <= i < j < hi ==> bytes_lt(#[trigger] k[i], #[trigger] k[j])
}

/// Words strictly increasing on `[lo, hi)`.
spec fn words_strict_in(v: Seq<u64>, lo: int, hi: int) -> bool {
    forall|i: int, j: int| lo <= i < j < hi ==> (#[trigger] v[i]) < (#[trigger] v[j])
}

/// Words compare as their keys do.
proof fn lemma_words_strict(v: Seq<u64>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= v.len(),
        keys_strict_in(wbytes(v), lo, hi),
    ensures
        words_strict_in(v, lo, hi),
{
    assert forall|i: int, j: int| lo <= i < j < hi implies (#[trigger] v[i]) < (#[trigger] v[j]) by {
        assert(wbytes(v)[i] == be_bytes(8, v[i] as nat));
        assert(wbytes(v)[j] == be_bytes(8, v[j] as nat));
        lemma_word_order(v[i], v[j]);
    }
}

/// First index in `[lo, hi)` whose word is not below `y` (or `hi`).
#[inline]
fn words_lower(v: &[u64], lo: usize, hi: usize, y: u64) -> (r: usize)
    requires
        lo <= hi <= v@.len(),
        words_strict_in(v@, lo as int, hi as int),
    ensures
        lo <= r <= hi,
        forall|i: int| lo <= i < r ==> #[trigger] v@[i] < y,
        forall|i: int| r <= i < hi ==> !(#[trigger] v@[i] < y),
{
    let mut a = lo;
    let mut b = hi;
    while a < b
        invariant
            lo <= a <= b <= hi <= v@.len(),
            words_strict_in(v@, lo as int, hi as int),
            forall|i: int| lo <= i < a ==> #[trigger] v@[i] < y,
            forall|i: int| b <= i < hi ==> !(#[trigger] v@[i] < y),
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if v[m] < y {
            assert forall|i: int| lo <= i < m + 1 implies #[trigger] v@[i] < y by {
                if i < m {
                    assert(v@[i] < v@[m as int]);
                }
            }
            a = m + 1;
        } else {
            assert forall|i: int| m <= i < hi implies !(#[trigger] v@[i] < y) by {
                if i > m {
                    assert(v@[m as int] < v@[i]);
                }
            }
            b = m;
        }
    }
    a
}

/// First index in `[lo, hi)` whose word is above `y` (or `hi`).
#[inline]
fn words_upper(v: &[u64], lo: usize, hi: usize, y: u64) -> (r: usize)
    requires
        lo <= hi <= v@.len(),
        words_strict_in(v@, lo as int, hi as int),
    ensures
        lo <= r <= hi,
        forall|i: int| lo <= i < r ==> !(y < #[trigger] v@[i]),
        forall|i: int| r <= i < hi ==> y < #[trigger] v@[i],
{
    let mut a = lo;
    let mut b = hi;
    while a < b
        invariant
            lo <= a <= b <= hi <= v@.len(),
            words_strict_in(v@, lo as int, hi as int),
            forall|i: int| lo <= i < a ==> !(y < #[trigger] v@[i]),
            forall|i: int| b <= i < hi ==> y < #[trigger] v@[i],
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if v[m] <= y {
            assert forall|i: int| lo <= i < m + 1 implies !(y < #[trigger] v@[i]) by {
                if i < m {
                    assert(v@[i] < v@[m as int]);
                }
            }
            a = m + 1;
        } else {
            assert forall|i: int| m <= i < hi implies y < #[trigger] v@[i] by {
                if i > m {
                    assert(v@[m as int] < v@[i]);
                }
            }
            b = m;
        }
    }
    a
}

/// Append `k` to the buffer that `offsets` cuts.
#[inline(always)]
fn push_key(offsets: &mut Vec<usize>, data: &mut Vec<u8>, k: &[u8])
    requires
        offs_ok(old(offsets)@, old(data)@.len()),
    ensures
        offs_ok(final(offsets)@, final(data)@.len()),
        cuts(final(offsets)@, final(data)@) == cuts(old(offsets)@, old(data)@).push(k@),
{
    let ghost od = data@;
    let ghost oo = offsets@;
    let ghost n = oo.len() - 1;
    data.extend_from_slice(k);
    assert(data@ =~= od + k@);
    offsets.push(data.len());
    proof {
        assert forall|i: int, j: int|
            0 <= i <= j < offsets@.len() implies #[trigger] offsets@[i] <= #[trigger] offsets@[j] by {
            if j == n + 1 {
                if i < n + 1 {
                    assert(oo[i] <= oo[n]);
                }
            } else {
                assert(oo[i] <= oo[j]);
            }
        }
        let c = cuts(offsets@, data@);
        let c0 = cuts(oo, od);
        assert forall|i: int| 0 <= i < n implies #[trigger] c[i] == c0[i] by {
            assert(oo[i] <= oo[i + 1]);
            assert(oo[i + 1] <= oo[n]);
            assert(data@.subrange(oo[i] as int, oo[i + 1] as int) =~= od.subrange(
                oo[i] as int,
                oo[i + 1] as int,
            ));
        }
        assert(c[n] =~= k@);
        assert(c =~= c0.push(k@));
    }
}

/// Append the ends `so[s + 1..e + 1]` of a run of `so` whose bytes were
/// copied to `base`, each moved by `base - so[s]`: one copy of the ends and,
/// if the run moved, one pass that adds the same amount to each.
#[inline(always)]
fn push_ends(offsets: &mut Vec<usize>, so: &[usize], s: usize, e: usize, base: usize)
    requires
        s <= e < so@.len(),
        forall|k: int| s <= k <= e ==> so@[s as int] <= #[trigger] so@[k] && so@[k] <= so@[e as int],
        base + (so@[e as int] - so@[s as int]) <= usize::MAX,
    ensures
        final(offsets)@.len() == old(offsets)@.len() + (e - s),
        forall|i: int| 0 <= i < old(offsets)@.len() ==> #[trigger] final(offsets)@[i] == old(offsets)@[i],
        forall|k: int|
            0 <= k < e - s ==> #[trigger] final(offsets)@[old(offsets)@.len() + k] == base + (so@[s + k + 1]
                - so@[s as int]),
{
    let ghost oo = offsets@;
    let n0 = offsets.len();
    let ds = so[s];
    offsets.extend_from_slice(&so[s + 1..e + 1]);
    assert(forall|k: int| 0 <= k < e - s ==> #[trigger] offsets@[n0 + k] == so@[s + k + 1]);
    if base != ds {
        let len = offsets.len();
        let mut i = n0;
        while i < len
            invariant
                n0 <= i <= len,
                len == offsets@.len(),
                len == n0 + (e - s),
                n0 == oo.len(),
                ds == so@[s as int],
                s <= e < so@.len(),
                forall|k: int| s <= k <= e ==> so@[s as int] <= #[trigger] so@[k] && so@[k] <= so@[e as int],
                base + (so@[e as int] - so@[s as int]) <= usize::MAX,
                forall|j: int| 0 <= j < n0 ==> #[trigger] offsets@[j] == oo[j],
                forall|k: int| 0 <= k < i - n0 ==> #[trigger] offsets@[n0 + k] == base + (so@[s + k + 1] - ds),
                forall|k: int| i - n0 <= k < e - s ==> #[trigger] offsets@[n0 + k] == so@[s + k + 1],
            decreases len - i,
        {
            let v = offsets[i];
            proof {
                let k = i - n0;
                assert(offsets@[n0 + k] == so@[s + k + 1]);
                assert(so@[s as int] <= so@[s + k + 1]);
                assert(so@[s + k + 1] <= so@[e as int]);
            }
            offsets.set(i, base + (v - ds));
            proof {
                let k = i - n0;
                assert(offsets@[n0 + k] == base + (so@[s + k + 1] - ds));
            }
            i += 1;
        }
    }
}

/// Append keys `[s, e)` of `src` to the buffer that `offsets` cuts: one copy
/// of their bytes and the offsets rebased.
#[inline(always)]
fn bkeys_push_run(offsets: &mut Vec<usize>, data: &mut Vec<u8>, src: &BKeys, s: usize, e: usize)
    requires
        offs_ok(old(offsets)@, old(data)@.len()),
        s <= e <= src@.len(),
    ensures
        offs_ok(final(offsets)@, final(data)@.len()),
        cuts(final(offsets)@, final(data)@) == cuts(old(offsets)@, old(data)@) + src@.subrange(
            s as int,
            e as int,
        ),
{
    proof {
        use_type_invariant(src);
    }
    let so = &src.offsets;
    let sd = &src.data;
    let ghost n = offsets@.len() - 1;
    let ghost od = data@;
    let ghost oo = offsets@;
    let base = data.len();
    let ds = so[s];
    let de = so[e];
    assert(so@[s as int] <= so@[e as int]);
    assert(so@[e as int] <= so@[so@.len() - 1]);
    data.extend_from_slice(&sd.as_slice()[ds..de]);
    assert(data@ =~= od + sd@.subrange(ds as int, de as int));
    // Exec copy of the length: bounds `base + (de - ds)` by usize::MAX.
    let _total = data.len();
    assert forall|k: int| s <= k <= e implies so@[s as int] <= #[trigger] so@[k] && so@[k] <= so@[e as int] by {}
    push_ends(offsets, so.as_slice(), s, e, base);
    proof {
        let m = e - s;
        assert forall|k: int| 0 <= k <= m implies #[trigger] offsets@[n + k] == base + (so@[s + k] - ds) by {
            if k > 0 {
                assert(offsets@[(n + 1) + (k - 1)] == base + (so@[s + (k - 1) + 1] - ds));
            } else {
                assert(offsets@[n] == oo[n]);
            }
        }
        assert forall|i: int, j: int|
            0 <= i <= j < offsets@.len() implies #[trigger] offsets@[i] <= #[trigger] offsets@[j] by {
            if j <= n {
                assert(oo[i] <= oo[j]);
            } else if i <= n {
                assert(oo[i] <= oo[n]);
                assert(offsets@[n + (j - n)] == base + (so@[s + (j - n)] - ds));
                assert(so@[s as int] <= so@[s + (j - n)]);
            } else {
                assert(offsets@[n + (i - n)] == base + (so@[s + (i - n)] - ds));
                assert(offsets@[n + (j - n)] == base + (so@[s + (j - n)] - ds));
                assert(so@[s + (i - n)] <= so@[s + (j - n)]);
            }
        }
        assert(offsets@[n + m] == base + (so@[s + m] - ds));
        let c = cuts(offsets@, data@);
        let c0 = cuts(oo, od);
        let want = c0 + src@.subrange(s as int, e as int);
        assert forall|i: int| 0 <= i < n implies #[trigger] c[i] == c0[i] by {
            assert(oo[i] <= oo[i + 1]);
            assert(oo[i + 1] <= oo[n]);
            assert(data@.subrange(oo[i] as int, oo[i + 1] as int) =~= od.subrange(
                oo[i] as int,
                oo[i + 1] as int,
            ));
        }
        assert forall|k: int| 0 <= k < m implies #[trigger] c[n + k] == src@[s + k] by {
            assert(offsets@[n + k] == base + (so@[s + k] - ds));
            assert(offsets@[n + (k + 1)] == base + (so@[s + (k + 1)] - ds));
            assert(so@[s as int] <= so@[s + k]);
            assert(so@[s + k] <= so@[s + k + 1]);
            assert(so@[s + k + 1] <= so@[e as int]);
            let a = so@[s + k] as int;
            let b = so@[s + k + 1] as int;
            assert(data@.subrange(base + (a - ds), base + (b - ds)) =~= sd@.subrange(a, b));
        }
        assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] == want[i] by {
            if i >= n {
                assert(c[n + (i - n)] == src@[s + (i - n)]);
            }
        }
        assert(c =~= want);
    }
}

/// A new vector of the bytes of `s`.
#[inline]
fn bytes_vec(s: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == s@,
{
    let mut r: Vec<u8> = Vec::with_capacity(s.len());
    r.extend_from_slice(s);
    assert(r@ =~= s@);
    r
}

impl BKeys {
    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        offs_ok(self.offsets@, self.data@.len())
    }

    /// No keys, with room for `n` keys of `nb` bytes in all.
    pub fn with_capacity(n: usize, nb: usize) -> (r: BKeys)
        ensures
            r@ == Seq::<Seq<u8>>::empty(),
    {
        let mut offsets: Vec<usize> = Vec::with_capacity(n.saturating_add(1));
        offsets.push(0);
        let data: Vec<u8> = Vec::with_capacity(nb);
        let r = BKeys { offsets, data };
        assert(r@ =~= Seq::<Seq<u8>>::empty());
        r
    }

    #[inline]
    pub fn len(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.offsets.len() - 1
    }

    /// The bytes of key `i`.
    #[inline]
    pub fn at(&self, i: usize) -> (r: &[u8])
        requires
            i < self@.len(),
        ensures
            r@ == self@[i as int],
    {
        proof {
            use_type_invariant(self);
            assert(i + 1 < self.offsets.len());
        }
        let a = self.offsets[i];
        let b = self.offsets[i + 1];
        assert(self.offsets@[i as int] <= self.offsets@[i + 1]);
        assert(self.offsets@[i + 1] <= self.offsets@[self.offsets@.len() - 1]);
        &self.data.as_slice()[a..b]
    }

    /// The number of bytes of keys `[s, e)`.
    #[inline]
    fn span(&self, s: usize, e: usize) -> (r: usize)
        requires
            s <= e <= self@.len(),
        ensures
            r == self.offsets@[e as int] - self.offsets@[s as int],
    {
        proof {
            use_type_invariant(self);
        }
        assert(self.offsets@[s as int] <= self.offsets@[e as int]);
        self.offsets[e] - self.offsets[s]
    }

    /// These keys and then `k`.
    pub fn pushed(self, k: &[u8]) -> (r: BKeys)
        ensures
            r@ == self@.push(k@),
    {
        proof {
            use_type_invariant(&self);
        }
        let mut offsets = self.offsets;
        let mut data = self.data;
        push_key(&mut offsets, &mut data, k);
        BKeys { offsets, data }
    }

    /// First index in `[lo, hi)` whose key is not before `k` (or `hi`).
    pub fn lower(&self, lo: usize, hi: usize, k: &[u8]) -> (r: usize)
        requires
            lo <= hi <= self@.len(),
            keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> bytes_lt(#[trigger] self@[i], k@),
            forall|i: int| r <= i < hi ==> !bytes_lt(#[trigger] self@[i], k@),
    {
        let mut a = lo;
        let mut b = hi;
        while a < b
            invariant
                lo <= a <= b <= hi <= self@.len(),
                keys_strict_in(self@, lo as int, hi as int),
                forall|i: int| lo <= i < a ==> bytes_lt(#[trigger] self@[i], k@),
                forall|i: int| b <= i < hi ==> !bytes_lt(#[trigger] self@[i], k@),
            decreases b - a,
        {
            let m = a + (b - a) / 2;
            if bytes_less(self.at(m), k) {
                assert forall|i: int| lo <= i < m + 1 implies bytes_lt(#[trigger] self@[i], k@) by {
                    if i < m {
                        assert(bytes_lt(self@[i], self@[m as int]));
                    }
                }
                a = m + 1;
            } else {
                assert forall|i: int| m <= i < hi implies !bytes_lt(#[trigger] self@[i], k@) by {
                    if i > m {
                        assert(bytes_lt(self@[m as int], self@[i]));
                    }
                }
                b = m;
            }
        }
        a
    }

    /// First index in `[lo, hi)` whose key is after `k` (or `hi`).
    pub fn upper(&self, lo: usize, hi: usize, k: &[u8]) -> (r: usize)
        requires
            lo <= hi <= self@.len(),
            keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> !bytes_lt(k@, #[trigger] self@[i]),
            forall|i: int| r <= i < hi ==> bytes_lt(k@, #[trigger] self@[i]),
    {
        let mut a = lo;
        let mut b = hi;
        while a < b
            invariant
                lo <= a <= b <= hi <= self@.len(),
                keys_strict_in(self@, lo as int, hi as int),
                forall|i: int| lo <= i < a ==> !bytes_lt(k@, #[trigger] self@[i]),
                forall|i: int| b <= i < hi ==> bytes_lt(k@, #[trigger] self@[i]),
            decreases b - a,
        {
            let m = a + (b - a) / 2;
            if !bytes_less(k, self.at(m)) {
                assert forall|i: int| lo <= i < m + 1 implies !bytes_lt(k@, #[trigger] self@[i]) by {
                    if i < m {
                        assert(bytes_lt(self@[i], self@[m as int]));
                    }
                }
                a = m + 1;
            } else {
                assert forall|i: int| m <= i < hi implies bytes_lt(k@, #[trigger] self@[i]) by {
                    if i > m {
                        assert(bytes_lt(self@[m as int], self@[i]));
                    }
                }
                b = m;
            }
        }
        a
    }
}

/// The words of `v` as byte keys (off the fast path: a leaf of words that
/// takes a key of bytes).
#[inline(never)]
fn words_bkeys(v: &[u64]) -> (r: BKeys)
    ensures
        r@ == wbytes(v@),
{
    let n = v.len();
    let mut b = BKeys::with_capacity(n, 0);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == v@.len(),
            b@ == wbytes(v@).take(i as int),
        decreases n - i,
    {
        let kb = Key::W(v[i]).to_bytes();
        b = b.pushed(kb.as_slice());
        assert(wbytes(v@).take(i + 1) =~= wbytes(v@).take(i as int).push(be_bytes(8, v@[i as int] as nat)));
        i += 1;
    }
    assert(wbytes(v@).take(n as int) =~= wbytes(v@));
    b
}

impl Keys {
    /// No keys, with room for `n` words.
    pub fn with_capacity(n: usize) -> (r: Keys)
        ensures
            r@ == Seq::<Seq<u8>>::empty(),
    {
        let r = Keys::W(Vec::with_capacity(n));
        proof {
            assert(r@ =~= Seq::<Seq<u8>>::empty());
        }
        r
    }

    /// No keys, with room for `n` keys: words when `w`, else `nb` bytes in
    /// all.
    pub fn with_room(n: usize, w: bool, nb: usize) -> (r: Keys)
        ensures
            r@ == Seq::<Seq<u8>>::empty(),
    {
        if w {
            Keys::with_capacity(n)
        } else {
            Keys::B(BKeys::with_capacity(n, nb))
        }
    }

    /// These keys and then `k`: words while every key is one.
    pub fn pushed(self, k: &Key) -> (r: Keys)
        ensures
            r@ == self@.push(k@),
    {
        self.pushed_ref(KeyRef::of(k))
    }

    /// These keys and then `k`: words while every key is one.
    pub fn pushed_ref(self, k: KeyRef) -> (r: Keys)
        ensures
            r@ == self@.push(k@),
    {
        let ghost s = self@;
        match self {
            Keys::W(mut v) => {
                assert(s == wbytes(v@));
                match k {
                    KeyRef::W(w) => {
                        v.push(w);
                        let r = Keys::W(v);
                        proof {
                            assert(r@ =~= s.push(k@));
                        }
                        r
                    },
                    KeyRef::B(kb) => Keys::B(words_bkeys(v.as_slice()).pushed(kb)),
                }
            },
            Keys::B(b) => match k {
                KeyRef::B(kb) => Keys::B(b.pushed(kb)),
                KeyRef::W(w) => {
                    let kb = Key::W(w).to_bytes();
                    Keys::B(b.pushed(kb.as_slice()))
                },
            },
        }
    }

    /// Key `i`, borrowed.
    #[inline]
    pub fn at_ref(&self, i: usize) -> (r: KeyRef<'_>)
        requires
            i < self@.len(),
        ensures
            r@ == self@[i as int],
    {
        match self {
            Keys::W(v) => KeyRef::W(v[i]),
            Keys::B(b) => KeyRef::B(b.at(i)),
        }
    }

    /// `k` is before key `i`.
    #[inline]
    pub fn before_at(&self, k: &Key, i: usize) -> (r: bool)
        requires
            i < self@.len(),
        ensures
            r == bytes_lt(k@, self@[i as int]),
    {
        match (self, k) {
            (Keys::W(v), Key::W(x)) => {
                proof {
                    lemma_word_order(*x, v@[i as int]);
                }
                *x < v[i]
            },
            (Keys::B(b), Key::B(kb)) => bytes_less(kb.as_slice(), b.at(i)),
            (Keys::W(v), _) => key_less(k, &Key::W(v[i])),
            (Keys::B(b), Key::W(_)) => {
                let kb = k.to_bytes();
                bytes_less(kb.as_slice(), b.at(i))
            },
        }
    }

    #[inline]
    pub fn len(&self) -> (n: usize)
        ensures
            n == self@.len(),
    {
        match self {
            Keys::W(v) => v.len(),
            Keys::B(b) => b.len(),
        }
    }

    /// Key `i`.
    #[inline]
    pub fn get(&self, i: usize) -> (k: Key)
        requires
            i < self@.len(),
        ensures
            k@ == self@[i as int],
            k is W ==> forall|j: int| 0 <= j < self@.len() ==> (#[trigger] self@[j]).len() == 8,
    {
        match self {
            Keys::W(v) => {
                proof {
                    assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).len() == 8 by {
                        assert(self@[j] == be_bytes(8, v@[j] as nat));
                        lemma_be_len(8, v@[j] as nat);
                    }
                }
                Key::W(v[i])
            },
            Keys::B(b) => Key::B(bytes_vec(b.at(i))),
        }
    }

    spec fn key_payload(&self, s: usize, e: usize) -> usize {
        match self {
            Keys::W(_) => ((e - s) as usize).saturating_mul(8),
            Keys::B(b) => (b.offsets@[e as int] - b.offsets@[s as int]) as usize,
        }
    }

    /// The number of bytes of keys `[s, e)`, at most `usize::MAX`.
    #[inline]
    fn span(&self, s: usize, e: usize) -> (r: usize)
        requires
            s <= e <= self@.len(),
        ensures
            r == self.key_payload(s, e),
    {
        match self {
            Keys::W(_) => (e - s).saturating_mul(8),
            Keys::B(b) => b.span(s, e),
        }
    }

    /// Key `i` has the bytes of `k`.
    #[inline]
    pub fn same_at(&self, i: usize, k: &Key) -> (r: bool)
        requires
            i < self@.len(),
        ensures
            r == (self@[i as int] == k@),
    {
        match (self, k) {
            (Keys::B(b), Key::B(kb)) => bytes_same(b.at(i), kb.as_slice()),
            (Keys::W(v), _) => key_same(&Key::W(v[i]), k),
            (Keys::B(b), Key::W(_)) => {
                let kb = k.to_bytes();
                bytes_same(b.at(i), kb.as_slice())
            },
        }
    }

    /// First index in `[lo, hi)` whose key is not before `k` (or `hi`): a
    /// binary search over words or bytes in place when the shapes agree.
    #[inline]
    pub fn lower_bound(&self, lo: usize, hi: usize, k: &Key) -> (r: usize)
        requires
            lo <= hi <= self@.len(),
            keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> bytes_lt(#[trigger] self@[i], k@),
            forall|i: int| r <= i < hi ==> !bytes_lt(#[trigger] self@[i], k@),
    {
        match (self, k) {
            (Keys::W(v), Key::W(y)) => {
                proof {
                    lemma_words_strict(v@, lo as int, hi as int);
                }
                let r = words_lower(v.as_slice(), lo, hi, *y);
                proof {
                    assert forall|i: int| lo <= i < hi implies bytes_lt(#[trigger] self@[i], k@) == (v@[i]
                        < *y) by {
                        assert(self@[i] == be_bytes(8, v@[i] as nat));
                        lemma_word_order(v@[i], *y);
                    }
                }
                r
            },
            (Keys::B(b), Key::B(kb)) => b.lower(lo, hi, kb.as_slice()),
            _ => self.lower_bound_any(lo, hi, k),
        }
    }

    /// [`Keys::lower_bound`] when the shapes differ.
    #[inline(never)]
    fn lower_bound_any(&self, lo: usize, hi: usize, k: &Key) -> (r: usize)
        requires
            lo <= hi <= self@.len(),
            keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> bytes_lt(#[trigger] self@[i], k@),
            forall|i: int| r <= i < hi ==> !bytes_lt(#[trigger] self@[i], k@),
    {
        match self {
            Keys::W(v) => {
                let mut a = lo;
                let mut b = hi;
                while a < b
                    invariant
                        lo <= a <= b <= hi <= self@.len(),
                        self@ == wbytes(v@),
                        keys_strict_in(self@, lo as int, hi as int),
                        forall|i: int| lo <= i < a ==> bytes_lt(#[trigger] self@[i], k@),
                        forall|i: int| b <= i < hi ==> !bytes_lt(#[trigger] self@[i], k@),
                    decreases b - a,
                {
                    let m = a + (b - a) / 2;
                    if key_less(&Key::W(v[m]), k) {
                        assert forall|i: int| lo <= i < m + 1 implies bytes_lt(#[trigger] self@[i], k@) by {
                            if i < m {
                                assert(bytes_lt(self@[i], self@[m as int]));
                            }
                        }
                        a = m + 1;
                    } else {
                        assert forall|i: int| m <= i < hi implies !bytes_lt(#[trigger] self@[i], k@) by {
                            if i > m {
                                assert(bytes_lt(self@[m as int], self@[i]));
                            }
                        }
                        b = m;
                    }
                }
                a
            },
            Keys::B(b) => {
                let kb = k.to_bytes();
                b.lower(lo, hi, kb.as_slice())
            },
        }
    }

    /// First index in `[lo, hi)` whose key is after `k` (or `hi`): a binary
    /// search over words or bytes in place when the shapes agree.
    #[inline]
    pub fn upper_bound(&self, lo: usize, hi: usize, k: &Key) -> (r: usize)
        requires
            lo <= hi <= self@.len(),
            keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> !bytes_lt(k@, #[trigger] self@[i]),
            forall|i: int| r <= i < hi ==> bytes_lt(k@, #[trigger] self@[i]),
    {
        match (self, k) {
            (Keys::W(v), Key::W(y)) => {
                proof {
                    lemma_words_strict(v@, lo as int, hi as int);
                }
                let r = words_upper(v.as_slice(), lo, hi, *y);
                proof {
                    assert forall|i: int| lo <= i < hi implies bytes_lt(k@, #[trigger] self@[i]) == (*y
                        < v@[i]) by {
                        assert(self@[i] == be_bytes(8, v@[i] as nat));
                        lemma_word_order(*y, v@[i]);
                    }
                }
                r
            },
            (Keys::B(b), Key::B(kb)) => b.upper(lo, hi, kb.as_slice()),
            _ => self.upper_bound_any(lo, hi, k),
        }
    }

    /// [`Keys::upper_bound`] when the shapes differ.
    #[inline(never)]
    fn upper_bound_any(&self, lo: usize, hi: usize, k: &Key) -> (r: usize)
        requires
            lo <= hi <= self@.len(),
            keys_strict_in(self@, lo as int, hi as int),
        ensures
            lo <= r <= hi,
            forall|i: int| lo <= i < r ==> !bytes_lt(k@, #[trigger] self@[i]),
            forall|i: int| r <= i < hi ==> bytes_lt(k@, #[trigger] self@[i]),
    {
        match self {
            Keys::W(v) => {
                let mut a = lo;
                let mut b = hi;
                while a < b
                    invariant
                        lo <= a <= b <= hi <= self@.len(),
                        self@ == wbytes(v@),
                        keys_strict_in(self@, lo as int, hi as int),
                        forall|i: int| lo <= i < a ==> !bytes_lt(k@, #[trigger] self@[i]),
                        forall|i: int| b <= i < hi ==> bytes_lt(k@, #[trigger] self@[i]),
                    decreases b - a,
                {
                    let m = a + (b - a) / 2;
                    if !key_less(k, &Key::W(v[m])) {
                        assert forall|i: int| lo <= i < m + 1 implies !bytes_lt(k@, #[trigger] self@[i]) by {
                            if i < m {
                                assert(bytes_lt(self@[i], self@[m as int]));
                            }
                        }
                        a = m + 1;
                    } else {
                        assert forall|i: int| m <= i < hi implies bytes_lt(k@, #[trigger] self@[i]) by {
                            if i > m {
                                assert(bytes_lt(self@[m as int], self@[i]));
                            }
                        }
                        b = m;
                    }
                }
                a
            },
            Keys::B(b) => {
                let kb = k.to_bytes();
                b.upper(lo, hi, kb.as_slice())
            },
        }
    }
}

/// The keys of `src`, as words if they all are.
fn keys_from(src: &[Key]) -> (k: Keys)
    ensures
        k@.len() == src@.len(),
        forall|i: int| 0 <= i < src@.len() ==> #[trigger] k@[i] == src@[i]@,
{
    let n = src.len();
    let mut k = Keys::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == src@.len(),
            k@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] k@[j] == src@[j]@,
        decreases n - i,
    {
        k = k.pushed(&src[i]);
        i += 1;
    }
    k
}

/// Strictly increasing key vector (in the byte order of the keys).
pub open spec fn keys_strict(k: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < k.len() ==> bytes_lt(#[trigger] k[i], #[trigger] k[j])
}

/// Row `i` of a set of column vectors.
pub open spec fn row_at(cols: Seq<Column>, i: int) -> Seq<Val> {
    Seq::new(cols.len(), |c: int| cols[c].val(i))
}

/// The rows described by a key vector and column vectors.
pub open spec fn raw_entries(keys: Seq<Seq<u8>>, cols: Seq<Column>) -> Seq<Entry> {
    Seq::new(keys.len(), |i: int| (keys[i], row_at(cols, i)))
}

/// Every column is well formed and has one value per key.
pub open spec fn cols_ok(cols: Seq<Column>, n: nat) -> bool {
    forall|c: int|
        #![trigger cols[c]]
        0 <= c < cols.len() ==> cols[c].wf() && cols[c].spec_len() == n
}

impl Leaf {
    spec fn payload_through(&self, s: usize, e: usize, c: nat) -> usize
        decreases c,
    {
        if c == 0 {
            self.keys.key_payload(s, e).saturating_add(
                ((e - s) as usize).saturating_mul((self.cols@.len() as usize).saturating_mul(9)))
        } else {
            let prev = self.payload_through(s, e, (c - 1) as nat);
            match self.cols@[c - 1] {
                Column::Int { .. } => prev,
                Column::Text { offsets, .. } => prev.saturating_add(
                    (offsets@[e as int] - offsets@[s as int]) as usize),
            }
        }
    }

    pub closed spec fn range_payload(&self, s: usize, e: usize) -> usize {
        self.payload_through(s, e, self.cols@.len())
    }

    /// Payload of a range, independent of the number of rows visited.
    /// Each column uses a validity byte and either a word or an offset.
    pub(crate) fn payload(&self, s: usize, e: usize) -> (r: usize)
        requires s <= e <= self.entries().len(),
        ensures r == self.range_payload(s, e),
    {
        proof { use_type_invariant(self); }
        let mut bytes = self.keys.span(s, e).saturating_add(
            (e - s).saturating_mul(self.cols.len().saturating_mul(9)));
        let mut c = 0;
        while c < self.cols.len()
            invariant c <= self.cols@.len(), self.inv(), s <= e <= self.keys@.len(),
                bytes == self.payload_through(s, e, c as nat),
            decreases self.cols@.len() - c,
        {
            assert(self.cols@[c as int].wf());
            assert(self.payload_through(s, e, (c + 1) as nat) == match self.cols@[c as int] {
                Column::Int { .. } => bytes,
                Column::Text { offsets, .. } => bytes.saturating_add((offsets@[e as int] - offsets@[s as int]) as usize),
            });
            if let Column::Text { offsets, .. } = self.cols.at(c) {
                assert(offsets@[s as int] <= offsets@[e as int]);
                bytes = bytes.saturating_add(offsets[e] - offsets[s]);
            }
            c += 1;
        }
        bytes
    }

    /// The column types of this leaf.
    pub closed spec fn schema(&self) -> Seq<ColType> {
        self.cols@.map_values(|c: Column| c.ty())
    }

    /// The rows of this leaf in key order.
    ///
    /// (Guarded by key order so that `lemma_wf` holds without appealing to
    /// the type invariant; under the invariant the guard is always true.)
    pub closed spec fn entries(&self) -> Seq<Entry> {
        if keys_strict(self.keys@) {
            raw_entries(self.keys@, self.cols@)
        } else {
            Seq::empty()
        }
    }

    pub closed spec fn inv(&self) -> bool {
        &&& cols_ok(self.cols@, self.keys@.len())
        &&& keys_strict(self.keys@)
    }

    #[verifier::type_invariant]
    spec fn type_inv(&self) -> bool {
        self.inv()
    }

    /// Leaves are sorted and every row conforms to the schema.
    pub proof fn lemma_wf(&self)
        ensures
            keys_sorted(self.entries()),
            entries_fit(self.entries(), self.schema()),
    {
        if keys_strict(self.keys@) {
            let e = raw_entries(self.keys@, self.cols@);
            assert forall|i: int, j: int| 0 <= i < j < e.len() implies bytes_lt(
                (#[trigger] e[i]).0,
                (#[trigger] e[j]).0,
            ) by {
                assert(bytes_lt(self.keys@[i], self.keys@[j]));
            }
            assert forall|i: int| 0 <= i < e.len() implies #[trigger] row_fits(
                e[i].1,
                self.schema(),
            ) by {
                let r = e[i].1;
                assert(r == row_at(self.cols@, i));
                assert forall|c: int| 0 <= c < r.len() implies #[trigger] val_fits(
                    r[c],
                    self.schema()[c],
                ) by {
                    assert(r[c] == self.cols@[c].val(i));
                    assert(self.schema()[c] == self.cols@[c].ty());
                    match self.cols@[c] {
                        Column::Int { .. } => {},
                        Column::Text { .. } => {},
                    }
                }
            }
        }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.entries().len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.keys.len()
    }

    pub fn ncols(&self) -> (n: usize)
        ensures
            n == self.schema().len(),
    {
        self.cols.len()
    }

    pub fn key(&self, i: usize) -> (k: Key)
        requires
            i < self.entries().len(),
        ensures
            k@ == self.entries()[i as int].0,
            k is W ==> forall|j: int| 0 <= j < self.entries().len() ==> (#[trigger] self.entries()[j]).0.len() == 8,
    {
        proof {
            use_type_invariant(self);
        }
        self.keys.get(i)
    }

    /// Resolve a candidate from an exact secondary interval. The caller
    /// provides the byte length of that interval's encoded lower bound.
    /// No assumption on row index, prefix length or storage variant.
    pub fn primary_suffix(&self, i: usize, start: usize, word: bool) -> (r: Option<Key>)
        ensures
            r is Some <==> i < self.entries().len() && start <= self.entries()[i as int].0.len()
                && (!word || self.entries()[i as int].0.len() == start + 8),
            r matches Some(k) ==> k@ == self.entries()[i as int].0.skip(start as int)
                && (k is W <==> word),
            r matches Some(k) ==> forall|d: KeyDefV, probe: Seq<Val>, pk: Seq<u8>, row: Seq<Val>|
                (#[trigger] row_key(d, probe) matches Some(p)
                    && p.len() == start
                    && key_in(self.entries()[i as int].0, p, prefix_end(p))
                    && #[trigger] index_key(d, pk, row) == Some(self.entries()[i as int].0))
                ==> k@ == pk,
    {
        if i >= self.len() { return None; }
        let b = self.keys().at_ref(i);
        let out = match b {
            KeyRef::B(data) => key_suffix(data, start, word),
            KeyRef::W(w) => key_suffix(Key::W(w).to_bytes().as_slice(), start, word),
        };
        proof {
            let bytes = self.entries()[i as int].0;
            if let Some(k) = &out {
                assert forall|d: KeyDefV, probe: Seq<Val>, pk: Seq<u8>, row: Seq<Val>|
                    (#[trigger] row_key(d, probe) matches Some(p)
                        && p.len() == start
                        && key_in(bytes, p, prefix_end(p))
                        && #[trigger] index_key(d, pk, row) == Some(bytes))
                    implies k@ == pk by {
                    lemma_index_suffix(d, probe, row_key(d, probe)->Some_0, pk, row, bytes);
                }
            }
        }
        out
    }

    /// The first and the last key, if the leaf has rows.
    pub fn ends(&self) -> (r: Option<(Key, Key)>)
        ensures
            r is Some <==> self.entries().len() > 0,
            r matches Some((a, b)) ==> a@ == self.entries()[0].0 && b@ == self.entries().last().0,
            r matches Some((Key::W(_), _)) ==> forall|j: int| 0 <= j < self.entries().len()
                ==> (#[trigger] self.entries()[j]).0.len() == 8,
    {
        proof {
            use_type_invariant(self);
        }
        let n = self.keys.len();
        if n == 0 {
            None
        } else {
            Some((self.key(0), self.key(n - 1)))
        }
    }

    /// The key vector (for vectorized range location).
    pub fn keys(&self) -> (r: &Keys)
        ensures
            r@.len() == self.entries().len(),
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == self.entries()[i].0,
            keys_strict(r@),
    {
        proof {
            use_type_invariant(self);
        }
        &self.keys
    }

    /// Checked access for callers outside the verified scan kernels.
    pub fn get_column(&self, c: usize) -> (r: Option<&Column>)
        ensures
            r is Some <==> c < self.schema().len(),
            r matches Some(col) ==> col.wf() && col.ty() == self.schema()[c as int]
                && col.spec_len() == self.entries().len()
                && forall|i: int| 0 <= i < self.entries().len() ==>
                    #[trigger] col.val(i) == self.entries()[i].1[c as int],
    {
        if c < self.ncols() { Some(self.column(c)) } else { None }
    }

    /// Raw access to column `c`, for vectorized kernels.
    pub fn column(&self, c: usize) -> (r: &Column)
        requires
            c < self.schema().len(),
        ensures
            r.wf(),
            r.ty() == self.schema()[c as int],
            r.spec_len() == self.entries().len(),
            forall|i: int|
                0 <= i < self.entries().len() ==> #[trigger] r.val(i) == self.entries()[i].1[c as int],
    {
        proof {
            use_type_invariant(self);
        }
        self.cols.at(c)
    }

    /// Materialize row `i`; `Err` if the row cannot be allocated.
    pub fn row(&self, i: usize) -> (res: Result<Vec<Value>, OutOfMemory>)
        requires
            i < self.entries().len(),
        ensures
            res matches Ok(r) ==> r.deep_view() == self.entries()[i as int].1,
    {
        proof {
            use_type_invariant(self);
        }
        let mut r: Vec<Value> = Vec::new();
        if r.try_reserve_exact(self.cols.len()).is_err() {
            return Err(OutOfMemory);
        }
        let mut c: usize = 0;
        while c < self.cols.len()
            invariant
                0 <= c <= self.cols@.len(),
                r@.len() == c,
                self.inv(),
                i < self.keys@.len(),
                forall|k: int| 0 <= k < c ==> #[trigger] r@[k]@ == self.cols@[k].val(i as int),
            decreases self.cols@.len() - c,
        {
            assert(self.cols@[c as int].wf());
            if try_push(&mut r, self.cols.at(c).get(i)).is_err() {
                return Err(OutOfMemory);
            }
            c += 1;
        }
        assert(r.deep_view() =~= self.entries()[i as int].1);
        Ok(r)
    }

    /// Build a leaf from sorted keys and conforming rows.
    pub fn from_rows(schema: &[ColType], keys: &[Key], rows: &[Vec<Value>]) -> (l: Leaf)
        requires
            keys.len() == rows.len(),
            forall|i: int, j: int|
                0 <= i < j < keys@.len() ==> bytes_lt((#[trigger] keys@[i])@, (#[trigger] keys@[j])@),
            forall|i: int| 0 <= i < rows@.len() ==> row_fits(#[trigger] rows@[i].deep_view(), schema@),
        ensures
            l.schema() == schema@,
            l.entries() == Seq::new(keys@.len(), |i: int| (keys@[i]@, rows@[i].deep_view())),
    {
        let n = keys.len();
        let kv = keys_from(keys);
        let mut cols: Vec<Column> = Vec::with_capacity(schema.len());
        let mut c: usize = 0;
        while c < schema.len()
            invariant
                0 <= c <= schema@.len(),
                n == rows@.len(),
                cols@.len() == c,
                cols_ok(cols@, n as nat),
                forall|i: int| 0 <= i < rows@.len() ==> row_fits(#[trigger] rows@[i].deep_view(), schema@),
                forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2]).ty() == schema@[c2],
                forall|c2: int, i: int|
                    0 <= c2 < c && 0 <= i < n ==> #[trigger] cols@[c2].val(i)
                        == rows@[i].deep_view()[c2],
            decreases schema@.len() - c,
        {
            let mut col = col_new(schema[c], n);
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    c < schema@.len(),
                    n == rows@.len(),
                    col.wf(),
                    col.ty() == schema@[c as int],
                    col.spec_len() == i,
                    forall|i: int| 0 <= i < rows@.len() ==> row_fits(#[trigger] rows@[i].deep_view(), schema@),
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] col.val(i2) == rows@[i2].deep_view()[c as int],
                decreases n - i,
            {
                assert(row_fits(rows@[i as int].deep_view(), schema@));
                assert(rows@[i as int].deep_view()[c as int] == rows@[i as int]@[c as int]@);
                assert(val_fits(rows@[i as int].deep_view()[c as int], schema@[c as int]));
                col = col_push(col, &rows[i][c]);
                i += 1;
            }
            cols.push(col);
            c += 1;
        }
        let ghost kq = kv@;
        let l = Leaf { keys: kv, cols: LeafColumns::Fresh(cols) };
        proof {
            assert(l.schema() =~= schema@);
            let want = Seq::new(keys@.len(), |i: int| (keys@[i]@, rows@[i].deep_view()));
            assert forall|i: int| 0 <= i < n implies #[trigger] raw_entries(kq, cols@)[i] == want[i] by {
                assert(row_fits(rows@[i].deep_view(), schema@));
                assert(row_at(cols@, i) =~= rows@[i].deep_view());
            }
            assert(raw_entries(kq, cols@) =~= want);
            assert forall|i: int, j: int| 0 <= i < j < kq.len() implies bytes_lt(
                #[trigger] kq[i],
                #[trigger] kq[j],
            ) by {
                assert(bytes_lt(keys@[i]@, keys@[j]@));
            }
        }
        l
    }

    /// Build a leaf from a plan: runs of existing leaves and new rows.
    pub fn from_pieces(schema: &[ColType], ps: &[Piece]) -> (l: Leaf)
        requires
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
            keys_sorted(plan_ents(ps@)),
        ensures
            l.schema() == schema@,
            l.entries() == plan_ents(ps@),
    {
        Self::from_source(schema, ps, None)
    }

    /// A replacement candidate for a single source. The plan may
    /// contain insertions and deletions as well as updates.
    #[inline]
    pub(crate) fn from_source(schema: &[ColType], ps: &[Piece], source: Option<&Leaf>) -> (l: Leaf)
        requires
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
            keys_sorted(plan_ents(ps@)),
            source matches Some(old) ==> old.schema() == schema@,
            forall|i: int| 0 <= i < ps@.len() ==> piece_from(#[trigger] ps@[i], source),
        ensures
            l.schema() == schema@,
            l.entries() == plan_ents(ps@),
    {
        Self::try_from_source(schema, ps, source, usize::MAX, usize::MAX).unwrap()
    }

    /// Stop when the packed text columns together exceed the budget.
    /// Each capacity is already needed by the builder. Check eligibility
    /// only on overflow, keeping earlier columns if splitting is forbidden.
    pub(crate) fn try_from_source(schema: &[ColType], ps: &[Piece], source: Option<&Leaf>, limit: usize, max_key: usize) -> (r: Option<Leaf>)
        requires
            max_key >= 8,
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
            keys_sorted(plan_ents(ps@)),
            source matches Some(old) ==> old.schema() == schema@,
            forall|i: int| 0 <= i < ps@.len() ==> piece_from(#[trigger] ps@[i], source),
        ensures
            limit == usize::MAX ==> r is Some,
            r is None ==> forall|i: int| 0 <= i < ps@.len() ==>
                (#[trigger] ps@[i]) is Put && piece_ents(ps@[i])[0].0.len() <= max_key,
            r matches Some(l) ==> l.schema() == schema@ && l.entries() == plan_ents(ps@),
    {
        let ghost f = piece_fn();
        let ghost pe = plan_ents(ps@);
        let kv = if plan_w(ps) {
            Keys::W(plan_words(Ghost(schema@), ps))
        } else {
            let (rows, bytes) = plan_size(Ghost(schema@), ps);
            Keys::B(plan_bkeys(Ghost(schema@), ps, rows, bytes))
        };
        let n = kv.len();
        proof {
            lemma_plan_fit(ps@, schema@);
        }
        // A shorter plan than the row count must contain a retained run.
        // Inserts, removals and whole-page replacements use packed columns.
        let candidate = match source {
            Some(l) if l.len() == n && ps.len() < n => Some(l),
            _ => None,
        };
        let mut cols = if candidate.is_some() {
            LeafColumns::Shared(Vec::with_capacity(schema.len()))
        } else {
            LeafColumns::Fresh(Vec::with_capacity(schema.len()))
        };
        let mut remaining = limit;
        let mut c: usize = 0;
        while c < schema.len()
            invariant
                limit == usize::MAX ==> remaining == limit,
                max_key >= 8,
                0 <= c <= schema@.len(),
                f == piece_fn(),
                pe == plan_ents(ps@),
                candidate matches Some(l) ==> l.schema() == schema@ && l.entries().len() == pe.len(),
                forall|i: int| 0 <= i < ps@.len() ==> piece_from(#[trigger] ps@[i], candidate),
                entries_fit(pe, schema@),
                forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
                cols@.len() == c,
                cols_ok(cols@, pe.len()),
                forall|c2: int| 0 <= c2 < c ==> (#[trigger] cols@[c2]).ty() == schema@[c2],
                forall|c2: int, i: int|
                    0 <= c2 < c && 0 <= i < pe.len() ==> #[trigger] cols@[c2].val(i) == pe[i].1[c2],
            decreases schema@.len() - c,
        {
            let ghost before = cols@;
            match &mut cols {
                LeafColumns::Fresh(v) => {
                    let col = match schema[c] {
                        ColType::Int => build_int(Ghost(schema@), ps, c, n),
                        ColType::Text => {
                            let bytes = text_bytes(Ghost(schema@), ps, c);
                            if remaining != usize::MAX {
                                if bytes > remaining {
                                    if short_puts(ps, max_key) { return None; }
                                    remaining = usize::MAX;
                                } else {
                                    remaining -= bytes;
                                }
                            }
                            build_text(Ghost(schema@), ps, c, n, bytes)
                        },
                    };
                    v.push(col);
                    assert(v@ == before.push(col));
                },
                LeafColumns::Shared(v) => {
                    let col = share_or_build(schema, ps, candidate, c, n);
                    v.push(col);
                    assert(v@.map_values(|x: Arc<Column>| *x) =~= before.push(*col));
                },
            }
            c += 1;
        }
        let ghost kq = kv@;
        let l = Leaf { keys: kv, cols };
        proof {
            assert(l.schema() =~= schema@);
            assert forall|i: int| 0 <= i < pe.len() implies #[trigger] raw_entries(kq, cols@)[i]
                == pe[i] by {
                assert(row_fits(pe[i].1, schema@));
                assert(row_at(cols@, i) =~= pe[i].1);
            }
            assert(raw_entries(kq, cols@) =~= pe);
            assert forall|i: int, j: int| 0 <= i < j < kq.len() implies bytes_lt(
                #[trigger] kq[i],
                #[trigger] kq[j],
            ) by {
                assert(bytes_lt(pe[i].0, pe[j].0));
            }
        }
        Some(l)
    }
}

/// Check the whole candidate before any cut. Existing runs and giant
/// routing keys retain the original materialize-then-split policy.
fn short_puts(ps: &[Piece], max_key: usize) -> (r: bool)
    requires max_key >= 8,
    ensures r ==> forall|i: int| 0 <= i < ps@.len() ==>
        (#[trigger] ps@[i]) is Put && piece_ents(ps@[i])[0].0.len() <= max_key,
{
    let mut i = 0;
    while i < ps.len()
        invariant i <= ps.len(), max_key >= 8,
            forall|j: int| 0 <= j < i ==> (#[trigger] ps@[j]) is Put && piece_ents(ps@[j])[0].0.len() <= max_key,
        decreases ps.len() - i,
    {
        match &ps[i] {
            Piece::Run(..) => return false,
            Piece::Put(Key::B(k), _) => if k.len() > max_key { return false; },
            Piece::Put(Key::W(_w), _) => { proof { lemma_be_len(8, *_w as nat); } },
        }
        i += 1;
    }
    true
}

/// The keys of `k` are those of the entries `e`.
pub open spec fn keys_of(k: Seq<Seq<u8>>, e: Seq<Entry>) -> bool {
    &&& k.len() == e.len()
    &&& forall|i: int| 0 <= i < k.len() ==> #[trigger] k[i] == e[i].0
}

/// The piece holds words only: a run of a leaf of words, or a word.
spec fn piece_w(p: Piece) -> bool {
    match p {
        Piece::Run(l, _, _) => l.keys is W,
        Piece::Put(k, _) => *k is W,
    }
}

/// Every piece of the plan holds words only.
fn plan_w(ps: &[Piece]) -> (r: bool)
    ensures
        r == forall|i: int| 0 <= i < ps@.len() ==> piece_w(#[trigger] ps@[i]),
{
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            j <= ps@.len(),
            forall|i: int| 0 <= i < j ==> piece_w(#[trigger] ps@[i]),
        decreases ps@.len() - j,
    {
        let w = match &ps[j] {
            Piece::Run(l, _, _) => match l.keys {
                Keys::W(_) => true,
                Keys::B(_) => false,
            },
            Piece::Put(k, _) => match **k {
                Key::W(_) => true,
                Key::B(_) => false,
            },
        };
        if !w {
            return false;
        }
        j += 1;
    }
    true
}

/// The rows and the key bytes of the plan (each at most `usize::MAX`): the
/// room to reserve.
fn plan_size(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece]) -> (r: (usize, usize))
    requires
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
{
    let mut n: usize = 0;
    let mut nb: usize = 0;
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            j <= ps@.len(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
        decreases ps@.len() - j,
    {
        assert(piece_ok(ps@[j as int], sch));
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                }
                n = n.saturating_add(*e - *s);
                nb = nb.saturating_add(l.keys.span(*s, *e));
            },
            Piece::Put(k, _) => {
                n = n.saturating_add(1);
                nb = nb.saturating_add(
                    match **k {
                        Key::W(_) => 8,
                        Key::B(ref v) => v.len(),
                    },
                );
            },
        }
        j += 1;
    }
    (n, nb)
}

/// The keys of a plan whose pieces hold words only, as words.
fn plan_words(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece]) -> (v: Vec<u64>)
    requires
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
        forall|i: int| 0 <= i < ps@.len() ==> piece_w(#[trigger] ps@[i]),
    ensures
        keys_of(wbytes(v@), plan_ents(ps@)),
{
    let ghost f = piece_fn();
    let mut kv: Vec<u64> = Vec::with_capacity(ps.len());
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            0 <= j <= ps@.len(),
            f == piece_fn(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
            forall|i: int| 0 <= i < ps@.len() ==> piece_w(#[trigger] ps@[i]),
            kv@.len() == cat(ps@.subrange(0, j as int), f).len(),
            forall|i: int|
                0 <= i < kv@.len() ==> Key::W(#[trigger] kv@[i])@ == cat(ps@.subrange(0, j as int), f)[i].0,
        decreases ps@.len() - j,
    {
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
        }
        assert(piece_ok(ps@[j as int], sch) && piece_w(ps@[j as int]));
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                }
                match &l.keys {
                    Keys::W(lv) => {
                        let ghost old_kv = kv@;
                        kv.extend_from_slice(&lv.as_slice()[*s..*e]);
                        assert(kv@ =~= old_kv + lv@.subrange(*s as int, *e as int));
                        proof {
                            assert forall|i: int| 0 <= i < kv@.len() implies Key::W(#[trigger] kv@[i])@
                                == cat(ps@.subrange(0, j + 1), f)[i].0 by {
                                if i >= old_kv.len() {
                                    let t = i - old_kv.len();
                                    assert(kv@[i] == lv@[*s + t]);
                                    assert(l.keys@[*s + t] == be_bytes(8, lv@[*s + t] as nat));
                                } else {
                                    assert(kv@[i] == old_kv[i]);
                                }
                            }
                        }
                    },
                    Keys::B(_) => {
                        proof {
                            assert(false);
                        }
                    },
                }
            },
            Piece::Put(k, _r) => match **k {
                Key::W(w) => {
                    let ghost old_kv = kv@;
                    kv.push(w);
                    proof {
                        assert forall|i: int| 0 <= i < kv@.len() implies Key::W(#[trigger] kv@[i])@
                            == cat(ps@.subrange(0, j + 1), f)[i].0 by {
                            if i < old_kv.len() {
                                assert(kv@[i] == old_kv[i]);
                            }
                        }
                    }
                },
                Key::B(_) => {
                    proof {
                        assert(false);
                    }
                },
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    assert forall|i: int| 0 <= i < kv@.len() implies #[trigger] wbytes(kv@)[i] == plan_ents(ps@)[i].0 by {
        assert(Key::W(kv@[i])@ == plan_ents(ps@)[i].0);
    }
    kv
}

/// Append keys `[s, e)` of `src` to the buffer that `offsets` cuts.
#[inline(always)]
fn keys_push_run(offsets: &mut Vec<usize>, data: &mut Vec<u8>, src: &Keys, s: usize, e: usize)
    requires
        offs_ok(old(offsets)@, old(data)@.len()),
        s <= e <= src@.len(),
    ensures
        offs_ok(final(offsets)@, final(data)@.len()),
        cuts(final(offsets)@, final(data)@) == cuts(old(offsets)@, old(data)@) + src@.subrange(
            s as int,
            e as int,
        ),
{
    match src {
        Keys::B(b) => bkeys_push_run(offsets, data, b, s, e),
        Keys::W(v) => {
            // Off the fast path: a run of words in a leaf of bytes.
            let ghost c0 = cuts(offsets@, data@);
            let mut i = s;
            while i < e
                invariant
                    s <= i <= e <= v@.len(),
                    src@ == wbytes(v@),
                    offs_ok(offsets@, data@.len()),
                    cuts(offsets@, data@) == c0 + src@.subrange(s as int, i as int),
                decreases e - i,
            {
                let kb = Key::W(v[i]).to_bytes();
                push_key(offsets, data, kb.as_slice());
                assert(src@.subrange(s as int, i + 1) =~= src@.subrange(s as int, i as int).push(
                    src@[i as int],
                ));
                assert(c0 + src@.subrange(s as int, i + 1) =~= (c0 + src@.subrange(
                    s as int,
                    i as int,
                )).push(src@[i as int]));
                i += 1;
            }
        },
    }
}

/// The keys of a plan, in one buffer with room for `n` keys of `nb` bytes.
fn plan_bkeys(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece], n: usize, nb: usize) -> (b: BKeys)
    requires
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
    ensures
        keys_of(b@, plan_ents(ps@)),
{
    let ghost f = piece_fn();
    let mut offsets: Vec<usize> = Vec::with_capacity(n.saturating_add(1));
    offsets.push(0);
    let mut data: Vec<u8> = Vec::with_capacity(nb);
    assert(cuts(offsets@, data@) =~= Seq::<Seq<u8>>::empty());
    assert(ps@.subrange(0, 0) =~= Seq::<Piece>::empty());
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            0 <= j <= ps@.len(),
            f == piece_fn(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
            offs_ok(offsets@, data@.len()),
            keys_of(cuts(offsets@, data@), cat(ps@.subrange(0, j as int), f)),
        decreases ps@.len() - j,
    {
        let ghost before = cuts(offsets@, data@);
        let ghost bents = cat(ps@.subrange(0, j as int), f);
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
        }
        assert(piece_ok(ps@[j as int], sch));
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                }
                keys_push_run(&mut offsets, &mut data, &l.keys, *s, *e);
                proof {
                    let after = cat(ps@.subrange(0, j + 1), f);
                    let c = cuts(offsets@, data@);
                    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] == after[i].0 by {
                        if i >= before.len() {
                            let t = i - before.len();
                            assert(c[i] == l.keys@[*s + t]);
                            assert(after[i] == l.entries()[*s + t]);
                        } else {
                            assert(c[i] == before[i]);
                            assert(after[i] == bents[i]);
                        }
                    }
                }
            },
            Piece::Put(k, _r) => {
                match &**k {
                    Key::B(kb) => push_key(&mut offsets, &mut data, kb.as_slice()),
                    Key::W(_) => {
                        let kb = k.to_bytes();
                        push_key(&mut offsets, &mut data, kb.as_slice());
                    },
                }
                proof {
                    let after = cat(ps@.subrange(0, j + 1), f);
                    let c = cuts(offsets@, data@);
                    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] == after[i].0 by {
                        if i < before.len() {
                            assert(c[i] == before[i]);
                            assert(after[i] == bents[i]);
                        }
                    }
                }
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    BKeys { offsets, data }
}

// ---------------------------------------------------------------------------
// Leaf-building plans
// ---------------------------------------------------------------------------
/// One piece of a leaf-building plan: a run `[s, e)` of an existing leaf, or
/// one new row.
pub enum Piece<'a> {
    Run(&'a Leaf, usize, usize),
    Put(&'a Key, &'a Vec<Value>),
}

/// Every retained range is from the candidate source. This says
/// nothing about row positions within the output.
pub open spec fn piece_from(p: Piece, source: Option<&Leaf>) -> bool {
    match (p, source) {
        (Piece::Run(l, _, _), Some(old)) => *l == *old,
        _ => true,
    }
}

pub open spec fn piece_ents(p: Piece) -> Seq<Entry> {
    match p {
        Piece::Run(l, s, e) => l.entries().subrange(s as int, e as int),
        Piece::Put(k, r) => seq![(k@, r.deep_view())],
    }
}

pub open spec fn piece_fn<'a>() -> spec_fn(Piece<'a>) -> Seq<Entry> {
    |p: Piece<'a>| piece_ents(p)
}

pub open spec fn piece_ok(p: Piece, sch: Seq<ColType>) -> bool {
    match p {
        Piece::Run(l, s, e) => s <= e <= l.entries().len() && l.schema() == sch,
        Piece::Put(k, r) => row_fits(r.deep_view(), sch),
    }
}

/// Byte equality reads the existing text slice directly.
fn same_value(col: &Column, i: usize, v: &Value) -> (r: bool)
    requires col.wf(), i < col.spec_len(),
    ensures r ==> col.val(i as int) == v@,
{
    match col {
        Column::Int { vals, valid } => match v {
            Value::Null => !valid[i],
            Value::Int(x) => valid[i] && vals[i] == *x,
            _ => false,
        },
        Column::Text { offsets, data, valid } => match v {
            Value::Null => !valid[i],
            Value::Text(x) => {
                if !valid[i] { return false; }
                assert(offsets@[i as int] <= offsets@[i + 1]);
                assert(offsets@[i + 1] <= offsets@[valid@.len() as int]);
                let s = vstd::slice::slice_subrange(data.as_slice(), offsets[i], offsets[i + 1]);
                bytes_same(s, x.as_slice())
            },
            _ => false,
        },
    }
}

/// A retained run keeps the same values only at its original offsets.
/// A replacement must match the old value at its output offset.
fn unchanged(Ghost(old): Ghost<&Leaf>, ps: &[Piece], c: usize, col: &Column) -> (r: bool)
    requires
        old.inv(),
        c < old.schema().len(),
        *col == old.cols@[c as int],
        forall|j: int| 0 <= j < ps@.len() ==> piece_ok(#[trigger] ps@[j], old.schema()),
        forall|j: int| 0 <= j < ps@.len() ==> piece_from(#[trigger] ps@[j], Some(old)),
    ensures
        r ==> forall|i: int| 0 <= i < plan_ents(ps@).len() ==>
            #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    let ghost f = piece_fn();
    let mut at = 0usize;
    let mut j = 0usize;
    while j < ps.len()
        invariant
            j <= ps@.len(), f == piece_fn(), old.inv(),
            c < old.schema().len(), *col == old.cols@[c as int],
            forall|t: int| 0 <= t < ps@.len() ==> piece_ok(#[trigger] ps@[t], old.schema()),
            forall|t: int| 0 <= t < ps@.len() ==> piece_from(#[trigger] ps@[t], Some(old)),
            at == cat(ps@.subrange(0, j as int), f).len(),
            forall|i: int| 0 <= i < at ==> #[trigger] col.val(i)
                == cat(ps@.subrange(0, j as int), f)[i].1[c as int],
        decreases ps.len() - j,
    {
        let ghost before = cat(ps@.subrange(0, j as int), f);
        let ghost after = cat(ps@.subrange(0, j + 1), f);
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
            assert(piece_from(ps@[j as int], Some(old)));
            assert(piece_ok(ps@[j as int], old.schema()));
        }
        match &ps[j] {
            Piece::Run(_l, s, e) => {
                if *s != at { return false; }
                at = *e;
                proof {
                    assert(*_l == old);
                    assert forall|i: int| 0 <= i < at implies #[trigger] col.val(i)
                        == after[i].1[c as int] by {
                        if i >= before.len() {
                            assert(after[i] == old.entries()[i]);
                            assert(old.entries()[i].1 == row_at(old.cols@, i));
                        }
                    }
                }
            },
            Piece::Put(_, row) => {
                if at >= col.len() || !same_value(col, at, &row[c]) { return false; }
                proof {
                    assert(row.deep_view()[c as int] == row@[c as int]@);
                    assert(after[at as int].1 == row.deep_view());
                }
                at += 1;
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    true
}

fn build_column(schema: &[ColType], ps: &[Piece], c: usize, n: usize) -> (col: Column)
    requires
        c < schema.len(),
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
    ensures
        col.wf(), col.ty() == schema@[c as int],
        col.spec_len() == plan_ents(ps@).len(),
        forall|i: int| 0 <= i < col.spec_len() ==>
            #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    match schema[c] {
        ColType::Int => build_int(Ghost(schema@), ps, c, n),
        ColType::Text => build_text(Ghost(schema@), ps, c, n, text_bytes(Ghost(schema@), ps, c)),
    }
}

fn share_or_build(
    schema: &[ColType], ps: &[Piece], source: Option<&Leaf>, c: usize, n: usize,
) -> (col: Arc<Column>)
    requires
        c < schema.len(),
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], schema@),
        source matches Some(l) ==> l.schema() == schema@ && l.entries().len() == plan_ents(ps@).len(),
        forall|i: int| 0 <= i < ps@.len() ==> piece_from(#[trigger] ps@[i], source),
    ensures
        col.wf(), col.ty() == schema@[c as int],
        col.spec_len() == plan_ents(ps@).len(),
        forall|i: int| 0 <= i < col.spec_len() ==>
            #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    if let Some(l) = source {
        proof { use_type_invariant(l); }
        if let LeafColumns::Shared(cols) = &l.cols {
            let prev = &cols[c];
            assert(**prev == l.cols@[c as int]);
            if unchanged(Ghost(l), ps, c, prev) {
                assert(l.schema()[c as int] == prev.ty());
                return Arc::clone(prev);
            }
        }
    }
    Arc::new(build_column(schema, ps, c, n))
}

/// The rows a plan produces.
pub open spec fn plan_ents<'a>(ps: Seq<Piece<'a>>) -> Seq<Entry> {
    cat(ps, piece_fn())
}

pub proof fn lemma_piece_fit(p: Piece, sch: Seq<ColType>)
    requires
        piece_ok(p, sch),
    ensures
        entries_fit(piece_ents(p), sch),
{
    match p {
        Piece::Run(l, s, e) => {
            l.lemma_wf();
            lemma_fit_sub(l.entries(), s as int, e as int, sch);
        },
        Piece::Put(k, r) => {},
    }
}

pub proof fn lemma_plan_fit(ps: Seq<Piece>, sch: Seq<ColType>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> piece_ok(#[trigger] ps[i], sch),
    ensures
        entries_fit(plan_ents(ps), sch),
{
    assert forall|i: int| 0 <= i < ps.len() implies entries_fit(#[trigger] piece_fn()(ps[i]), sch) by {
        lemma_piece_fit(ps[i], sch);
    }
    lemma_cat_fit(ps, piece_fn(), sch);
}

// ---------------------------------------------------------------------------
// Column builders
// ---------------------------------------------------------------------------
/// An empty column with room for `n` rows.
fn col_new(ty: ColType, n: usize) -> (r: Column)
    ensures
        r.wf(),
        r.ty() == ty,
        r.spec_len() == 0,
{
    match ty {
        ColType::Int => Column::Int { vals: Vec::with_capacity(n), valid: Vec::with_capacity(n) },
        ColType::Text => {
            let mut offsets: Vec<usize> = Vec::with_capacity(if n < usize::MAX {
                n + 1
            } else {
                n
            });
            offsets.push(0);
            Column::Text { offsets, data: Vec::new(), valid: Vec::with_capacity(n) }
        },
    }
}

/// Append one value.
fn col_push(col: Column, v: &Value) -> (r: Column)
    requires
        col.wf(),
        val_fits(v@, col.ty()),
    ensures
        r.wf(),
        r.ty() == col.ty(),
        r.spec_len() == col.spec_len() + 1,
        forall|i: int| 0 <= i < col.spec_len() ==> #[trigger] r.val(i) == col.val(i),
        r.val(col.spec_len() as int) == v@,
{
    match col {
        Column::Int { mut vals, mut valid } => {
            int_push(&mut vals, &mut valid, v);
            Column::Int { vals, valid }
        },
        Column::Text { mut offsets, mut data, mut valid } => {
            text_push(&mut offsets, &mut data, &mut valid, v);
            Column::Text { offsets, data, valid }
        },
    }
}

/// The integer column of these arrays.
spec fn int_col(vals: Vec<i64>, valid: Vec<bool>) -> Column {
    Column::Int { vals, valid }
}

/// The text column of these arrays.
spec fn text_col(offsets: Vec<usize>, data: Vec<u8>, valid: Vec<bool>) -> Column {
    Column::Text { offsets, data, valid }
}

/// Append one value to the arrays of an integer column.
#[inline(always)]
fn int_push(vals: &mut Vec<i64>, valid: &mut Vec<bool>, v: &Value)
    requires
        int_col(*old(vals), *old(valid)).wf(),
        val_fits(v@, ColType::Int),
    ensures
        int_col(*final(vals), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + 1,
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] int_col(*final(vals), *final(valid)).val(i)
                == int_col(*old(vals), *old(valid)).val(i),
        int_col(*final(vals), *final(valid)).val(old(valid)@.len() as int) == v@,
{
    let ghost ov = vals@;
    let ghost ob = valid@;
    match v {
        Value::Int(x) => {
            vals.push(*x);
            valid.push(true);
        },
        _ => {
            vals.push(0);
            valid.push(false);
        },
    }
    assert(vals@.drop_last() =~= ov);
    assert(valid@.drop_last() =~= ob);
}

/// Append rows `[s, e)` of the integer column `src` to the arrays of an
/// integer column.
#[inline(always)]
fn int_push_run(vals: &mut Vec<i64>, valid: &mut Vec<bool>, src: &Column, s: usize, e: usize)
    requires
        int_col(*old(vals), *old(valid)).wf(),
        src.wf(),
        src.ty() == ColType::Int,
        s <= e <= src.spec_len(),
    ensures
        int_col(*final(vals), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + (e - s),
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] int_col(*final(vals), *final(valid)).val(i)
                == int_col(*old(vals), *old(valid)).val(i),
        forall|k: int|
            0 <= k < e - s ==> #[trigger] int_col(*final(vals), *final(valid)).val(
                old(valid)@.len() + k,
            ) == src.val(s + k),
{
    match src {
        Column::Int { vals: sv, valid: sb } => {
            let ghost ov = vals@;
            let ghost ob = valid@;
            vals.extend_from_slice(&sv.as_slice()[s..e]);
            valid.extend_from_slice(&sb.as_slice()[s..e]);
            assert(vals@ =~= ov + sv@.subrange(s as int, e as int));
            assert(valid@ =~= ob + sb@.subrange(s as int, e as int));
        },
        Column::Text { .. } => {
            proof {
                assert(false);
            }
        },
    }
}

/// Append one value to the arrays of a text column.
#[inline(always)]
fn text_push(offsets: &mut Vec<usize>, data: &mut Vec<u8>, valid: &mut Vec<bool>, v: &Value)
    requires
        text_col(*old(offsets), *old(data), *old(valid)).wf(),
        val_fits(v@, ColType::Text),
    ensures
        text_col(*final(offsets), *final(data), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + 1,
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] text_col(*final(offsets), *final(data), *final(valid)).val(i)
                == text_col(*old(offsets), *old(data), *old(valid)).val(i),
        text_col(*final(offsets), *final(data), *final(valid)).val(old(valid)@.len() as int) == v@,
{
    let ghost n = valid@.len();
    let ghost od = data@;
    let ghost oo = offsets@;
    let ghost old_col = text_col(*offsets, *data, *valid);
    match v {
        Value::Text(t) => {
            data.extend_from_slice(t.as_slice());
            assert(data@ =~= od + t@);
            valid.push(true);
        },
        _ => {
            valid.push(false);
        },
    }
    offsets.push(data.len());
    proof {
        let r = text_col(*offsets, *data, *valid);
        assert forall|i: int, j: int|
            0 <= i <= j < offsets@.len() implies #[trigger] offsets@[i] <= #[trigger] offsets@[j] by {
            if j == n + 1 {
                if i < n + 1 {
                    assert(oo[i] <= oo[n as int]);
                }
            } else {
                assert(oo[i] <= oo[j]);
            }
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] r.val(i) == old_col.val(i) by {
            assert(oo[i] <= oo[i + 1]);
            assert(oo[i + 1] <= oo[n as int]);
            assert(data@.subrange(oo[i] as int, oo[i + 1] as int) =~= od.subrange(
                oo[i] as int,
                oo[i + 1] as int,
            ));
        }
        match v {
            Value::Text(t) => {
                assert(data@.subrange(od.len() as int, data@.len() as int) =~= t@);
            },
            _ => {},
        }
    }
}

/// Append rows `[s, e)` of the text column `src` to the arrays of a text
/// column.
#[inline(always)]
fn text_push_run(
    offsets: &mut Vec<usize>,
    data: &mut Vec<u8>,
    valid: &mut Vec<bool>,
    src: &Column,
    s: usize,
    e: usize,
)
    requires
        text_col(*old(offsets), *old(data), *old(valid)).wf(),
        src.wf(),
        src.ty() == ColType::Text,
        s <= e <= src.spec_len(),
    ensures
        text_col(*final(offsets), *final(data), *final(valid)).wf(),
        final(valid)@.len() == old(valid)@.len() + (e - s),
        forall|i: int|
            0 <= i < old(valid)@.len() ==> #[trigger] text_col(*final(offsets), *final(data), *final(valid)).val(i)
                == text_col(*old(offsets), *old(data), *old(valid)).val(i),
        forall|k: int|
            0 <= k < e - s ==> #[trigger] text_col(*final(offsets), *final(data), *final(valid)).val(
                old(valid)@.len() + k,
            ) == src.val(s + k),
{
    let ghost old_col = text_col(*offsets, *data, *valid);
    match src {
        Column::Text { offsets: so, data: sd, valid: sb } => {
            let ghost n = valid@.len();
            let ghost od = data@;
            let ghost oo = offsets@;
            let ghost ob = valid@;
            let base = data.len();
            let ds = so[s];
            let de = so[e];
            assert(so@[s as int] <= so@[e as int]);
            assert(so@[e as int] <= so@[sb@.len() as int]);
            data.extend_from_slice(&sd.as_slice()[ds..de]);
            assert(data@ =~= od + sd@.subrange(ds as int, de as int));
            valid.extend_from_slice(&sb.as_slice()[s..e]);
            assert(valid@ =~= ob + sb@.subrange(s as int, e as int));
            // Exec copy of the length: bounds `base + (de - ds)` by usize::MAX.
            let _total = data.len();
            assert forall|k: int| s <= k <= e implies so@[s as int] <= #[trigger] so@[k] && so@[k] <= so@[e as int] by {}
            push_ends(offsets, so.as_slice(), s, e, base);
            proof {
                let res = text_col(*offsets, *data, *valid);
                let m = e - s;
                assert forall|k: int| 0 <= k <= m implies #[trigger] offsets@[n + k] == base + (so@[s + k] - ds) by {
                    if k > 0 {
                        assert(offsets@[(n + 1) + (k - 1)] == base + (so@[s + (k - 1) + 1] - ds));
                    } else {
                        assert(offsets@[n as int] == oo[n as int]);
                    }
                }
                assert forall|i: int, j: int|
                    0 <= i <= j < offsets@.len() implies #[trigger] offsets@[i]
                    <= #[trigger] offsets@[j] by {
                    if j <= n {
                        assert(oo[i] <= oo[j]);
                    } else if i <= n {
                        assert(oo[i] <= oo[n as int]);
                        assert(offsets@[n + (j - n)] == base + (so@[s + (j - n)] - ds));
                        assert(so@[s as int] <= so@[s + (j - n)]);
                    } else {
                        assert(offsets@[n + (i - n)] == base + (so@[s + (i - n)] - ds));
                        assert(offsets@[n + (j - n)] == base + (so@[s + (j - n)] - ds));
                        assert(so@[s + (i - n)] <= so@[s + (j - n)]);
                    }
                }
                assert(offsets@[n + m] == base + (so@[s + m] - ds));
                assert forall|i: int| 0 <= i < n implies #[trigger] res.val(i) == old_col.val(i) by {
                    assert(oo[i] <= oo[i + 1]);
                    assert(oo[i + 1] <= oo[n as int]);
                    assert(data@.subrange(oo[i] as int, oo[i + 1] as int) =~= od.subrange(
                        oo[i] as int,
                        oo[i + 1] as int,
                    ));
                }
                assert forall|k: int| 0 <= k < m implies #[trigger] res.val(n + k) == src.val(
                    s + k,
                ) by {
                    assert(offsets@[n + k] == base + (so@[s + k] - ds));
                    assert(offsets@[n + (k + 1)] == base + (so@[s + (k + 1)] - ds));
                    assert(so@[s as int] <= so@[s + k]);
                    assert(so@[s + k] <= so@[s + k + 1]);
                    assert(so@[s + k + 1] <= so@[e as int]);
                    assert(valid@[n + k] == sb@[s + k]);
                    let a = so@[s + k] as int;
                    let b = so@[s + k + 1] as int;
                    assert(data@.subrange(base + (a - ds), base + (b - ds)) =~= sd@.subrange(a, b));
                }
            }
        },
        Column::Int { .. } => {
            proof {
                assert(false);
            }
        },
    }
}

/// Column `c`, of integers, of the leaf that the plan `ps` builds, with
/// room for `n` rows.
fn build_int(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece], c: usize, n: usize) -> (col: Column)
    requires
        c < sch.len(),
        sch[c as int] == ColType::Int,
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
    ensures
        col.wf(),
        col.ty() == ColType::Int,
        col.spec_len() == plan_ents(ps@).len(),
        forall|i: int|
            0 <= i < col.spec_len() ==> #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    let ghost f = piece_fn();
    let mut vals: Vec<i64> = Vec::with_capacity(n);
    let mut valid: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            0 <= j <= ps@.len(),
            c < sch.len(),
            sch[c as int] == ColType::Int,
            f == piece_fn(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
            int_col(vals, valid).wf(),
            valid@.len() == cat(ps@.subrange(0, j as int), f).len(),
            forall|i: int|
                0 <= i < valid@.len() ==> #[trigger] int_col(vals, valid).val(i) == cat(
                    ps@.subrange(0, j as int),
                    f,
                )[i].1[c as int],
        decreases ps@.len() - j,
    {
        let ghost before = cat(ps@.subrange(0, j as int), f);
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
        }
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                    assert(l.cols@[c as int].ty() == l.schema()[c as int]);
                }
                int_push_run(&mut vals, &mut valid, l.cols.at(c), *s, *e);
                proof {
                    let after = cat(ps@.subrange(0, j + 1), f);
                    assert forall|i: int| 0 <= i < valid@.len() implies #[trigger] int_col(
                        vals,
                        valid,
                    ).val(i) == after[i].1[c as int] by {
                        if i >= before.len() {
                            let k = i - before.len();
                            assert(int_col(vals, valid).val(before.len() + k) == l.cols@[c as int].val(
                                *s + k,
                            ));
                        }
                    }
                }
            },
            Piece::Put(_, r) => {
                proof {
                    assert(row_fits(r.deep_view(), sch));
                    assert(r.deep_view()[c as int] == r@[c as int]@);
                    assert(val_fits(r.deep_view()[c as int], sch[c as int]));
                }
                int_push(&mut vals, &mut valid, &r[c]);
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    Column::Int { vals, valid }
}

spec fn text_capacity(ps: Seq<Piece>, c: usize) -> usize
    decreases ps.len(),
{
    if ps.len() == 0 { 0 } else {
        let n = match ps.last() {
            Piece::Run(l, s, e) => match l.cols@[c as int] {
                Column::Text { offsets, .. } => (offsets@[e as int] - offsets@[s as int]) as usize,
                _ => 0,
            },
            Piece::Put(_, r) => match r@[c as int] {
                Value::Text(t) => t@.len() as usize,
                _ => 0,
            },
        };
        text_capacity(ps.drop_last(), c).saturating_add(n)
    }
}

/// A run contributes its byte span, irrespective of how many rows it
/// contains. Reserve once so an appended value cannot double a copied
/// prefix. The builder still grows safely if the hint is insufficient.
fn text_bytes(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece], c: usize) -> (bytes: usize)
    requires
        c < sch.len(),
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
    ensures bytes == text_capacity(ps@, c),
{
    let mut bytes = 0usize;
    let mut i = 0;
    while i < ps.len()
        invariant
            i <= ps.len(),
            c < sch.len(),
            forall|k: int| 0 <= k < ps@.len() ==> piece_ok(#[trigger] ps@[k], sch),
            bytes == text_capacity(ps@.take(i as int), c),
        decreases ps.len() - i,
    {
        let n = match &ps[i] {
            Piece::Run(l, s, e) => {
                proof { use_type_invariant(*l); }
                assert(l.cols@[c as int].wf());
                if let Column::Text { offsets, .. } = l.cols.at(c) {
                    assert(offsets@[*s as int] <= offsets@[*e as int]);
                    offsets[*e] - offsets[*s]
                } else {
                    0
                }
            },
            Piece::Put(_, r) => match &r[c] {
                Value::Text(t) => t.len(),
                _ => 0,
            },
        };
        let ghost next = ps@.take(i + 1);
        assert(next.last() == ps@[i as int]);
        assert(next.drop_last() =~= ps@.take(i as int));
        bytes = bytes.saturating_add(n);
        i += 1;
    }
    assert(ps@.take(ps.len() as int) =~= ps@);
    bytes
}

/// Column `c`, of text, of the leaf that the plan `ps` builds, with room
/// for `n` rows.
fn build_text(Ghost(sch): Ghost<Seq<ColType>>, ps: &[Piece], c: usize, n: usize, bytes: usize) -> (col: Column)
    requires
        bytes == text_capacity(ps@, c),
        c < sch.len(),
        sch[c as int] == ColType::Text,
        forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
    ensures
        col.wf(),
        col.ty() == ColType::Text,
        col.spec_len() == plan_ents(ps@).len(),
        forall|i: int|
            0 <= i < col.spec_len() ==> #[trigger] col.val(i) == plan_ents(ps@)[i].1[c as int],
{
    let ghost f = piece_fn();
    let mut offsets: Vec<usize> = Vec::with_capacity(if n < usize::MAX {
        n + 1
    } else {
        n
    });
    offsets.push(0);
    let mut data: Vec<u8> = Vec::with_capacity(bytes);
    let mut valid: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            0 <= j <= ps@.len(),
            c < sch.len(),
            sch[c as int] == ColType::Text,
            f == piece_fn(),
            forall|i: int| 0 <= i < ps@.len() ==> piece_ok(#[trigger] ps@[i], sch),
            text_col(offsets, data, valid).wf(),
            valid@.len() == cat(ps@.subrange(0, j as int), f).len(),
            forall|i: int|
                0 <= i < valid@.len() ==> #[trigger] text_col(offsets, data, valid).val(i) == cat(
                    ps@.subrange(0, j as int),
                    f,
                )[i].1[c as int],
        decreases ps@.len() - j,
    {
        let ghost before = cat(ps@.subrange(0, j as int), f);
        proof {
            lemma_cat_prefix_step(ps@, j as int, f);
        }
        match &ps[j] {
            Piece::Run(l, s, e) => {
                proof {
                    use_type_invariant(*l);
                    assert(l.cols@[c as int].ty() == l.schema()[c as int]);
                }
                text_push_run(&mut offsets, &mut data, &mut valid, l.cols.at(c), *s, *e);
                proof {
                    let after = cat(ps@.subrange(0, j + 1), f);
                    assert forall|i: int| 0 <= i < valid@.len() implies #[trigger] text_col(
                        offsets,
                        data,
                        valid,
                    ).val(i) == after[i].1[c as int] by {
                        if i >= before.len() {
                            let k = i - before.len();
                            assert(text_col(offsets, data, valid).val(before.len() + k)
                                == l.cols@[c as int].val(*s + k));
                        }
                    }
                }
            },
            Piece::Put(_, r) => {
                proof {
                    assert(row_fits(r.deep_view(), sch));
                    assert(r.deep_view()[c as int] == r@[c as int]@);
                    assert(val_fits(r.deep_view()[c as int], sch[c as int]));
                }
                text_push(&mut offsets, &mut data, &mut valid, &r[c]);
            },
        }
        j += 1;
    }
    assert(ps@.subrange(0, ps@.len() as int) =~= ps@);
    Column::Text { offsets, data, valid }
}

// ---------------------------------------------------------------------------
// Binary search on strictly sorted key slices
// ---------------------------------------------------------------------------
/// First index in `[lo, hi)` whose key is not before `k` (or `hi`).
pub fn lower_bound(v: &[Key], lo: usize, hi: usize, k: &Key) -> (r: usize)
    requires
        lo <= hi <= v@.len(),
        forall|i: int, j: int| lo <= i < j < hi ==> bytes_lt((#[trigger] v@[i])@, (#[trigger] v@[j])@),
    ensures
        lo <= r <= hi,
        forall|i: int| lo <= i < r ==> bytes_lt((#[trigger] v@[i])@, k@),
        forall|i: int| r <= i < hi ==> !bytes_lt((#[trigger] v@[i])@, k@),
{
    let mut a = lo;
    let mut b = hi;
    while a < b
        invariant
            lo <= a <= b <= hi <= v@.len(),
            forall|i: int, j: int| lo <= i < j < hi ==> bytes_lt((#[trigger] v@[i])@, (#[trigger] v@[j])@),
            forall|i: int| lo <= i < a ==> bytes_lt((#[trigger] v@[i])@, k@),
            forall|i: int| b <= i < hi ==> !bytes_lt((#[trigger] v@[i])@, k@),
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if key_less(&v[m], k) {
            assert forall|i: int| lo <= i < m + 1 implies bytes_lt((#[trigger] v@[i])@, k@) by {
                if i < m {
                    assert(bytes_lt(v@[i]@, v@[m as int]@));
                }
            }
            a = m + 1;
        } else {
            assert forall|i: int| m <= i < hi implies !bytes_lt((#[trigger] v@[i])@, k@) by {
                if i > m {
                    assert(bytes_lt(v@[m as int]@, v@[i]@));
                }
            }
            b = m;
        }
    }
    a
}

/// First index in `[lo, hi)` whose key is after `k` (or `hi`).
pub fn upper_bound(v: &[Key], lo: usize, hi: usize, k: &Key) -> (r: usize)
    requires
        lo <= hi <= v@.len(),
        forall|i: int, j: int| lo <= i < j < hi ==> bytes_lt((#[trigger] v@[i])@, (#[trigger] v@[j])@),
    ensures
        lo <= r <= hi,
        forall|i: int| lo <= i < r ==> !bytes_lt(k@, (#[trigger] v@[i])@),
        forall|i: int| r <= i < hi ==> bytes_lt(k@, (#[trigger] v@[i])@),
{
    let mut a = lo;
    let mut b = hi;
    while a < b
        invariant
            lo <= a <= b <= hi <= v@.len(),
            forall|i: int, j: int| lo <= i < j < hi ==> bytes_lt((#[trigger] v@[i])@, (#[trigger] v@[j])@),
            forall|i: int| lo <= i < a ==> !bytes_lt(k@, (#[trigger] v@[i])@),
            forall|i: int| b <= i < hi ==> bytes_lt(k@, (#[trigger] v@[i])@),
        decreases b - a,
    {
        let m = a + (b - a) / 2;
        if !key_less(k, &v[m]) {
            assert forall|i: int| lo <= i < m + 1 implies !bytes_lt(k@, (#[trigger] v@[i])@) by {
                if i < m {
                    assert(bytes_lt(v@[i]@, v@[m as int]@));
                }
            }
            a = m + 1;
        } else {
            assert forall|i: int| m <= i < hi implies bytes_lt(k@, (#[trigger] v@[i])@) by {
                if i > m {
                    assert(bytes_lt(v@[m as int]@, v@[i]@));
                }
            }
            b = m;
        }
    }
    a
}

/// A contiguous run `[start, end)` of rows of a shared leaf.
pub struct LeafSlice {
    pub leaf: Arc<Leaf>,
    pub start: usize,
    pub end: usize,
}

impl LeafSlice {
    pub open spec fn wf(&self) -> bool {
        self.start <= self.end <= self.leaf.entries().len()
    }

    pub open spec fn entries(&self) -> Seq<Entry> {
        self.leaf.entries().subrange(self.start as int, self.end as int)
    }
}

/// Concatenation of the rows of a sequence of slices.
pub open spec fn slices_entries(s: Seq<LeafSlice>) -> Seq<Entry>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        slices_entries(s.drop_last()) + s.last().entries()
    }
}

} // verus!

impl Clone for LeafSlice {
    fn clone(&self) -> Self {
        LeafSlice { leaf: self.leaf.clone(), start: self.start, end: self.end }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The keys of a leaf.
    fn all_keys(l: &Leaf) -> Vec<Key> {
        (0..l.len()).map(|i| l.key(i)).collect()
    }

    fn rows(n: i64) -> (Vec<i64>, Vec<Key>, Vec<Vec<Value>>) {
        let ints: Vec<i64> = (0..n).map(|k| k * 10 - 5).collect();
        let keys = ints.iter().map(|k| Key::int(*k)).collect();
        let rows = ints
            .iter()
            .map(|k| {
                vec![
                    if k % 3 == 0 { Value::Null } else { Value::Int(*k) },
                    if k % 4 == 0 { Value::Null } else { Value::Text(format!("t{}", k).into_bytes()) },
                ]
            })
            .collect();
        (ints, keys, rows)
    }

    #[test]
    fn text_run_and_put_plans_reserve_their_payload_once() {
        let schema = [ColType::Int, ColType::Text];
        let (_, keys, mut data) = rows(32);
        for (i, row) in data.iter_mut().enumerate() {
            row[1] = if i % 4 == 0 { Value::Null } else { Value::Text(vec![0xff; i * 31]) };
        }
        let leaf = Leaf::from_rows(&schema, &keys, &data);
        for a in 0..data.len() {
            for b in a..data.len() {
                let ps =
                    [Piece::Run(&leaf, 0, a), Piece::Put(&keys[b], &data[b]), Piece::Run(&leaf, b + 1, data.len())];
                let built = Leaf::from_pieces(&schema, &ps);
                let Column::Text { data: bytes, .. } = built.column(1) else { panic!("text column") };
                assert_eq!(bytes.capacity(), bytes.len());
                for (i, row) in data[..a].iter().chain(&data[b..]).enumerate() {
                    assert_eq!(&built.row(i).unwrap(), row);
                }
            }
        }
    }

    #[test]
    fn only_aligned_unchanged_columns_are_reused() {
        let schema = [ColType::Int, ColType::Text];
        let (_, keys, mut data) = rows(32);
        data[4][1] = Value::Text(vec![0, 0xff, 1, 0]);
        data[7][1] = Value::Null;
        let fresh = Leaf::from_rows(&schema, &keys, &data);
        let replace = |old: &Leaf, at: usize, row: &Vec<Value>| {
            let ps = [Piece::Run(old, 0, at), Piece::Put(&keys[at], row), Piece::Run(old, at + 1, old.len())];
            Leaf::from_source(&schema, &ps, Some(old))
        };
        let a = replace(&fresh, 1, &data[1]);
        let mut row = data[4].clone();
        row[0] = Value::Int(123);
        let b = replace(&a, 4, &row);
        let c = replace(&b, 7, &data[7]);
        let shared = |x: &Leaf, y: &Leaf, i| std::ptr::eq(x.column(i), y.column(i));
        assert!(!shared(&a, &b, 0));
        assert!(shared(&a, &b, 1));
        assert!(shared(&b, &c, 0) && shared(&b, &c, 1));
        assert_eq!(a.row(4).unwrap(), data[4]);
        assert_eq!(b.row(4).unwrap(), row);
        row[1] = Value::Text(vec![0, 0xfe, 1, 0]);
        let d = replace(&c, 4, &row);
        assert!(shared(&d, &c, 0) && !shared(&d, &c, 1));
        assert_eq!(d.row(4).unwrap(), row);

        // Equal row count and an identical put, but a shifted run.
        let first = Key::int(-100);
        let plan = [Piece::Put(&first, &data[0]), Piece::Run(&d, 0, d.len() - 1)];
        let shifted = Leaf::from_source(&schema, &plan, Some(&d));
        for i in 1..shifted.len() {
            assert_eq!(shifted.row(i).unwrap(), d.row(i - 1).unwrap());
        }
    }

    #[test]
    fn primary_suffix_agrees_with_bytes_at_every_cut() {
        for key in [
            Key::W(0),
            Key::W(u64::MAX),
            Key::int(-9),
            Key::B(vec![]),
            Key::B(vec![255; 32]),
            Key::B((0..=255).collect()),
        ] {
            let bytes = key.to_bytes();
            let leaf = Leaf::from_rows(&[], &[key], &[vec![]]);
            for start in (0..=bytes.len() + 1).chain([usize::MAX]) {
                for word in [false, true] {
                    let want = bytes.get(start..).filter(|s| !word || s.len() == 8);
                    let got = leaf.primary_suffix(0, start, word);
                    assert_eq!(got.as_ref().map(Key::to_bytes).as_deref(), want);
                    assert_eq!(matches!(got, Some(Key::W(_))), word && want.is_some());
                    assert!(leaf.primary_suffix(1, start, word).is_none());
                }
            }
        }
    }

    #[test]
    fn from_rows_round_trip() {
        let schema = vec![ColType::Int, ColType::Text];
        let (_, keys, rs) = rows(300);
        let l = Leaf::from_rows(&schema, &keys, &rs);
        assert_eq!(l.len(), 300);
        assert_eq!(l.ncols(), 2);
        assert_eq!(all_keys(&l), keys);
        assert!(matches!(l.keys(), Keys::W(_)));
        assert_eq!(l.ends(), Some((keys[0].clone(), keys[299].clone())));
        for i in 0..300 {
            assert_eq!(l.key(i), keys[i]);
            assert_eq!(l.row(i).unwrap(), rs[i]);
            for c in 0..2 {
                assert_eq!(l.column(c).get(i), rs[i][c]);
            }
        }
        let e = Leaf::from_rows(&schema, &[], &[]);
        assert_eq!(e.len(), 0);
        assert_eq!(e.ends(), None);
    }

    #[test]
    fn from_pieces_merges_runs_and_puts() {
        let schema = vec![ColType::Int, ColType::Text];
        let (ints, keys, rs) = rows(100);
        let l = Leaf::from_rows(&schema, &keys, &rs);
        let put_row = vec![Value::Int(1), Value::Text(b"new".to_vec())];
        let put_key = Key::int(ints[40] + 1);
        // rows [0, 40), a new key between rows 40 and 41, rows [41, 100)
        let ps = vec![Piece::Run(&l, 0, 40), Piece::Put(&put_key, &put_row), Piece::Run(&l, 41, 100)];
        let m = Leaf::from_pieces(&schema, &ps);
        assert_eq!(m.len(), 100);
        assert!(matches!(m.keys(), Keys::W(_)));
        for i in 0..40 {
            assert_eq!(m.key(i), keys[i]);
            assert_eq!(m.row(i).unwrap(), rs[i]);
        }
        assert_eq!(m.key(40), put_key);
        assert_eq!(m.row(40).unwrap(), put_row);
        for i in 41..100 {
            assert_eq!(m.key(i), keys[i]);
            assert_eq!(m.row(i).unwrap(), rs[i]);
        }
        // A byte key among words: the leaf holds the bytes of every key.
        let byte_key = Key::B(Key::int(ints[40] + 2).to_bytes());
        let ps = vec![Piece::Run(&l, 0, 41), Piece::Put(&byte_key, &put_row), Piece::Run(&l, 41, 100)];
        let b = Leaf::from_pieces(&schema, &ps);
        assert!(matches!(b.keys(), Keys::B(_)));
        assert_eq!(b.len(), 101);
        assert_eq!(b.key(41), byte_key);
        assert_eq!(b.key(42), Key::B(keys[41].to_bytes()));
        assert_eq!(b.row(42).unwrap(), rs[41]);
    }

    #[test]
    fn byte_keys() {
        let schema = vec![ColType::Int];
        let keys: Vec<Key> =
            [&b""[..], b"\x00", b"a", b"a\x00", b"ab", b"b"].iter().map(|k| Key::B(k.to_vec())).collect();
        let rs: Vec<Vec<Value>> = (0..keys.len() as i64).map(|i| vec![Value::Int(i)]).collect();
        let l = Leaf::from_rows(&schema, &keys, &rs);
        assert_eq!(all_keys(&l), keys);
        assert!(matches!(l.keys(), Keys::B(_)));
        let probe = Key::B(b"a".to_vec());
        assert_eq!(lower_bound(&keys, 0, keys.len(), &probe), 2);
        assert_eq!(upper_bound(&keys, 0, keys.len(), &probe), 3);
        assert_eq!(lower_bound(&keys, 0, keys.len(), &Key::empty()), 0);
        assert_eq!(upper_bound(&keys, 0, keys.len(), &Key::empty()), 1);
        let ks = l.keys();
        assert_eq!(ks.lower_bound(0, ks.len(), &probe), 2);
        assert_eq!(ks.upper_bound(0, ks.len(), &probe), 3);
        assert!(ks.same_at(2, &probe));
        assert!(!ks.same_at(3, &probe));
    }

    #[test]
    fn binary_searches() {
        let ints: Vec<i64> = vec![-7, -3, 0, 4, 9, 20];
        let v: Vec<Key> = ints.iter().map(|k| Key::int(*k)).collect();
        for k in -10..25 {
            let lb = lower_bound(&v, 0, v.len(), &Key::int(k));
            let ub = upper_bound(&v, 0, v.len(), &Key::int(k));
            assert_eq!(lb, ints.iter().filter(|x| **x < k).count());
            assert_eq!(ub, ints.iter().filter(|x| **x <= k).count());
        }
        assert_eq!(lower_bound(&v, 2, 4, &Key::int(100)), 4);
        assert_eq!(upper_bound(&v, 2, 4, &Key::int(-100)), 2);
        assert_eq!(lower_bound(&v, 0, v.len(), &Key::empty()), 0);
        // The same searches on the words of a leaf, with word and byte probes.
        let rs: Vec<Vec<Value>> = ints.iter().map(|i| vec![Value::Int(*i)]).collect();
        let l = Leaf::from_rows(&[ColType::Int], &v, &rs);
        let ks = l.keys();
        assert!(matches!(ks, Keys::W(_)));
        for k in -10..25 {
            let probes = [Key::int(k), Key::B(Key::int(k).to_bytes())];
            for p in &probes {
                assert_eq!(ks.lower_bound(0, ks.len(), p), lower_bound(&v, 0, v.len(), p));
                assert_eq!(ks.upper_bound(0, ks.len(), p), upper_bound(&v, 0, v.len(), p));
                let i = ks.lower_bound(0, ks.len(), p);
                assert_eq!(i < ks.len() && ks.same_at(i, p), ints.contains(&k));
            }
        }
        assert_eq!(ks.lower_bound(2, 4, &Key::int(100)), 4);
        assert_eq!(ks.upper_bound(2, 4, &Key::int(-100)), 2);
        assert_eq!(ks.lower_bound(0, ks.len(), &Key::empty()), 0);
        assert_eq!(ks.upper_bound(0, ks.len(), &Key::empty()), 0);
        assert_eq!(ks.lower_bound(0, ks.len(), &Key::B(vec![0xff; 9])), ks.len());
    }
}
