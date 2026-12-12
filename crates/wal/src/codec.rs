//! Canonical binary encoding of epoch records. All integers little-endian;
//! all lengths are u64. Decoding is the exact inverse of encoding (it rejects
//! every byte string that is not the encoding of some record).
/// The key of a logged write.
pub use clank_spec::Key;
use clank_spec::*;
use vstd::bytes::*;
use vstd::prelude::*;
use vstd::slice::*;

pub mod cursor;

/// Little-endian round-trip facts, as broadcast lemmas. They live in their own
/// module because a module-level `broadcast use` must not cover the lemmas'
/// own definitions.
pub mod le {
    // Used only by ghost code, which rustc builds erase.
    #[cfg(verus_keep_ghost)]
    use vstd::bytes::*;
    use vstd::prelude::*;

    verus! {

    pub broadcast proof fn lemma_u32_le(x: u32)
        ensures
            (#[trigger] spec_u32_to_le_bytes(x)).len() == 4,
            spec_u32_from_le_bytes(spec_u32_to_le_bytes(x)) == x,
    {
        lemma_auto_spec_u32_to_from_le_bytes();
        assert(spec_u32_to_le_bytes(x).len() == 4);
    }

    pub broadcast proof fn lemma_u64_le(x: u64)
        ensures
            (#[trigger] spec_u64_to_le_bytes(x)).len() == 8,
            spec_u64_from_le_bytes(spec_u64_to_le_bytes(x)) == x,
    {
        lemma_auto_spec_u64_to_from_le_bytes();
    }

    pub broadcast group group_le {
        lemma_u32_le,
        lemma_u64_le,
    }

    } // verus!
}

verus! {

/// A logged operation. A write keeps its key's shape: a `Key::W` decodes
/// back to a `Key::W`, and a `Key::B` to a `Key::B` (`LogKeyV`).
pub enum LogOp {
    CreateTable(TableDef),
    DropTable { table: u32 },
    Put { table: u32, key: Key, row: Vec<Value> },
    Del { table: u32, key: Key },
}

/// The view of a logged key: its shape and its value. Two keys with the
/// same bytes (`key_bytes`) and different shapes are different logged keys,
/// so a key decodes to the shape it was encoded from.
pub ghost enum LogKeyV {
    W(u64),
    B(Seq<u8>),
}

pub ghost enum LogOpV {
    CreateTable(TableDefV),
    DropTable(u32),
    Put(u32, LogKeyV, Seq<Val>),
    Del(u32, LogKeyV),
}

/// A key with its shape.
pub open spec fn log_key(k: Key) -> LogKeyV {
    match k {
        Key::W(w) => LogKeyV::W(w),
        Key::B(v) => LogKeyV::B(v@),
    }
}

/// The bytes of a logged key: the view of the key it is
/// (`lemma_log_key_bytes`).
pub open spec fn key_bytes(k: LogKeyV) -> Seq<u8> {
    match k {
        LogKeyV::W(w) => be_bytes(8, w as nat),
        LogKeyV::B(v) => v,
    }
}

pub proof fn lemma_log_key_bytes(k: Key)
    ensures
        key_bytes(log_key(k)) == k@,
{
    match k {
        Key::W(_) => {},
        Key::B(_) => {},
    }
}

impl View for LogOp {
    type V = LogOpV;

    open spec fn view(&self) -> LogOpV {
        match self {
            LogOp::CreateTable(t) => LogOpV::CreateTable(t@),
            LogOp::DropTable { table } => LogOpV::DropTable(*table),
            LogOp::Put { table, key, row } => LogOpV::Put(*table, log_key(*key), row.deep_view()),
            LogOp::Del { table, key } => LogOpV::Del(*table, log_key(*key)),
        }
    }
}

impl DeepView for LogOp {
    type V = LogOpV;

    open spec fn deep_view(&self) -> LogOpV {
        self@
    }
}

/// Everything committed in one epoch, in apply order.
pub struct EpochRecord {
    pub epoch: u64,
    pub ops: Vec<LogOp>,
}

pub type RecordV = (u64, Seq<LogOpV>);

impl View for EpochRecord {
    type V = RecordV;

    open spec fn view(&self) -> RecordV {
        (self.epoch, self.ops.deep_view())
    }
}

pub open spec fn records_view(s: Seq<EpochRecord>) -> Seq<RecordV> {
    s.map_values(|r: EpochRecord| r@)
}

// ---------------------------------------------------------------- encoding

pub open spec fn enc_u32(x: u32) -> Seq<u8> {
    spec_u32_to_le_bytes(x)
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

pub open spec fn enc_i64(x: i64) -> Seq<u8> {
    spec_u64_to_le_bytes(i64_bits(x))
}

pub open spec fn len_ok(n: nat) -> bool {
    n <= u64::MAX
}

pub open spec fn enc_len(n: nat) -> Seq<u8> {
    enc_u64(n as u64)
}

pub open spec fn enc_bytes(b: Seq<u8>) -> Seq<u8> {
    enc_len(b.len()) + b
}

pub open spec fn enc_val(v: Val) -> Seq<u8> {
    match v {
        Val::Null => seq![0u8],
        Val::Int(i) => seq![1u8] + enc_i64(i),
        Val::Text(t) => seq![2u8] + enc_bytes(t),
        Val::Bool(b) => seq![3u8, if b { 1u8 } else { 0u8 }],
    }
}

pub open spec fn enc_vals(r: Seq<Val>) -> Seq<u8>
    decreases r.len(),
{
    if r.len() == 0 {
        Seq::empty()
    } else {
        enc_vals(r.drop_last()) + enc_val(r.last())
    }
}

pub open spec fn enc_row(r: Seq<Val>) -> Seq<u8> {
    enc_len(r.len()) + enc_vals(r)
}

pub open spec fn enc_coltype(t: ColType) -> Seq<u8> {
    match t {
        ColType::Int => seq![0u8],
        ColType::Text => seq![1u8],
    }
}

pub open spec fn enc_coldef(c: ColDefV) -> Seq<u8> {
    enc_bytes(c.0) + enc_coltype(c.1) + seq![if c.2 { 1u8 } else { 0u8 }]
}

pub open spec fn enc_coldefs(s: Seq<ColDefV>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        enc_coldefs(s.drop_last()) + enc_coldef(s.last())
    }
}

/// A list of `u32`s, without its length.
pub open spec fn enc_u32s(s: Seq<u32>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        enc_u32s(s.drop_last()) + enc_u32(s.last())
    }
}

/// The primary key columns: their count, then their positions.
pub open spec fn enc_pk(pk: Seq<u32>) -> Seq<u8> {
    enc_len(pk.len()) + enc_u32s(pk)
}

/// The end of a definition: its key columns, the table an index is on (0
/// for a table), and whether the index is unique.
pub open spec fn enc_tail(pk: Seq<u32>, on: u32, unique: bool) -> Seq<u8> {
    enc_pk(pk) + enc_u32(on) + seq![flag_byte(unique)]
}

pub open spec fn enc_tabledef(t: TableDefV) -> Seq<u8> {
    enc_u32(t.0) + enc_bytes(t.1) + enc_len(t.2.len()) + enc_coldefs(t.2) + enc_tail(t.3, t.4, t.5)
}

/// A key: a tag, then for a word (tag 0) its 8 bytes, for a byte string
/// (tag 1) its length and its bytes.
pub open spec fn enc_lkey(k: LogKeyV) -> Seq<u8> {
    match k {
        LogKeyV::W(w) => seq![0u8] + enc_u64(w),
        LogKeyV::B(v) => seq![1u8] + enc_bytes(v),
    }
}

pub open spec fn enc_op(op: LogOpV) -> Seq<u8> {
    match op {
        LogOpV::CreateTable(t) => seq![1u8] + enc_tabledef(t),
        LogOpV::DropTable(t) => seq![2u8] + enc_u32(t),
        LogOpV::Put(t, k, r) => seq![3u8] + enc_u32(t) + enc_lkey(k) + enc_row(r),
        LogOpV::Del(t, k) => seq![4u8] + enc_u32(t) + enc_lkey(k),
    }
}

pub open spec fn enc_ops(s: Seq<LogOpV>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        enc_ops(s.drop_last()) + enc_op(s.last())
    }
}

pub open spec fn enc_record(r: RecordV) -> Seq<u8> {
    enc_u64(r.0) + enc_len(r.1.len()) + enc_ops(r.1)
}

// ------------------------------------------------------------ encodability

pub open spec fn val_encodable(v: Val) -> bool {
    match v {
        Val::Text(t) => len_ok(t.len()),
        _ => true,
    }
}

pub open spec fn row_encodable(r: Seq<Val>) -> bool {
    len_ok(r.len()) && forall|i: int| 0 <= i < r.len() ==> val_encodable(#[trigger] r[i])
}

pub open spec fn tabledef_encodable(t: TableDefV) -> bool {
    len_ok(t.1.len()) && len_ok(t.2.len()) && (forall|i: int|
        0 <= i < t.2.len() ==> len_ok((#[trigger] t.2[i]).0.len())) && len_ok(t.3.len())
}

pub open spec fn lkey_encodable(k: LogKeyV) -> bool {
    match k {
        LogKeyV::B(v) => len_ok(v.len()),
        LogKeyV::W(_) => true,
    }
}

pub open spec fn op_encodable(op: LogOpV) -> bool {
    match op {
        LogOpV::CreateTable(t) => tabledef_encodable(t),
        LogOpV::Put(_, k, r) => lkey_encodable(k) && row_encodable(r),
        LogOpV::Del(_, k) => lkey_encodable(k),
        _ => true,
    }
}

pub open spec fn record_encodable(r: RecordV) -> bool {
    len_ok(r.1.len()) && forall|i: int| 0 <= i < r.1.len() ==> op_encodable(#[trigger] r.1[i])
}

// ------------------------------------------------------ byte-level lemmas

/// `e` occurs in `b` at offset `p`.
pub open spec fn prefix_at(b: Seq<u8>, p: int, e: Seq<u8>) -> bool {
    0 <= p && p + e.len() <= b.len() && b.subrange(p, p + e.len()) == e
}

broadcast use le::group_le;

/// An occurrence of `x + y` is an occurrence of `x` followed by one of `y`.
pub proof fn lemma_prefix_cat(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>)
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

pub proof fn lemma_prefix_byte(b: Seq<u8>, p: int, t: u8)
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

pub proof fn lemma_prefix_first(b: Seq<u8>, p: int, x: Seq<u8>)
    requires
        prefix_at(b, p, x),
        x.len() > 0,
    ensures
        b[p] == x[0],
{
    assert(b.subrange(p, p + x.len())[0] == x[0]);
}

/// An occurrence of the whole input at offset 0.
pub proof fn lemma_prefix_whole(b: Seq<u8>)
    ensures
        prefix_at(b, 0, b),
{
    assert(b.subrange(0, b.len() as int) =~= b);
}

// ------------------------------------------------- exec little-endian I/O

/// Little-endian bytes of `x`.
pub fn u32_le(x: u32) -> (a: [u8; 4])
    ensures
        a@ == spec_u32_to_le_bytes(x),
{
    proof {
        lemma_auto_spec_u32_to_from_le_bytes();
    }
    let a: [u8; 4] = [
        (x & 0xff) as u8,
        ((x >> 8) & 0xff) as u8,
        ((x >> 16) & 0xff) as u8,
        ((x >> 24) & 0xff) as u8,
    ];
    if u32::from_le_bytes(a) == x {
        // spec_u32_to_le_bytes(x) == spec_u32_to_le_bytes(spec_u32_from_le_bytes(a@)) == a@
        a
    } else {
        // Unreachable: `a` is the little-endian encoding of `x`. vstd keeps
        // `spec_u32_to_le_bytes` closed, so the verifier only sees this through
        // the round trip above. This branch keeps the function total without a
        // trusted assumption; the optimizer folds the comparison away.
        let v = u32_to_le_bytes(x);
        let a2: [u8; 4] = [v[0], v[1], v[2], v[3]];
        assert(a2@ =~= v@);
        a2
    }
}

pub fn push_u32(out: &mut Vec<u8>, x: u32)
    ensures
        final(out)@ == old(out)@ + spec_u32_to_le_bytes(x),
{
    let a = u32_le(x);
    out.extend_from_slice(a.as_slice());
    assert(out@ =~= old(out)@ + a@);
}

pub fn push_u64(out: &mut Vec<u8>, x: u64)
    ensures
        final(out)@ == old(out)@ + spec_u64_to_le_bytes(x),
{
    proof {
        spec_u64_to_le_bytes_to_open(x);
    }
    // One copy of eight bytes, not eight pushes.
    let a: [u8; 8] = [
        (x & 0xff) as u8,
        ((x >> 8) & 0xff) as u8,
        ((x >> 16) & 0xff) as u8,
        ((x >> 24) & 0xff) as u8,
        ((x >> 32) & 0xff) as u8,
        ((x >> 40) & 0xff) as u8,
        ((x >> 48) & 0xff) as u8,
        ((x >> 56) & 0xff) as u8,
    ];
    out.extend_from_slice(a.as_slice());
    assert(out@ =~= old(out)@ + spec_u64_to_le_bytes(x));
}

pub fn push_len(out: &mut Vec<u8>, n: usize)
    ensures
        final(out)@ == old(out)@ + enc_len(n as nat),
        len_ok(n as nat),
{
    push_u64(out, n as u64);
}

pub fn push_bytes(out: &mut Vec<u8>, b: &[u8])
    ensures
        final(out)@ == old(out)@ + enc_bytes(b@),
        len_ok(b@.len()),
{
    push_len(out, b.len());
    out.extend_from_slice(b);
    assert(out@ =~= old(out)@ + enc_bytes(b@));
}

/// Reads a little-endian u32 at `p`.
pub fn read_u32(b: &[u8], p: usize) -> (r: Option<(u32, usize)>)
    ensures
        r is None <==> p + 4 > b@.len(),
        r matches Some((x, q)) ==> q == p + 4 && prefix_at(b@, p as int, spec_u32_to_le_bytes(x)),
{
    proof {
        lemma_auto_spec_u32_to_from_le_bytes();
    }
    if p > b.len() || b.len() - p < 4 {
        return None;
    }
    let x = u32_from_le_bytes(slice_subrange(b, p, p + 4));
    assert(spec_u32_to_le_bytes(x) == b@.subrange(p as int, p + 4));
    Some((x, p + 4))
}

/// Reads a little-endian u64 at `p`.
pub fn read_u64(b: &[u8], p: usize) -> (r: Option<(u64, usize)>)
    ensures
        r is None <==> p + 8 > b@.len(),
        r matches Some((x, q)) ==> q == p + 8 && prefix_at(b@, p as int, spec_u64_to_le_bytes(x)),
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

/// Reads a length at `p` and checks that at least that many bytes follow it
/// (every element of an encoded list or byte string takes at least one byte,
/// so a larger count can never be the start of a valid encoding).
pub fn read_len(b: &[u8], p: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((n, q)) ==> q == p + 8 && n + q <= b@.len() && prefix_at(
            b@,
            p as int,
            enc_len(n as nat),
        ),
        r is None ==> forall|m: nat|
            len_ok(m) && #[trigger] prefix_at(b@, p as int, enc_len(m)) ==> p + 8 + m > b@.len(),
{
    match read_u64(b, p) {
        None => None,
        Some((x, q)) => {
            if x > (b.len() - q) as u64 {
                proof {
                    assert forall|m: nat|
                        len_ok(m) && #[trigger] prefix_at(b@, p as int, enc_len(m)) implies p + 8
                        + m > b@.len() by {
                        assert(spec_u64_to_le_bytes(x) == spec_u64_to_le_bytes(m as u64));
                    }
                }
                None
            } else {
                let n = x as usize;
                assert(enc_len(n as nat) == spec_u64_to_le_bytes(x));
                Some((n, q))
            }
        },
    }
}

/// Reads a flag byte (0 or 1) at `p`.
pub fn read_flag(b: &[u8], p: usize) -> (r: Option<(bool, usize)>)
    ensures
        r is None <==> !(p < b@.len() && (b@[p as int] == 0 || b@[p as int] == 1)),
        r matches Some((x, q)) ==> q == p + 1 && b@[p as int] == (if x {
            1u8
        } else {
            0u8
        }),
{
    if p >= b.len() {
        None
    } else if b[p] == 0 {
        Some((false, p + 1))
    } else if b[p] == 1 {
        Some((true, p + 1))
    } else {
        None
    }
}

pub fn i64_to_bits(k: i64) -> (r: u64)
    ensures
        r == i64_bits(k),
{
    if k >= 0 {
        k as u64
    } else {
        u64::MAX - ((-(k + 1)) as u64)
    }
}

pub fn bits_to_i64(u: u64) -> (r: i64)
    ensures
        i64_bits(r) == u,
{
    if u <= i64::MAX as u64 {
        u as i64
    } else {
        -((u64::MAX - u) as i64) - 1
    }
}

pub proof fn lemma_i64_bits_inj(a: i64, b: i64)
    requires
        i64_bits(a) == i64_bits(b),
    ensures
        a == b,
{
}

pub proof fn lemma_prefix_eq(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>)
    ensures
        prefix_at(b, p, x) && prefix_at(b, p, y) && x.len() == y.len() ==> x == y,
{
}

pub proof fn lemma_prefix_cat3(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>, z: Seq<u8>)
    ensures
        prefix_at(b, p, x + y + z) <==> (prefix_at(b, p, x) && prefix_at(b, p + x.len(), y)
            && prefix_at(b, p + x.len() + y.len(), z)),
{
    lemma_prefix_cat(b, p, x + y, z);
    lemma_prefix_cat(b, p, x, y);
}

pub proof fn lemma_prefix_cat4(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>, z: Seq<u8>, w: Seq<u8>)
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

pub proof fn lemma_prefix_cat5(
    b: Seq<u8>,
    p: int,
    x: Seq<u8>,
    y: Seq<u8>,
    z: Seq<u8>,
    w: Seq<u8>,
    v: Seq<u8>,
)
    ensures
        prefix_at(b, p, x + y + z + w + v) <==> (prefix_at(b, p, x) && prefix_at(b, p + x.len(), y)
            && prefix_at(b, p + x.len() + y.len(), z) && prefix_at(
            b,
            p + x.len() + y.len() + z.len(),
            w,
        ) && prefix_at(b, p + x.len() + y.len() + z.len() + w.len(), v)),
{
    lemma_prefix_cat(b, p, x + y + z + w, v);
    lemma_prefix_cat4(b, p, x, y, z, w);
}

// ------------------------------------------------------------ list lemmas

pub open spec fn vals_ok(s: Seq<Val>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> val_encodable(#[trigger] s[i])
}

pub open spec fn coldefs_ok(s: Seq<ColDefV>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> len_ok((#[trigger] s[i]).0.len())
}

pub open spec fn ops_ok(s: Seq<LogOpV>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> op_encodable(#[trigger] s[i])
}

pub proof fn lemma_vals_snoc(s: Seq<Val>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        enc_vals(s.take(i + 1)) == enc_vals(s.take(i)) + enc_val(s[i]),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

pub proof fn lemma_vals_len(s: Seq<Val>)
    ensures
        enc_vals(s).len() >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_vals_len(s.drop_last());
        lemma_val_tag(s.last());
    }
}

pub proof fn lemma_vals_prefix(b: Seq<u8>, p: int, s: Seq<Val>, i: int)
    requires
        prefix_at(b, p, enc_vals(s)),
        0 <= i <= s.len(),
    ensures
        prefix_at(b, p, enc_vals(s.take(i))),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_prefix_cat(b, p, enc_vals(s.drop_last()), enc_val(s.last()));
        lemma_vals_prefix(b, p, s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

/// Element `i` of an encoded list sits right after the first `i` elements.
pub proof fn lemma_vals_step(b: Seq<u8>, p: int, s: Seq<Val>, i: int)
    requires
        prefix_at(b, p, enc_vals(s)),
        0 <= i < s.len(),
    ensures
        enc_vals(s.take(i + 1)) == enc_vals(s.take(i)) + enc_val(s[i]),
        prefix_at(b, p + enc_vals(s.take(i)).len(), enc_val(s[i])),
{
    lemma_vals_prefix(b, p, s, i + 1);
    lemma_vals_snoc(s, i);
    lemma_prefix_cat(b, p, enc_vals(s.take(i)), enc_val(s[i]));
}

pub proof fn lemma_coldefs_snoc(s: Seq<ColDefV>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        enc_coldefs(s.take(i + 1)) == enc_coldefs(s.take(i)) + enc_coldef(s[i]),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

pub proof fn lemma_coldefs_len(s: Seq<ColDefV>)
    ensures
        enc_coldefs(s).len() >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_coldefs_len(s.drop_last());
    }
}

pub proof fn lemma_coldefs_prefix(b: Seq<u8>, p: int, s: Seq<ColDefV>, i: int)
    requires
        prefix_at(b, p, enc_coldefs(s)),
        0 <= i <= s.len(),
    ensures
        prefix_at(b, p, enc_coldefs(s.take(i))),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_prefix_cat(b, p, enc_coldefs(s.drop_last()), enc_coldef(s.last()));
        lemma_coldefs_prefix(b, p, s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

pub proof fn lemma_coldefs_step(b: Seq<u8>, p: int, s: Seq<ColDefV>, i: int)
    requires
        prefix_at(b, p, enc_coldefs(s)),
        0 <= i < s.len(),
    ensures
        enc_coldefs(s.take(i + 1)) == enc_coldefs(s.take(i)) + enc_coldef(s[i]),
        prefix_at(b, p + enc_coldefs(s.take(i)).len(), enc_coldef(s[i])),
{
    lemma_coldefs_prefix(b, p, s, i + 1);
    lemma_coldefs_snoc(s, i);
    lemma_prefix_cat(b, p, enc_coldefs(s.take(i)), enc_coldef(s[i]));
}

pub proof fn lemma_u32s_snoc(s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        enc_u32s(s.take(i + 1)) == enc_u32s(s.take(i)) + enc_u32(s[i]),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

pub proof fn lemma_u32s_len(s: Seq<u32>)
    ensures
        enc_u32s(s).len() == 4 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_u32s_len(s.drop_last());
    }
}

pub proof fn lemma_u32s_prefix(b: Seq<u8>, p: int, s: Seq<u32>, i: int)
    requires
        prefix_at(b, p, enc_u32s(s)),
        0 <= i <= s.len(),
    ensures
        prefix_at(b, p, enc_u32s(s.take(i))),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_prefix_cat(b, p, enc_u32s(s.drop_last()), enc_u32(s.last()));
        lemma_u32s_prefix(b, p, s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

pub proof fn lemma_u32s_step(b: Seq<u8>, p: int, s: Seq<u32>, i: int)
    requires
        prefix_at(b, p, enc_u32s(s)),
        0 <= i < s.len(),
    ensures
        enc_u32s(s.take(i + 1)) == enc_u32s(s.take(i)) + enc_u32(s[i]),
        prefix_at(b, p + enc_u32s(s.take(i)).len(), enc_u32(s[i])),
{
    lemma_u32s_prefix(b, p, s, i + 1);
    lemma_u32s_snoc(s, i);
    lemma_prefix_cat(b, p, enc_u32s(s.take(i)), enc_u32(s[i]));
}

pub proof fn lemma_ops_snoc(s: Seq<LogOpV>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        enc_ops(s.take(i + 1)) == enc_ops(s.take(i)) + enc_op(s[i]),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

pub proof fn lemma_ops_len(s: Seq<LogOpV>)
    ensures
        enc_ops(s).len() >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_ops_len(s.drop_last());
        lemma_op_tag(s.last());
    }
}

pub proof fn lemma_ops_prefix(b: Seq<u8>, p: int, s: Seq<LogOpV>, i: int)
    requires
        prefix_at(b, p, enc_ops(s)),
        0 <= i <= s.len(),
    ensures
        prefix_at(b, p, enc_ops(s.take(i))),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_prefix_cat(b, p, enc_ops(s.drop_last()), enc_op(s.last()));
        lemma_ops_prefix(b, p, s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

pub proof fn lemma_ops_step(b: Seq<u8>, p: int, s: Seq<LogOpV>, i: int)
    requires
        prefix_at(b, p, enc_ops(s)),
        0 <= i < s.len(),
    ensures
        enc_ops(s.take(i + 1)) == enc_ops(s.take(i)) + enc_op(s[i]),
        prefix_at(b, p + enc_ops(s.take(i)).len(), enc_op(s[i])),
{
    lemma_ops_prefix(b, p, s, i + 1);
    lemma_ops_snoc(s, i);
    lemma_prefix_cat(b, p, enc_ops(s.take(i)), enc_op(s[i]));
}

// ------------------------------------------------- per-production splits

pub open spec fn val_tag(w: Val) -> u8 {
    match w {
        Val::Null => 0,
        Val::Int(_) => 1,
        Val::Text(_) => 2,
        Val::Bool(_) => 3,
    }
}

pub open spec fn flag_byte(x: bool) -> u8 {
    if x {
        1
    } else {
        0
    }
}

pub proof fn lemma_val_tag(w: Val)
    ensures
        enc_val(w).len() >= 1,
        enc_val(w)[0] == val_tag(w),
{
}

pub proof fn lemma_val_split(b: Seq<u8>, p: int, w: Val)
    requires
        prefix_at(b, p, enc_val(w)),
    ensures
        0 <= p < b.len(),
        b[p] == val_tag(w),
        w matches Val::Int(i) ==> prefix_at(b, p + 1, enc_i64(i)),
        w matches Val::Text(t) ==> prefix_at(b, p + 1, enc_bytes(t)),
        w matches Val::Bool(x) ==> (0 <= p + 1 < b.len() && b[p + 1] == flag_byte(x)),
{
    lemma_val_tag(w);
    lemma_prefix_first(b, p, enc_val(w));
    match w {
        Val::Null => {},
        Val::Int(i) => {
            lemma_prefix_cat(b, p, seq![1u8], enc_i64(i));
        },
        Val::Text(t) => {
            lemma_prefix_cat(b, p, seq![2u8], enc_bytes(t));
        },
        Val::Bool(x) => {
            assert(b.subrange(p, p + 2)[1] == b[p + 1]);
        },
    }
}

pub proof fn lemma_coldef_split(b: Seq<u8>, p: int, w: ColDefV)
    ensures
        prefix_at(b, p, enc_coldef(w)) <==> (prefix_at(b, p, enc_bytes(w.0)) && prefix_at(
            b,
            p + enc_bytes(w.0).len(),
            enc_coltype(w.1),
        ) && prefix_at(b, p + enc_bytes(w.0).len() + 1, seq![flag_byte(w.2)])),
        enc_coltype(w.1).len() == 1,
{
    assert(enc_coltype(w.1).len() == 1);
    assert(seq![if w.2 {
        1u8
    } else {
        0u8
    }] == seq![flag_byte(w.2)]);
    lemma_prefix_cat3(b, p, enc_bytes(w.0), enc_coltype(w.1), seq![flag_byte(w.2)]);
}

pub proof fn lemma_tabledef_split(b: Seq<u8>, p: int, w: TableDefV)
    ensures
        prefix_at(b, p, enc_tabledef(w)) <==> (prefix_at(b, p, enc_u32(w.0)) && prefix_at(
            b,
            p + 4,
            enc_bytes(w.1),
        ) && prefix_at(b, p + 4 + enc_bytes(w.1).len(), enc_len(w.2.len())) && prefix_at(
            b,
            p + 12 + enc_bytes(w.1).len(),
            enc_coldefs(w.2),
        ) && prefix_at(
            b,
            p + 12 + enc_bytes(w.1).len() + enc_coldefs(w.2).len(),
            enc_tail(w.3, w.4, w.5),
        )),
{
    assert(enc_tabledef(w) == enc_u32(w.0) + enc_bytes(w.1) + enc_len(w.2.len()) + enc_coldefs(w.2)
        + enc_tail(w.3, w.4, w.5));
    lemma_prefix_cat5(
        b,
        p,
        enc_u32(w.0),
        enc_bytes(w.1),
        enc_len(w.2.len()),
        enc_coldefs(w.2),
        enc_tail(w.3, w.4, w.5),
    );
}

pub proof fn lemma_tail_split(b: Seq<u8>, p: int, s: Seq<u32>, on: u32, u: bool)
    ensures
        prefix_at(b, p, enc_tail(s, on, u)) <==> (prefix_at(b, p, enc_pk(s)) && prefix_at(
            b,
            p + enc_pk(s).len(),
            enc_u32(on),
        ) && prefix_at(b, p + enc_pk(s).len() + 4, seq![flag_byte(u)])),
{
    lemma_prefix_cat3(b, p, enc_pk(s), enc_u32(on), seq![flag_byte(u)]);
}

pub proof fn lemma_pk_split(b: Seq<u8>, p: int, o: Seq<u32>)
    ensures
        prefix_at(b, p, enc_pk(o)) <==> (prefix_at(b, p, enc_len(o.len())) && prefix_at(
            b,
            p + 8,
            enc_u32s(o),
        )),
{
    lemma_prefix_cat(b, p, enc_len(o.len()), enc_u32s(o));
}

pub open spec fn lkey_tag(k: LogKeyV) -> u8 {
    match k {
        LogKeyV::W(_) => 0,
        LogKeyV::B(_) => 1,
    }
}

pub proof fn lemma_lkey_split(b: Seq<u8>, p: int, k: LogKeyV)
    requires
        prefix_at(b, p, enc_lkey(k)),
    ensures
        0 <= p < b.len(),
        b[p] == lkey_tag(k),
        k matches LogKeyV::W(w) ==> prefix_at(b, p + 1, enc_u64(w)),
        k matches LogKeyV::B(v) ==> prefix_at(b, p + 1, enc_bytes(v)),
{
    assert(enc_lkey(k).len() >= 1 && enc_lkey(k)[0] == lkey_tag(k));
    lemma_prefix_first(b, p, enc_lkey(k));
    match k {
        LogKeyV::W(w) => {
            lemma_prefix_cat(b, p, seq![0u8], enc_u64(w));
        },
        LogKeyV::B(v) => {
            lemma_prefix_cat(b, p, seq![1u8], enc_bytes(v));
        },
    }
}

pub open spec fn op_tag(w: LogOpV) -> u8 {
    match w {
        LogOpV::CreateTable(_) => 1,
        LogOpV::DropTable(_) => 2,
        LogOpV::Put(_, _, _) => 3,
        LogOpV::Del(_, _) => 4,
    }
}

pub proof fn lemma_op_tag(w: LogOpV)
    ensures
        enc_op(w).len() >= 1,
        enc_op(w)[0] == op_tag(w),
{
}

pub proof fn lemma_op_split(b: Seq<u8>, p: int, w: LogOpV)
    requires
        prefix_at(b, p, enc_op(w)),
    ensures
        0 <= p < b.len(),
        b[p] == op_tag(w),
        w matches LogOpV::CreateTable(t) ==> prefix_at(b, p + 1, enc_tabledef(t)),
        w matches LogOpV::DropTable(t) ==> prefix_at(b, p + 1, enc_u32(t)),
        w matches LogOpV::Put(t, k, r) ==> (prefix_at(b, p + 1, enc_u32(t)) && prefix_at(
            b,
            p + 5,
            enc_lkey(k),
        ) && prefix_at(b, p + 5 + enc_lkey(k).len(), enc_row(r))),
        w matches LogOpV::Del(t, k) ==> (prefix_at(b, p + 1, enc_u32(t)) && prefix_at(
            b,
            p + 5,
            enc_lkey(k),
        )),
{
    lemma_op_tag(w);
    lemma_prefix_first(b, p, enc_op(w));
    match w {
        LogOpV::CreateTable(t) => {
            lemma_prefix_cat(b, p, seq![1u8], enc_tabledef(t));
        },
        LogOpV::DropTable(t) => {
            lemma_prefix_cat(b, p, seq![2u8], enc_u32(t));
        },
        LogOpV::Put(t, k, r) => {
            lemma_prefix_cat4(b, p, seq![3u8], enc_u32(t), enc_lkey(k), enc_row(r));
        },
        LogOpV::Del(t, k) => {
            lemma_prefix_cat3(b, p, seq![4u8], enc_u32(t), enc_lkey(k));
        },
    }
}

pub proof fn lemma_record_split(b: Seq<u8>, w: RecordV)
    ensures
        prefix_at(b, 0, enc_record(w)) <==> (prefix_at(b, 0, enc_u64(w.0)) && prefix_at(
            b,
            8,
            enc_len(w.1.len()),
        ) && prefix_at(b, 16, enc_ops(w.1))),
{
    lemma_prefix_cat3(b, 0, enc_u64(w.0), enc_len(w.1.len()), enc_ops(w.1));
}

// ------------------------------------------------------------ injectivity
//
// Two encodable values whose encodings occur at the same offset are equal.
// `decode_record` proves this for the bytes it reads; these lemmas state it
// for ghost code (`lemma_record_inj`).

proof fn lemma_u64_at(b: Seq<u8>, p: int, x: u64, y: u64)
    requires
        prefix_at(b, p, enc_u64(x)),
        prefix_at(b, p, enc_u64(y)),
    ensures
        x == y,
{
    lemma_prefix_eq(b, p, enc_u64(x), enc_u64(y));
}

proof fn lemma_u32_at(b: Seq<u8>, p: int, x: u32, y: u32)
    requires
        prefix_at(b, p, enc_u32(x)),
        prefix_at(b, p, enc_u32(y)),
    ensures
        x == y,
{
    lemma_prefix_eq(b, p, enc_u32(x), enc_u32(y));
}

proof fn lemma_i64_at(b: Seq<u8>, p: int, x: i64, y: i64)
    requires
        prefix_at(b, p, enc_i64(x)),
        prefix_at(b, p, enc_i64(y)),
    ensures
        x == y,
{
    lemma_u64_at(b, p, i64_bits(x), i64_bits(y));
    lemma_i64_bits_inj(x, y);
}

proof fn lemma_len_at(b: Seq<u8>, p: int, x: nat, y: nat)
    requires
        prefix_at(b, p, enc_len(x)),
        prefix_at(b, p, enc_len(y)),
        len_ok(x),
        len_ok(y),
    ensures
        x == y,
{
    lemma_u64_at(b, p, x as u64, y as u64);
}

proof fn lemma_bytes_at(b: Seq<u8>, p: int, x: Seq<u8>, y: Seq<u8>)
    requires
        prefix_at(b, p, enc_bytes(x)),
        prefix_at(b, p, enc_bytes(y)),
        len_ok(x.len()),
        len_ok(y.len()),
    ensures
        x == y,
{
    lemma_prefix_cat(b, p, enc_len(x.len()), x);
    lemma_prefix_cat(b, p, enc_len(y.len()), y);
    lemma_len_at(b, p, x.len(), y.len());
    lemma_prefix_eq(b, p + 8, x, y);
}

proof fn lemma_val_at(b: Seq<u8>, p: int, v: Val, w: Val)
    requires
        prefix_at(b, p, enc_val(v)),
        prefix_at(b, p, enc_val(w)),
        val_encodable(v),
        val_encodable(w),
    ensures
        v == w,
{
    lemma_val_split(b, p, v);
    lemma_val_split(b, p, w);
    match v {
        Val::Int(x) => if let Val::Int(y) = w {
            lemma_i64_at(b, p + 1, x, y);
        },
        Val::Text(x) => if let Val::Text(y) = w {
            lemma_bytes_at(b, p + 1, x, y);
        },
        _ => {},
    }
}

proof fn lemma_vals_at(b: Seq<u8>, p: int, s: Seq<Val>, t: Seq<Val>)
    requires
        prefix_at(b, p, enc_vals(s)),
        prefix_at(b, p, enc_vals(t)),
        s.len() == t.len(),
        vals_ok(s),
        vals_ok(t),
    ensures
        s == t,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        let n = s.len() - 1;
        lemma_prefix_cat(b, p, enc_vals(s.drop_last()), enc_val(s.last()));
        lemma_prefix_cat(b, p, enc_vals(t.drop_last()), enc_val(t.last()));
        assert(vals_ok(s.drop_last())) by {
            assert forall|i: int| 0 <= i < n implies val_encodable(#[trigger] s.drop_last()[i]) by {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        assert(vals_ok(t.drop_last())) by {
            assert forall|i: int| 0 <= i < n implies val_encodable(#[trigger] t.drop_last()[i]) by {
                assert(t.drop_last()[i] == t[i]);
            }
        }
        lemma_vals_at(b, p, s.drop_last(), t.drop_last());
        assert(val_encodable(s[n]) && val_encodable(t[n]));
        lemma_val_at(b, p + enc_vals(s.drop_last()).len(), s.last(), t.last());
        assert(s =~= s.drop_last().push(s.last()));
        assert(t =~= t.drop_last().push(t.last()));
    }
}

proof fn lemma_coldef_at(b: Seq<u8>, p: int, x: ColDefV, y: ColDefV)
    requires
        prefix_at(b, p, enc_coldef(x)),
        prefix_at(b, p, enc_coldef(y)),
        len_ok(x.0.len()),
        len_ok(y.0.len()),
    ensures
        x == y,
{
    lemma_coldef_split(b, p, x);
    lemma_coldef_split(b, p, y);
    lemma_bytes_at(b, p, x.0, y.0);
    let q = p + enc_bytes(x.0).len();
    lemma_prefix_eq(b, q, enc_coltype(x.1), enc_coltype(y.1));
    assert(enc_coltype(x.1)[0] == enc_coltype(y.1)[0]);
    lemma_prefix_byte(b, q + 1, flag_byte(x.2));
    lemma_prefix_byte(b, q + 1, flag_byte(y.2));
}

proof fn lemma_coldefs_at(b: Seq<u8>, p: int, s: Seq<ColDefV>, t: Seq<ColDefV>)
    requires
        prefix_at(b, p, enc_coldefs(s)),
        prefix_at(b, p, enc_coldefs(t)),
        s.len() == t.len(),
        coldefs_ok(s),
        coldefs_ok(t),
    ensures
        s == t,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        let n = s.len() - 1;
        lemma_prefix_cat(b, p, enc_coldefs(s.drop_last()), enc_coldef(s.last()));
        lemma_prefix_cat(b, p, enc_coldefs(t.drop_last()), enc_coldef(t.last()));
        assert(coldefs_ok(s.drop_last())) by {
            assert forall|i: int| 0 <= i < n implies len_ok((#[trigger] s.drop_last()[i]).0.len()) by {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        assert(coldefs_ok(t.drop_last())) by {
            assert forall|i: int| 0 <= i < n implies len_ok((#[trigger] t.drop_last()[i]).0.len()) by {
                assert(t.drop_last()[i] == t[i]);
            }
        }
        lemma_coldefs_at(b, p, s.drop_last(), t.drop_last());
        assert(len_ok(s[n].0.len()) && len_ok(t[n].0.len()));
        lemma_coldef_at(b, p + enc_coldefs(s.drop_last()).len(), s.last(), t.last());
        assert(s =~= s.drop_last().push(s.last()));
        assert(t =~= t.drop_last().push(t.last()));
    }
}

proof fn lemma_u32s_at(b: Seq<u8>, p: int, s: Seq<u32>, t: Seq<u32>)
    requires
        prefix_at(b, p, enc_u32s(s)),
        prefix_at(b, p, enc_u32s(t)),
        s.len() == t.len(),
    ensures
        s == t,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        lemma_prefix_cat(b, p, enc_u32s(s.drop_last()), enc_u32(s.last()));
        lemma_prefix_cat(b, p, enc_u32s(t.drop_last()), enc_u32(t.last()));
        lemma_u32s_at(b, p, s.drop_last(), t.drop_last());
        lemma_u32_at(b, p + enc_u32s(s.drop_last()).len(), s.last(), t.last());
        assert(s =~= s.drop_last().push(s.last()));
        assert(t =~= t.drop_last().push(t.last()));
    }
}

proof fn lemma_pk_at(b: Seq<u8>, p: int, x: Seq<u32>, y: Seq<u32>)
    requires
        prefix_at(b, p, enc_pk(x)),
        prefix_at(b, p, enc_pk(y)),
        len_ok(x.len()),
        len_ok(y.len()),
    ensures
        x == y,
{
    lemma_pk_split(b, p, x);
    lemma_pk_split(b, p, y);
    lemma_len_at(b, p, x.len(), y.len());
    lemma_u32s_at(b, p + 8, x, y);
}

proof fn lemma_lkey_at(b: Seq<u8>, p: int, x: LogKeyV, y: LogKeyV)
    requires
        prefix_at(b, p, enc_lkey(x)),
        prefix_at(b, p, enc_lkey(y)),
        lkey_encodable(x),
        lkey_encodable(y),
    ensures
        x == y,
{
    lemma_lkey_split(b, p, x);
    lemma_lkey_split(b, p, y);
    match x {
        LogKeyV::W(u) => if let LogKeyV::W(v) = y {
            lemma_u64_at(b, p + 1, u, v);
        },
        LogKeyV::B(u) => if let LogKeyV::B(v) = y {
            lemma_bytes_at(b, p + 1, u, v);
        },
    }
}

proof fn lemma_tabledef_at(b: Seq<u8>, p: int, x: TableDefV, y: TableDefV)
    requires
        prefix_at(b, p, enc_tabledef(x)),
        prefix_at(b, p, enc_tabledef(y)),
        tabledef_encodable(x),
        tabledef_encodable(y),
    ensures
        x == y,
{
    lemma_tabledef_split(b, p, x);
    lemma_tabledef_split(b, p, y);
    lemma_u32_at(b, p, x.0, y.0);
    lemma_bytes_at(b, p + 4, x.1, y.1);
    let q = p + 4 + enc_bytes(x.1).len();
    lemma_len_at(b, q, x.2.len(), y.2.len());
    lemma_coldefs_at(b, q + 8, x.2, y.2);
    lemma_tail_at(b, q + 8 + enc_coldefs(x.2).len(), x.3, x.4, x.5, y.3, y.4, y.5);
}

proof fn lemma_tail_at(b: Seq<u8>, p: int, s1: Seq<u32>, o1: u32, u1: bool, s2: Seq<u32>, o2: u32, u2: bool)
    requires
        prefix_at(b, p, enc_tail(s1, o1, u1)),
        prefix_at(b, p, enc_tail(s2, o2, u2)),
        len_ok(s1.len()),
        len_ok(s2.len()),
    ensures
        s1 == s2,
        o1 == o2,
        u1 == u2,
{
    lemma_tail_split(b, p, s1, o1, u1);
    lemma_tail_split(b, p, s2, o2, u2);
    lemma_pk_at(b, p, s1, s2);
    let q = p + enc_pk(s1).len();
    lemma_u32_at(b, q, o1, o2);
    lemma_prefix_byte(b, q + 4, flag_byte(u1));
    lemma_prefix_byte(b, q + 4, flag_byte(u2));
}

proof fn lemma_row_at(b: Seq<u8>, p: int, x: Seq<Val>, y: Seq<Val>)
    requires
        prefix_at(b, p, enc_row(x)),
        prefix_at(b, p, enc_row(y)),
        row_encodable(x),
        row_encodable(y),
    ensures
        x == y,
{
    lemma_prefix_cat(b, p, enc_len(x.len()), enc_vals(x));
    lemma_prefix_cat(b, p, enc_len(y.len()), enc_vals(y));
    lemma_len_at(b, p, x.len(), y.len());
    lemma_vals_at(b, p + 8, x, y);
}

proof fn lemma_op_at(b: Seq<u8>, p: int, x: LogOpV, y: LogOpV)
    requires
        prefix_at(b, p, enc_op(x)),
        prefix_at(b, p, enc_op(y)),
        op_encodable(x),
        op_encodable(y),
    ensures
        x == y,
{
    lemma_op_split(b, p, x);
    lemma_op_split(b, p, y);
    match x {
        LogOpV::CreateTable(s) => if let LogOpV::CreateTable(t) = y {
            lemma_tabledef_at(b, p + 1, s, t);
        },
        LogOpV::DropTable(s) => if let LogOpV::DropTable(t) = y {
            lemma_u32_at(b, p + 1, s, t);
        },
        LogOpV::Put(s, k, r) => if let LogOpV::Put(t, l, q) = y {
            lemma_u32_at(b, p + 1, s, t);
            lemma_lkey_at(b, p + 5, k, l);
            lemma_row_at(b, p + 5 + enc_lkey(k).len(), r, q);
        },
        LogOpV::Del(s, k) => if let LogOpV::Del(t, l) = y {
            lemma_u32_at(b, p + 1, s, t);
            lemma_lkey_at(b, p + 5, k, l);
        },
    }
}

proof fn lemma_ops_at(b: Seq<u8>, p: int, s: Seq<LogOpV>, t: Seq<LogOpV>)
    requires
        prefix_at(b, p, enc_ops(s)),
        prefix_at(b, p, enc_ops(t)),
        s.len() == t.len(),
        ops_ok(s),
        ops_ok(t),
    ensures
        s == t,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= t);
    } else {
        let n = s.len() - 1;
        lemma_prefix_cat(b, p, enc_ops(s.drop_last()), enc_op(s.last()));
        lemma_prefix_cat(b, p, enc_ops(t.drop_last()), enc_op(t.last()));
        assert(ops_ok(s.drop_last())) by {
            assert forall|i: int| 0 <= i < n implies op_encodable(#[trigger] s.drop_last()[i]) by {
                assert(s.drop_last()[i] == s[i]);
            }
        }
        assert(ops_ok(t.drop_last())) by {
            assert forall|i: int| 0 <= i < n implies op_encodable(#[trigger] t.drop_last()[i]) by {
                assert(t.drop_last()[i] == t[i]);
            }
        }
        lemma_ops_at(b, p, s.drop_last(), t.drop_last());
        assert(op_encodable(s[n]) && op_encodable(t[n]));
        lemma_op_at(b, p + enc_ops(s.drop_last()).len(), s.last(), t.last());
        assert(s =~= s.drop_last().push(s.last()));
        assert(t =~= t.drop_last().push(t.last()));
    }
}

/// THE ENCODING IS INJECTIVE: two encodable records with one encoding are
/// the same record.
pub proof fn lemma_record_inj(x: RecordV, y: RecordV)
    requires
        record_encodable(x),
        record_encodable(y),
        enc_record(x) == enc_record(y),
    ensures
        x == y,
{
    let b = enc_record(x);
    lemma_prefix_whole(b);
    lemma_record_split(b, x);
    lemma_record_split(b, y);
    lemma_u64_at(b, 0, x.0, y.0);
    lemma_len_at(b, 8, x.1.len(), y.1.len());
    assert(ops_ok(x.1) && ops_ok(y.1));
    lemma_ops_at(b, 16, x.1, y.1);
}

// ---------------------------------------------------------------- encoder

fn encode_val(v: &Value, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_val(v@),
        val_encodable(v@),
{
    let ghost o = out@;
    match v {
        Value::Null => {
            out.push(0u8);
            assert(out@ =~= o + enc_val(v@));
        },
        Value::Int(i) => {
            out.push(1u8);
            push_u64(out, i64_to_bits(*i));
            assert(out@ =~= o + enc_val(v@));
        },
        Value::Text(t) => {
            out.push(2u8);
            push_bytes(out, t.as_slice());
            assert(out@ =~= o + enc_val(v@));
        },
        Value::Bool(x) => {
            out.push(3u8);
            out.push(if *x {
                1u8
            } else {
                0u8
            });
            assert(out@ =~= o + enc_val(v@));
        },
    }
}

fn encode_row(row: &Vec<Value>, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_row(row.deep_view()),
        row_encodable(row.deep_view()),
{
    let ghost dv = row.deep_view();
    push_len(out, row.len());
    let ghost o = out@;
    let mut i: usize = 0;
    while i < row.len()
        invariant
            dv == row.deep_view(),
            dv.len() == row@.len(),
            i <= row@.len(),
            o == old(out)@ + enc_len(dv.len()),
            out@ == o + enc_vals(dv.take(i as int)),
            forall|j: int| 0 <= j < i ==> val_encodable(#[trigger] dv[j]),
        decreases row@.len() - i,
    {
        encode_val(&row[i], out);
        proof {
            lemma_vals_snoc(dv, i as int);
        }
        assert(out@ =~= o + enc_vals(dv.take(i + 1)));
        i += 1;
    }
    assert(dv.take(i as int) =~= dv);
    assert(out@ =~= old(out)@ + enc_row(dv));
}

fn encode_coldef(c: &ColDef, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_coldef(c@),
        len_ok(c@.0.len()),
{
    let ghost o = out@;
    push_bytes(out, c.name.as_slice());
    let t: u8 = match c.ty {
        ColType::Int => 0u8,
        ColType::Text => 1u8,
    };
    assert(seq![t] == enc_coltype(c.ty));
    out.push(t);
    out.push(if c.not_null {
        1u8
    } else {
        0u8
    });
    assert(out@ =~= o + enc_coldef(c@));
}

/// Append the encoding of the key `k`. A word key is copied without an
/// allocation.
fn encode_key(k: &Key, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_lkey(log_key(*k)),
        lkey_encodable(log_key(*k)),
{
    let ghost o = out@;
    match k {
        Key::W(w) => {
            out.push(0u8);
            push_u64(out, *w);
            assert(out@ =~= o + enc_lkey(log_key(*k)));
        },
        Key::B(v) => {
            out.push(1u8);
            push_bytes(out, v.as_slice());
            assert(out@ =~= o + enc_lkey(log_key(*k)));
        },
    }
}

/// Append the encoding of the primary key columns `pk`.
fn encode_pk(pk: &Vec<u32>, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_pk(pk@),
        len_ok(pk@.len()),
{
    push_len(out, pk.len());
    let ghost o = out@;
    let mut i: usize = 0;
    assert(pk@.take(0) =~= Seq::<u32>::empty());
    assert(enc_u32s(pk@.take(0)) =~= Seq::<u8>::empty());
    assert(out@ =~= o + enc_u32s(pk@.take(0)));
    while i < pk.len()
        invariant
            i <= pk@.len(),
            len_ok(pk@.len()),
            o == old(out)@ + enc_len(pk@.len()),
            out@ == o + enc_u32s(pk@.take(i as int)),
        decreases pk@.len() - i,
    {
        push_u32(out, pk[i]);
        proof {
            lemma_u32s_snoc(pk@, i as int);
        }
        assert(out@ =~= o + enc_u32s(pk@.take(i + 1)));
        i += 1;
    }
    assert(pk@.take(i as int) =~= pk@);
    assert(out@ =~= old(out)@ + enc_pk(pk@));
}

fn encode_tabledef(t: &TableDef, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_tabledef(t@),
        tabledef_encodable(t@),
{
    let ghost dv = t.cols.deep_view();
    push_u32(out, t.id);
    push_bytes(out, t.name.as_slice());
    push_len(out, t.cols.len());
    let ghost o = out@;
    let mut i: usize = 0;
    while i < t.cols.len()
        invariant
            dv == t.cols.deep_view(),
            dv.len() == t.cols@.len(),
            i <= t.cols@.len(),
            len_ok(t.name@.len()),
            o == old(out)@ + enc_u32(t.id) + enc_bytes(t.name@) + enc_len(dv.len()),
            out@ == o + enc_coldefs(dv.take(i as int)),
            forall|j: int| 0 <= j < i ==> len_ok((#[trigger] dv[j]).0.len()),
        decreases t.cols@.len() - i,
    {
        encode_coldef(&t.cols[i], out);
        proof {
            lemma_coldefs_snoc(dv, i as int);
        }
        assert(out@ =~= o + enc_coldefs(dv.take(i + 1)));
        i += 1;
    }
    assert(dv.take(i as int) =~= dv);
    encode_pk(&t.pk, out);
    push_u32(out, t.on);
    out.push(if t.unique {
        1u8
    } else {
        0u8
    });
    assert(out@ =~= old(out)@ + enc_tabledef(t@));
}

fn encode_op(op: &LogOp, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_op(op@),
        op_encodable(op@),
{
    let ghost o = out@;
    match op {
        LogOp::CreateTable(t) => {
            out.push(1u8);
            encode_tabledef(t, out);
            assert(out@ =~= o + enc_op(op@));
        },
        LogOp::DropTable { table } => {
            out.push(2u8);
            push_u32(out, *table);
            assert(out@ =~= o + enc_op(op@));
        },
        LogOp::Put { table, key, row } => {
            out.push(3u8);
            push_u32(out, *table);
            encode_key(key, out);
            encode_row(row, out);
            assert(out@ =~= o + enc_op(op@));
        },
        LogOp::Del { table, key } => {
            out.push(4u8);
            push_u32(out, *table);
            encode_key(key, out);
            assert(out@ =~= o + enc_op(op@));
        },
    }
}

/// Append the encoding of `r` to `out`.
pub fn encode_record(r: &EpochRecord, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_record(r@),
        record_encodable(r@),
{
    let ghost dv = r.ops.deep_view();
    push_u64(out, r.epoch);
    push_len(out, r.ops.len());
    let ghost o = out@;
    let mut i: usize = 0;
    while i < r.ops.len()
        invariant
            dv == r.ops.deep_view(),
            dv.len() == r.ops@.len(),
            i <= r.ops@.len(),
            o == old(out)@ + enc_u64(r.epoch) + enc_len(dv.len()),
            out@ == o + enc_ops(dv.take(i as int)),
            forall|j: int| 0 <= j < i ==> op_encodable(#[trigger] dv[j]),
        decreases r.ops@.len() - i,
    {
        encode_op(&r.ops[i], out);
        proof {
            lemma_ops_snoc(dv, i as int);
        }
        assert(out@ =~= o + enc_ops(dv.take(i + 1)));
        i += 1;
    }
    assert(dv.take(i as int) =~= dv);
    assert(out@ =~= old(out)@ + enc_record(r@));
}

/// A part of an epoch record: one operation, or writes to one table. A
/// record in parts encodes as the record of all their operations in order,
/// so the commit lane encodes its writes without turning them into
/// `LogOp`s.
pub enum RecordPart {
    Op(LogOp),
    Writes { table: u32, ops: Vec<KeyOp> },
}

/// The view of a logged write: its key, with its shape, and its row
/// (`None`: a delete). `write_bytes` is its view on byte keys.
pub type WriteV = (LogKeyV, Option<Seq<Val>>);

/// The logged view of the write `o`.
pub open spec fn kop_view(o: KeyOp) -> WriteV {
    (log_key(o.key), o@.1)
}

/// The logged write `w` on byte keys.
pub open spec fn write_bytes(w: WriteV) -> OpV {
    (key_bytes(w.0), w.1)
}

pub open spec fn writes_bytes(s: Seq<WriteV>) -> Seq<OpV> {
    s.map_values(|w: WriteV| write_bytes(w))
}

/// On byte keys, the logged views of writes are their views.
pub proof fn lemma_kops_bytes(s: Seq<KeyOp>)
    ensures
        writes_bytes(kops_view(s)) == ops_view(s),
{
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] writes_bytes(kops_view(s))[i]
        == ops_view(s)[i] by {
        lemma_log_key_bytes(s[i].key);
    }
    assert(writes_bytes(kops_view(s)) =~= ops_view(s));
}

/// The logged operation of the write `op` to `table`.
pub open spec fn write_op(table: u32, op: WriteV) -> LogOpV {
    match op.1 {
        Some(r) => LogOpV::Put(table, op.0, r),
        None => LogOpV::Del(table, op.0),
    }
}

/// The operations of one part.
pub open spec fn part_ops(p: RecordPart) -> Seq<LogOpV> {
    match p {
        RecordPart::Op(op) => seq![op@],
        RecordPart::Writes { table, ops } => ops@.map_values(
            |o: KeyOp| write_op(table, kop_view(o)),
        ),
    }
}

/// The operations of a sequence of parts, in order.
pub open spec fn parts_ops(ps: Seq<RecordPart>) -> Seq<LogOpV>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        parts_ops(ps.drop_last()) + part_ops(ps.last())
    }
}

/// Append the encoding of the write `op` to `table`.
fn encode_write(table: u32, op: &KeyOp, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_op(write_op(table, kop_view(*op))),
        op_encodable(write_op(table, kop_view(*op))),
{
    let ghost o = out@;
    match &op.row {
        Some(row) => {
            out.push(3u8);
            push_u32(out, table);
            encode_key(&op.key, out);
            encode_row(row, out);
            assert(out@ =~= o + enc_op(write_op(table, kop_view(*op))));
        },
        None => {
            out.push(4u8);
            push_u32(out, table);
            encode_key(&op.key, out);
            assert(out@ =~= o + enc_op(write_op(table, kop_view(*op))));
        },
    }
}

/// Overwrite the eight bytes at `at` with the encoding of `x`.
fn set_u64(out: &mut Vec<u8>, at: usize, x: u64)
    requires
        at + 8 <= old(out)@.len(),
    ensures
        final(out)@ == old(out)@.subrange(0, at as int) + spec_u64_to_le_bytes(x) + old(
            out,
        )@.subrange(at + 8, old(out)@.len() as int),
{
    proof {
        spec_u64_to_le_bytes_to_open(x);
        // The length of a vector fits in a usize.
        assert(out@.len() == out.len());
    }
    out.set(at, (x & 0xff) as u8);
    out.set(at + 1, ((x >> 8) & 0xff) as u8);
    out.set(at + 2, ((x >> 16) & 0xff) as u8);
    out.set(at + 3, ((x >> 24) & 0xff) as u8);
    out.set(at + 4, ((x >> 32) & 0xff) as u8);
    out.set(at + 5, ((x >> 40) & 0xff) as u8);
    out.set(at + 6, ((x >> 48) & 0xff) as u8);
    out.set(at + 7, ((x >> 56) & 0xff) as u8);
    assert(out@ =~= old(out)@.subrange(0, at as int) + spec_u64_to_le_bytes(x) + old(
        out,
    )@.subrange(at + 8, old(out)@.len() as int));
}

/// Append the encoding of the record of `parts` at `epoch`: the bytes that
/// `encode_record` appends for that record. The operation count comes
/// first in the encoding, so it is written last.
pub fn encode_parts(epoch: u64, parts: &[RecordPart], out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + enc_record((epoch, parts_ops(parts@))),
        record_encodable((epoch, parts_ops(parts@))),
{
    push_u64(out, epoch);
    let ghost head = out@;
    let at = out.len();
    push_u64(out, 0);
    let ghost o = out@;
    let ghost mut acc: Seq<LogOpV> = Seq::empty();
    let mut n: usize = 0;
    let mut i: usize = 0;
    assert(parts@.take(0) =~= Seq::<RecordPart>::empty());
    while i < parts.len()
        invariant
            i <= parts@.len(),
            head.len() == at,
            o == head + spec_u64_to_le_bytes(0),
            acc == parts_ops(parts@.take(i as int)),
            n == acc.len(),
            out@ == o + enc_ops(acc),
            forall|j: int| 0 <= j < acc.len() ==> op_encodable(#[trigger] acc[j]),
        decreases parts@.len() - i,
    {
        let ghost acc0 = acc;
        assert(parts@.take(i + 1).drop_last() =~= parts@.take(i as int));
        match &parts[i] {
            RecordPart::Op(op) => {
                encode_op(op, out);
                proof {
                    assert(acc.push(op@).drop_last() =~= acc);
                    acc = acc.push(op@);
                    lemma_ops_len(acc);
                    assert(out@.len() == out.len());
                    assert(part_ops(parts@[i as int]) =~= seq![op@]);
                    assert(acc =~= acc0 + part_ops(parts@[i as int]));
                }
                n = n + 1;
            },
            RecordPart::Writes { table, ops } => {
                let ghost f = |o: KeyOp| write_op(*table, kop_view(o));
                let mut k: usize = 0;
                assert(ops@.take(0).map_values(f) =~= Seq::<LogOpV>::empty());
                assert(acc =~= acc0 + ops@.take(0).map_values(f));
                while k < ops.len()
                    invariant
                        k <= ops@.len(),
                        f == (|o: KeyOp| write_op(*table, kop_view(o))),
                        o == head + spec_u64_to_le_bytes(0),
                        acc == acc0 + ops@.take(k as int).map_values(f),
                        n == acc.len(),
                        out@ == o + enc_ops(acc),
                        forall|j: int| 0 <= j < acc.len() ==> op_encodable(#[trigger] acc[j]),
                    decreases ops@.len() - k,
                {
                    encode_write(*table, &ops[k], out);
                    proof {
                        let w = write_op(*table, kop_view(ops@[k as int]));
                        assert(acc.push(w).drop_last() =~= acc);
                        assert(ops@.take(k + 1).map_values(f) =~= ops@.take(k as int).map_values(
                            f,
                        ).push(w));
                        acc = acc.push(w);
                        lemma_ops_len(acc);
                        assert(out@.len() == out.len());
                    }
                    n = n + 1;
                    k += 1;
                }
                proof {
                    assert(ops@.take(k as int) =~= ops@);
                }
            },
        }
        i += 1;
    }
    assert(parts@.take(i as int) =~= parts@);
    let ghost body = out@;
    set_u64(out, at, n as u64);
    assert(body.subrange(0, at as int) =~= head);
    assert(body.subrange(at + 8, body.len() as int) =~= enc_ops(acc));
    assert(out@ =~= old(out)@ + enc_record((epoch, parts_ops(parts@))));
}

// ----------------------------------------------------- parts of a record
//
// The commit lane applies a record in parts; replay decodes the record's
// operations and groups them into parts again (`into_parts`). Well-formed
// parts (`parts_wf`) are exactly the grouping of their operations
// (`lemma_into_parts_inv`), so replay gets back the parts that were applied.

/// The view of a part: one operation, or the writes `(key, row)` to one
/// table, in order.
pub ghost enum PartV {
    Op(LogOpV),
    Writes(u32, Seq<WriteV>),
}

/// The logged views of a sequence of writes.
pub open spec fn kops_view(s: Seq<KeyOp>) -> Seq<WriteV> {
    s.map_values(|o: KeyOp| kop_view(o))
}

impl View for RecordPart {
    type V = PartV;

    open spec fn view(&self) -> PartV {
        match self {
            RecordPart::Op(op) => PartV::Op(op@),
            RecordPart::Writes { table, ops } => PartV::Writes(*table, kops_view(ops@)),
        }
    }
}

pub open spec fn parts_view(ps: Seq<RecordPart>) -> Seq<PartV> {
    ps.map_values(|p: RecordPart| p@)
}

/// The operations of one part's view.
pub open spec fn pv_ops(p: PartV) -> Seq<LogOpV> {
    match p {
        PartV::Op(op) => seq![op],
        PartV::Writes(t, ks) => ks.map_values(|k: WriteV| write_op(t, k)),
    }
}

/// The operations of a sequence of parts' views, in order.
pub open spec fn pvs_ops(ps: Seq<PartV>) -> Seq<LogOpV>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        pvs_ops(ps.drop_last()) + pv_ops(ps.last())
    }
}

/// The write `(table, (key, row))` that `op` is, if it is one.
pub open spec fn as_write(op: LogOpV) -> Option<(u32, WriteV)> {
    match op {
        LogOpV::Put(t, k, r) => Some((t, (k, Some(r)))),
        LogOpV::Del(t, k) => Some((t, (k, None))),
        _ => None,
    }
}

/// `a` and `b` are writes parts of one table.
pub open spec fn same_writes(a: PartV, b: PartV) -> bool {
    match a {
        PartV::Writes(s, _) => match b {
            PartV::Writes(t, _) => s == t,
            PartV::Op(_) => false,
        },
        PartV::Op(_) => false,
    }
}

/// An `Op` part holds DDL, and a writes part is not empty.
pub open spec fn part_wf(p: PartV) -> bool {
    match p {
        PartV::Op(op) => as_write(op) is None,
        PartV::Writes(_, ks) => ks.len() > 0,
    }
}

/// Every part is well-formed, and no two writes parts of one table are
/// adjacent.
pub open spec fn pvs_wf(ps: Seq<PartV>) -> bool
    decreases ps.len(),
{
    ps.len() == 0 || (pvs_wf(ps.drop_last()) && part_wf(ps.last()) && !(ps.len() > 1
        && same_writes(ps[ps.len() - 2], ps.last())))
}

/// Well-formed parts: the parts that `into_parts` makes.
pub open spec fn parts_wf(ps: Seq<RecordPart>) -> bool {
    pvs_wf(parts_view(ps))
}

/// Add the write `k` to `table` to parts: it extends a last part that
/// writes `table`, and otherwise starts a part.
pub open spec fn add_write(ps: Seq<PartV>, t: u32, k: WriteV) -> Seq<PartV> {
    match ps.last() {
        PartV::Writes(s, ks) => if ps.len() > 0 && s == t {
            ps.drop_last().push(PartV::Writes(t, ks.push(k)))
        } else {
            ps.push(PartV::Writes(t, seq![k]))
        },
        PartV::Op(_) => ps.push(PartV::Writes(t, seq![k])),
    }
}

/// Add one logged operation to parts.
pub open spec fn add_op(ps: Seq<PartV>, op: LogOpV) -> Seq<PartV> {
    match as_write(op) {
        Some((t, k)) => add_write(ps, t, k),
        None => ps.push(PartV::Op(op)),
    }
}

/// Add logged operations to parts, in order.
pub open spec fn add_ops(ps: Seq<PartV>, ops: Seq<LogOpV>) -> Seq<PartV>
    decreases ops.len(),
{
    if ops.len() == 0 {
        ps
    } else {
        add_op(add_ops(ps, ops.drop_last()), ops.last())
    }
}

/// The parts of logged operations: each maximal sequence of writes to one
/// table is one writes part, and every other operation is its own part.
pub open spec fn into_parts_spec(ops: Seq<LogOpV>) -> Seq<PartV> {
    add_ops(Seq::empty(), ops)
}

proof fn lemma_as_write(t: u32, k: WriteV)
    ensures
        as_write(write_op(t, k)) == Some((t, k)),
{
}

proof fn lemma_write_op(op: LogOpV)
    ensures
        as_write(op) matches Some((t, k)) ==> write_op(t, k) == op,
{
}

proof fn lemma_add_ops_cat(ps: Seq<PartV>, x: Seq<LogOpV>, y: Seq<LogOpV>)
    ensures
        add_ops(ps, x + y) == add_ops(add_ops(ps, x), y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        lemma_add_ops_cat(ps, x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
    }
}

/// The writes of a nonempty part, added after a part that does not write
/// the same table, make that part.
proof fn lemma_add_writes(q: Seq<PartV>, t: u32, ks: Seq<WriteV>)
    requires
        ks.len() > 0,
        !(q.len() > 0 && same_writes(q.last(), PartV::Writes(t, ks))),
    ensures
        add_ops(q, pv_ops(PartV::Writes(t, ks))) == q.push(PartV::Writes(t, ks)),
    decreases ks.len(),
{
    let m = pv_ops(PartV::Writes(t, ks));
    let k = ks.last();
    lemma_as_write(t, k);
    assert(m.last() == write_op(t, k));
    assert(add_ops(q, m) == add_op(add_ops(q, m.drop_last()), write_op(t, k)));
    if ks.len() == 1 {
        assert(m.drop_last() =~= Seq::<LogOpV>::empty());
        assert(add_ops(q, Seq::<LogOpV>::empty()) == q);
        assert(add_op(q, write_op(t, k)) == add_write(q, t, k));
        assert(seq![k] =~= ks);
        assert(add_write(q, t, k) == q.push(PartV::Writes(t, seq![k])));
    } else {
        let ks0 = ks.drop_last();
        assert(m.drop_last() =~= pv_ops(PartV::Writes(t, ks0)));
        lemma_add_writes(q, t, ks0);
        let r = q.push(PartV::Writes(t, ks0));
        assert(r.drop_last() =~= q);
        assert(r.last() == PartV::Writes(t, ks0));
        assert(add_op(r, write_op(t, k)) == add_write(r, t, k));
        assert(ks0.push(k) =~= ks);
        assert(add_write(r, t, k) == q.push(PartV::Writes(t, ks)));
    }
}

proof fn lemma_into_parts_pvs(p: Seq<PartV>)
    requires
        pvs_wf(p),
    ensures
        into_parts_spec(pvs_ops(p)) == p,
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p =~= Seq::<PartV>::empty());
        assert(pvs_ops(p) == Seq::<LogOpV>::empty());
        assert(add_ops(Seq::empty(), Seq::<LogOpV>::empty()) == Seq::<PartV>::empty());
    } else {
        let q = p.drop_last();
        let l = p.last();
        lemma_into_parts_pvs(q);
        lemma_add_ops_cat(Seq::empty(), pvs_ops(q), pv_ops(l));
        assert(pvs_ops(p) == pvs_ops(q) + pv_ops(l));
        assert(q.push(l) =~= p);
        match l {
            PartV::Op(op) => {
                let m = pv_ops(l);
                assert(m.drop_last() =~= Seq::<LogOpV>::empty());
                assert(add_ops(q, m) == add_op(add_ops(q, m.drop_last()), op));
                assert(add_ops(q, Seq::<LogOpV>::empty()) == q);
                assert(add_op(q, op) == q.push(l));
            },
            PartV::Writes(t, ks) => {
                if q.len() > 0 {
                    assert(q.last() == p[p.len() - 2]);
                }
                lemma_add_writes(q, t, ks);
            },
        }
    }
}

proof fn lemma_add_op_ops(q: Seq<PartV>, op: LogOpV)
    ensures
        pvs_ops(add_op(q, op)) == pvs_ops(q).push(op),
{
    lemma_write_op(op);
    match as_write(op) {
        Some((t, k)) => {
            let w = PartV::Writes(t, seq![k]);
            assert(pv_ops(w) =~= seq![op]);
            assert(q.push(w).drop_last() =~= q);
            match q.last() {
                PartV::Writes(s, ks) => {
                    if q.len() > 0 && s == t {
                        let q0 = q.drop_last();
                        let e = PartV::Writes(t, ks.push(k));
                        assert(q0.push(e).drop_last() =~= q0);
                        assert(pv_ops(e) =~= pv_ops(q.last()).push(op));
                        assert(pvs_ops(q0) + pv_ops(e) =~= (pvs_ops(q0) + pv_ops(q.last())).push(op));
                    }
                },
                PartV::Op(_) => {},
            }
        },
        None => {
            assert(q.push(PartV::Op(op)).drop_last() =~= q);
        },
    }
}

proof fn lemma_add_ops_ops(q: Seq<PartV>, ops: Seq<LogOpV>)
    ensures
        pvs_ops(add_ops(q, ops)) == pvs_ops(q) + ops,
    decreases ops.len(),
{
    if ops.len() == 0 {
        assert(pvs_ops(q) + ops =~= pvs_ops(q));
    } else {
        lemma_add_ops_ops(q, ops.drop_last());
        lemma_add_op_ops(add_ops(q, ops.drop_last()), ops.last());
        assert((pvs_ops(q) + ops.drop_last()).push(ops.last()) =~= pvs_ops(q) + ops);
    }
}

proof fn lemma_add_op_wf(q: Seq<PartV>, op: LogOpV)
    requires
        pvs_wf(q),
    ensures
        pvs_wf(add_op(q, op)),
{
    match as_write(op) {
        Some((t, k)) => {
            let w = PartV::Writes(t, seq![k]);
            assert(q.push(w).drop_last() =~= q);
            match q.last() {
                PartV::Writes(s, ks) => {
                    if q.len() > 0 && s == t {
                        let q0 = q.drop_last();
                        let r = q0.push(PartV::Writes(t, ks.push(k)));
                        assert(r.drop_last() =~= q0);
                        if q.len() > 1 {
                            assert(r[r.len() - 2] == q[q.len() - 2]);
                        }
                    }
                },
                PartV::Op(_) => {},
            }
        },
        None => {
            assert(q.push(PartV::Op(op)).drop_last() =~= q);
        },
    }
}

proof fn lemma_add_ops_wf(q: Seq<PartV>, ops: Seq<LogOpV>)
    requires
        pvs_wf(q),
    ensures
        pvs_wf(add_ops(q, ops)),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_add_ops_wf(q, ops.drop_last());
        lemma_add_op_wf(add_ops(q, ops.drop_last()), ops.last());
    }
}

proof fn lemma_pvs_wf_take(ps: Seq<PartV>, n: int)
    requires
        pvs_wf(ps),
        0 <= n <= ps.len(),
    ensures
        pvs_wf(ps.take(n)),
    decreases ps.len(),
{
    if n == ps.len() {
        assert(ps.take(n) =~= ps);
    } else {
        assert(ps.drop_last().take(n) =~= ps.take(n));
        lemma_pvs_wf_take(ps.drop_last(), n);
    }
}

/// The operations of parts are the operations of their views.
pub proof fn lemma_parts_ops_view(ps: Seq<RecordPart>)
    ensures
        parts_ops(ps) == pvs_ops(parts_view(ps)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_parts_ops_view(ps.drop_last());
        assert(parts_view(ps).drop_last() =~= parts_view(ps.drop_last()));
        assert(part_ops(ps.last()) =~= pv_ops(ps.last()@));
    }
}

/// Well-formed parts are the grouping of their operations: `into_parts` of
/// a decoded record gives back the parts that the commit lane applied.
pub proof fn lemma_into_parts_inv(p: Seq<RecordPart>)
    requires
        parts_wf(p),
    ensures
        into_parts_spec(parts_ops(p)) == parts_view(p),
{
    lemma_parts_ops_view(p);
    lemma_into_parts_pvs(parts_view(p));
}

/// Whether `parts` are well-formed: O(number of parts).
pub fn parts_valid(parts: &[RecordPart]) -> (b: bool)
    ensures
        b == parts_wf(parts@),
{
    let ghost v = parts_view(parts@);
    let mut i: usize = 0;
    assert(v.take(0) =~= Seq::<PartV>::empty());
    while i < parts.len()
        invariant
            i <= parts@.len(),
            v == parts_view(parts@),
            pvs_wf(v.take(i as int)),
        decreases parts@.len() - i,
    {
        let ghost w = v.take(i + 1);
        assert(w.drop_last() =~= v.take(i as int));
        assert(w.last() == parts@[i as int]@);
        let ok = match &parts[i] {
            RecordPart::Op(op) => match op {
                LogOp::Put { .. } => false,
                LogOp::Del { .. } => false,
                _ => true,
            },
            RecordPart::Writes { table, ops } => {
                if ops.is_empty() {
                    false
                } else if i == 0 {
                    true
                } else {
                    assert(w[w.len() - 2] == parts@[i - 1]@);
                    match &parts[i - 1] {
                        RecordPart::Writes { table: s, .. } => *s != *table,
                        RecordPart::Op(_) => true,
                    }
                }
            },
        };
        if !ok {
            proof {
                if pvs_wf(v) {
                    lemma_pvs_wf_take(v, i + 1);
                }
            }
            return false;
        }
        i += 1;
    }
    assert(v.take(i as int) =~= v);
    true
}

/// The write that `op` is, or `op` if it is not a write.
fn split_write(op: LogOp) -> (r: Result<(u32, KeyOp), LogOp>)
    ensures
        match r {
            Ok((t, k)) => as_write(op@) == Some((t, kop_view(k))),
            Err(o) => o@ == op@ && as_write(op@) is None,
        },
{
    match op {
        LogOp::Put { table, key, row } => Ok((table, KeyOp { key, row: Some(row) })),
        LogOp::Del { table, key } => Ok((table, KeyOp { key, row: None })),
        op => Err(op),
    }
}

/// The parts built so far, with the writes part being collected last.
spec fn pending(ps: Seq<RecordPart>, t: u32, cur: Seq<KeyOp>) -> Seq<PartV> {
    if cur.len() == 0 {
        parts_view(ps)
    } else {
        parts_view(ps).push(PartV::Writes(t, kops_view(cur)))
    }
}

/// Group logged operations into parts, moving the rows: each maximal
/// sequence of writes to one table is one writes part. The parts are
/// well-formed and have exactly the operations given, in order.
pub fn into_parts(ops: Vec<LogOp>) -> (r: Vec<RecordPart>)
    ensures
        parts_view(r@) == into_parts_spec(ops.deep_view()),
        parts_ops(r@) == ops.deep_view(),
        parts_wf(r@),
{
    let ghost dv = ops.deep_view();
    let mut ops = ops;
    let n = ops.len();
    let mut parts: Vec<RecordPart> = Vec::new();
    let mut cur: Vec<KeyOp> = Vec::new();
    let mut cur_t: u32 = 0;
    let mut i: usize = 0;
    assert(dv.take(0) =~= Seq::<LogOpV>::empty());
    assert(parts_view(parts@) =~= Seq::<PartV>::empty());
    while i < n
        invariant
            n == ops@.len(),
            n == dv.len(),
            i <= n,
            forall|j: int| i <= j < n ==> (#[trigger] ops@[j])@ == dv[j],
            pending(parts@, cur_t, cur@) == into_parts_spec(dv.take(i as int)),
            cur@.len() == 0 ==> (parts@.len() == 0 || parts@.last() is Op),
        decreases n - i,
    {
        let ghost p0 = parts@;
        let ghost q = pending(parts@, cur_t, cur@);
        proof {
            let s = dv.take(i + 1);
            assert(s.drop_last() =~= dv.take(i as int));
            assert(s.last() == dv[i as int]);
        }
        let mut op = LogOp::DropTable { table: 0 };
        std::mem::swap(&mut ops[i], &mut op);
        assert(op@ == dv[i as int]);
        match split_write(op) {
            Ok((table, k)) => {
                let ghost kv = kop_view(k);
                if !cur.is_empty() && cur_t != table {
                    let ghost c = PartV::Writes(cur_t, kops_view(cur@));
                    parts.push(RecordPart::Writes { table: cur_t, ops: cur });
                    cur = Vec::new();
                    assert(parts_view(parts@) =~= parts_view(p0).push(c));
                    assert(q.last() == c);
                }
                let ghost c0 = cur@;
                cur_t = table;
                cur.push(k);
                proof {
                    assert(kops_view(cur@) =~= kops_view(c0).push(kv));
                    if c0.len() == 0 {
                        assert(kops_view(cur@) =~= seq![kv]);
                        if parts@.len() > 0 {
                            assert(parts_view(parts@).last() == parts@.last()@);
                        }
                    } else {
                        assert(q.drop_last() =~= parts_view(parts@));
                    }
                }
            },
            Err(o) => {
                if !cur.is_empty() {
                    let ghost c = PartV::Writes(cur_t, kops_view(cur@));
                    parts.push(RecordPart::Writes { table: cur_t, ops: cur });
                    cur = Vec::new();
                    assert(parts_view(parts@) =~= parts_view(p0).push(c));
                }
                let ghost p1 = parts@;
                parts.push(RecordPart::Op(o));
                assert(parts_view(parts@) =~= parts_view(p1).push(PartV::Op(o@)));
            },
        }
        i += 1;
    }
    if !cur.is_empty() {
        let ghost p0 = parts@;
        let ghost c = PartV::Writes(cur_t, kops_view(cur@));
        parts.push(RecordPart::Writes { table: cur_t, ops: cur });
        assert(parts_view(parts@) =~= parts_view(p0).push(c));
    }
    proof {
        assert(dv.take(n as int) =~= dv);
        lemma_add_ops_ops(Seq::empty(), dv);
        assert(pvs_ops(Seq::<PartV>::empty()) + dv =~= dv);
        lemma_add_ops_wf(Seq::empty(), dv);
        lemma_parts_ops_view(parts@);
    }
    parts
}

// ---------------------------------------------------------------- decoder
//
// Every parser `parse_x(b, p)` reads one `x` starting at offset `p` and
// returns it together with the offset just past it. Each one is
//   sound:    a result `(x, q)` means `enc_x(x)` occurs at `p` and ends at `q`;
//   complete: if `enc_x(w)` occurs at `p` for an encodable `w`, the result is
//             `Some` and its value is `w`.
// Parsers never copy the input except to build the decoded byte strings, so
// decoding is linear in the input length.

fn parse_bytes(b: &[u8], p: usize) -> (r: Option<(Vec<u8>, usize)>)
    ensures
        r matches Some((x, q)) ==> q == p + enc_bytes(x@).len() && prefix_at(
            b@,
            p as int,
            enc_bytes(x@),
        ) && len_ok(x@.len()),
        forall|t: Seq<u8>|
            len_ok(t.len()) && #[trigger] prefix_at(b@, p as int, enc_bytes(t)) ==> (r matches Some(
                (x, q),
            ) && x@ == t),
{
    let r1 = read_len(b, p);
    match r1 {
        None => {
            proof {
                assert forall|t: Seq<u8>|
                    len_ok(t.len()) && #[trigger] prefix_at(b@, p as int, enc_bytes(t)) implies false by {
                    lemma_prefix_cat(b@, p as int, enc_len(t.len()), t);
                }
            }
            None
        },
        Some((n, q)) => {
            let _ = b.len();
            let x = slice_to_vec(slice_subrange(b, q, q + n));
            proof {
                assert(x@ == b@.subrange(q as int, q + n));
                lemma_prefix_cat(b@, p as int, enc_len(n as nat), x@);
                assert forall|t: Seq<u8>|
                    len_ok(t.len()) && #[trigger] prefix_at(b@, p as int, enc_bytes(t)) implies x@
                    == t by {
                    lemma_prefix_cat(b@, p as int, enc_len(t.len()), t);
                    lemma_prefix_eq(b@, p as int, enc_len(t.len()), enc_len(n as nat));
                }
            }
            Some((x, q + n))
        },
    }
}

fn parse_val(b: &[u8], p: usize) -> (r: Option<(Value, usize)>)
    ensures
        r matches Some((v, q)) ==> q == p + enc_val(v@).len() && prefix_at(
            b@,
            p as int,
            enc_val(v@),
        ) && val_encodable(v@),
        forall|w: Val|
            val_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_val(w)) ==> (r matches Some(
                (v, q),
            ) && v@ == w),
{
    if p >= b.len() {
        proof {
            assert forall|w: Val|
                val_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_val(w)) implies false by {
                lemma_val_split(b@, p as int, w);
            }
        }
        return None;
    }
    let tag = b[p];
    if tag == 0 {
        proof {
            lemma_prefix_byte(b@, p as int, 0u8);
            assert forall|w: Val|
                val_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_val(w)) implies w
                == Val::Null by {
                lemma_val_split(b@, p as int, w);
            }
        }
        Some((Value::Null, p + 1))
    } else if tag == 1 {
        let r1 = read_u64(b, p + 1);
        match r1 {
            None => {
                proof {
                    assert forall|w: Val|
                        val_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_val(w),
                        ) implies false by {
                        lemma_val_split(b@, p as int, w);
                    }
                }
                None
            },
            Some((x, q)) => {
                let k = bits_to_i64(x);
                proof {
                    lemma_prefix_cat(b@, p as int, seq![1u8], enc_i64(k));
                    lemma_prefix_byte(b@, p as int, 1u8);
                    assert forall|w: Val|
                        val_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_val(w),
                        ) implies w == Val::Int(k) by {
                        lemma_val_split(b@, p as int, w);
                        match w {
                            Val::Int(i) => {
                                lemma_prefix_eq(b@, p + 1, enc_i64(i), enc_u64(x));
                                lemma_i64_bits_inj(i, k);
                            },
                            _ => {},
                        }
                    }
                }
                Some((Value::Int(k), q))
            },
        }
    } else if tag == 2 {
        let r1 = parse_bytes(b, p + 1);
        match r1 {
            None => {
                proof {
                    assert forall|w: Val|
                        val_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_val(w),
                        ) implies false by {
                        lemma_val_split(b@, p as int, w);
                    }
                }
                None
            },
            Some((t, q)) => {
                proof {
                    lemma_prefix_cat(b@, p as int, seq![2u8], enc_bytes(t@));
                    lemma_prefix_byte(b@, p as int, 2u8);
                    assert forall|w: Val|
                        val_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_val(w),
                        ) implies w == Val::Text(t@) by {
                        lemma_val_split(b@, p as int, w);
                    }
                }
                Some((Value::Text(t), q))
            },
        }
    } else if tag == 3 {
        let r1 = read_flag(b, p + 1);
        match r1 {
            None => {
                proof {
                    assert forall|w: Val|
                        val_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_val(w),
                        ) implies false by {
                        lemma_val_split(b@, p as int, w);
                    }
                }
                None
            },
            Some((f, q)) => {
                proof {
                    assert(b@.subrange(p as int, p + 2) =~= enc_val(Val::Bool(f)));
                    assert forall|w: Val|
                        val_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_val(w),
                        ) implies w == Val::Bool(f) by {
                        lemma_val_split(b@, p as int, w);
                    }
                }
                Some((Value::Bool(f), q))
            },
        }
    } else {
        proof {
            assert forall|w: Val|
                val_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_val(w)) implies false by {
                lemma_val_split(b@, p as int, w);
            }
        }
        None
    }
}

/// Parses `n` values.
fn parse_vals(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<Value>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((row, q)) ==> row.deep_view().len() == n && q == p + enc_vals(
            row.deep_view(),
        ).len() && prefix_at(b@, p as int, enc_vals(row.deep_view())) && vals_ok(row.deep_view()),
        forall|s: Seq<Val>|
            s.len() == n && vals_ok(s) && #[trigger] prefix_at(b@, p as int, enc_vals(s)) ==> (r matches Some(
                (row, q),
            ) && row.deep_view() == s),
{
    // Each value has at least a tag. Bound speculative capacity for
    // incomplete or corrupt records independently of the encoded count.
    let room = crate::frame::BLOCK_SIZE / core::mem::size_of::<Value>().max(1);
    let mut row: Vec<Value> = Vec::with_capacity(n.min(b.len() - p).min(room));
    let mut q = p;
    let mut i: usize = 0;
    assert(row.deep_view() =~= Seq::<Val>::empty());
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            row.deep_view().len() == i,
            q == p + enc_vals(row.deep_view()).len(),
            prefix_at(b@, p as int, enc_vals(row.deep_view())),
            vals_ok(row.deep_view()),
            forall|s: Seq<Val>|
                s.len() == n && vals_ok(s) && #[trigger] prefix_at(b@, p as int, enc_vals(s))
                    ==> row.deep_view() == s.take(i as int),
        decreases n - i,
    {
        let r1 = parse_val(b, q);
        match r1 {
            None => {
                proof {
                    assert forall|s: Seq<Val>|
                        s.len() == n && vals_ok(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_vals(s),
                        ) implies false by {
                        lemma_vals_step(b@, p as int, s, i as int);
                        assert(val_encodable(s[i as int]));
                        assert(prefix_at(b@, q as int, enc_val(s[i as int])));
                    }
                }
                return None;
            },
            Some((v, q2)) => {
                let ghost old_dv = row.deep_view();
                row.push(v);
                proof {
                    assert(row.deep_view() =~= old_dv.push(v@));
                    assert(row.deep_view().drop_last() =~= old_dv);
                    lemma_prefix_cat(b@, p as int, enc_vals(old_dv), enc_val(v@));
                    assert forall|s: Seq<Val>|
                        s.len() == n && vals_ok(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_vals(s),
                        ) implies row.deep_view() == s.take(i + 1) by {
                        lemma_vals_step(b@, p as int, s, i as int);
                        assert(val_encodable(s[i as int]));
                        assert(prefix_at(b@, q as int, enc_val(s[i as int])));
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<Val>|
            s.len() == n && vals_ok(s) && #[trigger] prefix_at(
                b@,
                p as int,
                enc_vals(s),
            ) implies row.deep_view() == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((row, q))
}

fn parse_row(b: &[u8], p: usize) -> (r: Option<(Vec<Value>, usize)>)
    ensures
        r matches Some((row, q)) ==> q == p + enc_row(row.deep_view()).len() && prefix_at(
            b@,
            p as int,
            enc_row(row.deep_view()),
        ) && row_encodable(row.deep_view()),
        forall|s: Seq<Val>|
            row_encodable(s) && #[trigger] prefix_at(b@, p as int, enc_row(s)) ==> (r matches Some(
                (row, q),
            ) && row.deep_view() == s),
{
    let r1 = read_len(b, p);
    match r1 {
        None => {
            proof {
                assert forall|s: Seq<Val>|
                    row_encodable(s) && #[trigger] prefix_at(b@, p as int, enc_row(s)) implies false by {
                    lemma_prefix_cat(b@, p as int, enc_len(s.len()), enc_vals(s));
                    lemma_vals_len(s);
                }
            }
            None
        },
        Some((n, q)) => {
            let r2 = parse_vals(b, q, n);
            match r2 {
                None => {
                    proof {
                        assert forall|s: Seq<Val>|
                            row_encodable(s) && #[trigger] prefix_at(
                                b@,
                                p as int,
                                enc_row(s),
                            ) implies false by {
                            lemma_prefix_cat(b@, p as int, enc_len(s.len()), enc_vals(s));
                            lemma_prefix_eq(b@, p as int, enc_len(s.len()), enc_len(n as nat));
                            assert(vals_ok(s));
                        }
                    }
                    None
                },
                Some((row, q2)) => {
                    proof {
                        lemma_prefix_cat(b@, p as int, enc_len(n as nat), enc_vals(row.deep_view()));
                        assert forall|s: Seq<Val>|
                            row_encodable(s) && #[trigger] prefix_at(
                                b@,
                                p as int,
                                enc_row(s),
                            ) implies row.deep_view() == s by {
                            lemma_prefix_cat(b@, p as int, enc_len(s.len()), enc_vals(s));
                            lemma_prefix_eq(b@, p as int, enc_len(s.len()), enc_len(n as nat));
                            assert(vals_ok(s));
                        }
                    }
                    Some((row, q2))
                },
            }
        },
    }
}

fn parse_coldef(b: &[u8], p: usize) -> (r: Option<(ColDef, usize)>)
    ensures
        r matches Some((c, q)) ==> q == p + enc_coldef(c@).len() && prefix_at(
            b@,
            p as int,
            enc_coldef(c@),
        ) && len_ok(c@.0.len()),
        forall|w: ColDefV|
            len_ok(w.0.len()) && #[trigger] prefix_at(b@, p as int, enc_coldef(w)) ==> (r matches Some(
                (c, q),
            ) && c@ == w),
{
    let r1 = parse_bytes(b, p);
    let (name, q1) = match r1 {
        None => {
            proof {
                assert forall|w: ColDefV|
                    len_ok(w.0.len()) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_coldef(w),
                    ) implies false by {
                    lemma_coldef_split(b@, p as int, w);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    if q1 >= b.len() {
        proof {
            assert forall|w: ColDefV|
                len_ok(w.0.len()) && #[trigger] prefix_at(b@, p as int, enc_coldef(w)) implies false by {
                lemma_coldef_split(b@, p as int, w);
            }
        }
        return None;
    }
    let tb = b[q1];
    let ty = if tb == 0 {
        ColType::Int
    } else if tb == 1 {
        ColType::Text
    } else {
        proof {
            assert forall|w: ColDefV|
                len_ok(w.0.len()) && #[trigger] prefix_at(b@, p as int, enc_coldef(w)) implies false by {
                lemma_coldef_split(b@, p as int, w);
                lemma_prefix_first(b@, q1 as int, enc_coltype(w.1));
            }
        }
        return None;
    };
    let r2 = read_flag(b, q1 + 1);
    let (nn, q2) = match r2 {
        None => {
            proof {
                assert forall|w: ColDefV|
                    len_ok(w.0.len()) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_coldef(w),
                    ) implies false by {
                    lemma_coldef_split(b@, p as int, w);
                    lemma_prefix_byte(b@, q1 + 1, flag_byte(w.2));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    let c = ColDef { name, ty, not_null: nn };
    proof {
        assert(enc_coltype(ty) =~= seq![tb]);
        lemma_prefix_byte(b@, q1 as int, tb);
        lemma_prefix_byte(b@, q1 + 1, flag_byte(nn));
        lemma_coldef_split(b@, p as int, c@);
        assert forall|w: ColDefV|
            len_ok(w.0.len()) && #[trigger] prefix_at(b@, p as int, enc_coldef(w)) implies c@
            == w by {
            lemma_coldef_split(b@, p as int, w);
            lemma_prefix_first(b@, q1 as int, enc_coltype(w.1));
            lemma_prefix_byte(b@, q1 + 1, flag_byte(w.2));
        }
    }
    Some((c, q2))
}

/// Parses `n` column definitions.
fn parse_coldefs(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<ColDef>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((cols, q)) ==> cols.deep_view().len() == n && q == p + enc_coldefs(
            cols.deep_view(),
        ).len() && prefix_at(b@, p as int, enc_coldefs(cols.deep_view())) && coldefs_ok(
            cols.deep_view(),
        ),
        forall|s: Seq<ColDefV>|
            s.len() == n && coldefs_ok(s) && #[trigger] prefix_at(b@, p as int, enc_coldefs(s))
                ==> (r matches Some((cols, q)) && cols.deep_view() == s),
{
    let mut cols: Vec<ColDef> = Vec::new();
    let mut q = p;
    let mut i: usize = 0;
    assert(cols.deep_view() =~= Seq::<ColDefV>::empty());
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            cols.deep_view().len() == i,
            q == p + enc_coldefs(cols.deep_view()).len(),
            prefix_at(b@, p as int, enc_coldefs(cols.deep_view())),
            coldefs_ok(cols.deep_view()),
            forall|s: Seq<ColDefV>|
                s.len() == n && coldefs_ok(s) && #[trigger] prefix_at(b@, p as int, enc_coldefs(s))
                    ==> cols.deep_view() == s.take(i as int),
        decreases n - i,
    {
        let r1 = parse_coldef(b, q);
        match r1 {
            None => {
                proof {
                    assert forall|s: Seq<ColDefV>|
                        s.len() == n && coldefs_ok(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_coldefs(s),
                        ) implies false by {
                        lemma_coldefs_step(b@, p as int, s, i as int);
                        assert(len_ok(s[i as int].0.len()));
                        assert(prefix_at(b@, q as int, enc_coldef(s[i as int])));
                    }
                }
                return None;
            },
            Some((c, q2)) => {
                let ghost old_dv = cols.deep_view();
                cols.push(c);
                proof {
                    assert(cols.deep_view() =~= old_dv.push(c@));
                    assert(cols.deep_view().drop_last() =~= old_dv);
                    lemma_prefix_cat(b@, p as int, enc_coldefs(old_dv), enc_coldef(c@));
                    assert forall|s: Seq<ColDefV>|
                        s.len() == n && coldefs_ok(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_coldefs(s),
                        ) implies cols.deep_view() == s.take(i + 1) by {
                        lemma_coldefs_step(b@, p as int, s, i as int);
                        assert(len_ok(s[i as int].0.len()));
                        assert(prefix_at(b@, q as int, enc_coldef(s[i as int])));
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<ColDefV>|
            s.len() == n && coldefs_ok(s) && #[trigger] prefix_at(
                b@,
                p as int,
                enc_coldefs(s),
            ) implies cols.deep_view() == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((cols, q))
}

/// Parses `n` `u32`s.
fn parse_u32s(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<u32>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((v, q)) ==> v@.len() == n && q == p + enc_u32s(v@).len() && prefix_at(
            b@,
            p as int,
            enc_u32s(v@),
        ),
        forall|s: Seq<u32>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, enc_u32s(s)) ==> (r matches Some(
                (v, q),
            ) && v@ == s),
{
    let mut v: Vec<u32> = Vec::new();
    let mut q = p;
    let mut i: usize = 0;
    assert(v@ =~= Seq::<u32>::empty());
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    assert(enc_u32s(v@) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            v@.len() == i,
            q == p + enc_u32s(v@).len(),
            prefix_at(b@, p as int, enc_u32s(v@)),
            forall|s: Seq<u32>|
                s.len() == n && #[trigger] prefix_at(b@, p as int, enc_u32s(s)) ==> v@ == s.take(
                    i as int,
                ),
        decreases n - i,
    {
        let r1 = read_u32(b, q);
        match r1 {
            None => {
                proof {
                    assert forall|s: Seq<u32>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_u32s(s),
                        ) implies false by {
                        lemma_u32s_step(b@, p as int, s, i as int);
                        assert(prefix_at(b@, q as int, enc_u32(s[i as int])));
                    }
                }
                return None;
            },
            Some((x, q2)) => {
                let ghost v0 = v@;
                v.push(x);
                proof {
                    assert(v@.drop_last() =~= v0);
                    assert(enc_u32s(v@) == enc_u32s(v0) + enc_u32(x));
                    lemma_prefix_cat(b@, p as int, enc_u32s(v0), enc_u32(x));
                    assert forall|s: Seq<u32>|
                        s.len() == n && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_u32s(s),
                        ) implies v@ == s.take(i + 1) by {
                        lemma_u32s_step(b@, p as int, s, i as int);
                        assert(prefix_at(b@, q as int, enc_u32(s[i as int])));
                        lemma_prefix_eq(b@, q as int, enc_u32(s[i as int]), enc_u32(x));
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<u32>|
            s.len() == n && #[trigger] prefix_at(b@, p as int, enc_u32s(s)) implies v@ == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((v, q))
}

/// Parses the primary key columns.
fn parse_pk(b: &[u8], p: usize) -> (r: Option<(Vec<u32>, usize)>)
    ensures
        r matches Some((v, q)) ==> q == p + enc_pk(v@).len() && prefix_at(
            b@,
            p as int,
            enc_pk(v@),
        ) && len_ok(v@.len()),
        forall|s: Seq<u32>|
            len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_pk(s)) ==> (r matches Some(
                (v, q),
            ) && v@ == s),
{
    let r1 = read_len(b, p);
    let (n, q1) = match r1 {
        None => {
            proof {
                assert forall|s: Seq<u32>|
                    len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_pk(s)) implies false by {
                    lemma_pk_split(b@, p as int, s);
                    lemma_u32s_len(s);
                    assert(prefix_at(b@, p as int, enc_len(s.len())));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|s: Seq<u32>|
            len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_pk(s)) implies s.len() == n
            && prefix_at(b@, q1 as int, enc_u32s(s)) by {
            lemma_pk_split(b@, p as int, s);
            lemma_prefix_eq(b@, p as int, enc_len(s.len()), enc_len(n as nat));
        }
    }
    let r2 = parse_u32s(b, q1, n);
    match r2 {
        None => {
            proof {
                assert forall|s: Seq<u32>|
                    len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_pk(s)) implies false by {
                    assert(prefix_at(b@, q1 as int, enc_u32s(s)));
                }
            }
            None
        },
        Some((v, q2)) => {
            proof {
                lemma_pk_split(b@, p as int, v@);
                assert(len_ok(n as nat));
            }
            Some((v, q2))
        },
    }
}

/// Parses a key. A word key is read without an allocation.
fn parse_key(b: &[u8], p: usize) -> (r: Option<(Key, usize)>)
    ensures
        r matches Some((k, q)) ==> q == p + enc_lkey(log_key(k)).len() && prefix_at(
            b@,
            p as int,
            enc_lkey(log_key(k)),
        ) && lkey_encodable(log_key(k)),
        forall|w: LogKeyV|
            lkey_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_lkey(w)) ==> (r matches Some(
                (k, q),
            ) && log_key(k) == w),
{
    if p >= b.len() {
        proof {
                assert forall|w: LogKeyV|
                    lkey_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_lkey(w)) implies false by {
                    lemma_lkey_split(b@, p as int, w);
                }
        }
        return None;
    }
    let tag = b[p];
    if tag == 0 {
        match read_u64(b, p + 1) {
            None => {
                proof {
                    assert forall|w: LogKeyV|
                        lkey_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_lkey(w)) implies false by {
                        lemma_lkey_split(b@, p as int, w);
                    }
                }
                None
            },
            Some((x, q)) => {
                let k = Key::W(x);
                proof {
                    lemma_prefix_byte(b@, p as int, 0u8);
                    lemma_prefix_cat(b@, p as int, seq![0u8], enc_u64(x));
                    assert(enc_lkey(log_key(k)) == seq![0u8] + enc_u64(x));
                    assert forall|w: LogKeyV|
                        lkey_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_lkey(w),
                        ) implies log_key(k) == w by {
                        lemma_lkey_split(b@, p as int, w);
                        if let LogKeyV::W(y) = w {
                            lemma_prefix_eq(b@, p + 1, enc_u64(y), enc_u64(x));
                        }
                    }
                }
                Some((k, q))
            },
        }
    } else if tag == 1 {
        match parse_bytes(b, p + 1) {
            None => {
                proof {
                    assert forall|w: LogKeyV|
                        lkey_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_lkey(w)) implies false by {
                        lemma_lkey_split(b@, p as int, w);
                    }
                }
                None
            },
            Some((v, q)) => {
                let ghost vv = v@;
                let k = Key::B(v);
                proof {
                    lemma_prefix_byte(b@, p as int, 1u8);
                    lemma_prefix_cat(b@, p as int, seq![1u8], enc_bytes(vv));
                    assert(enc_lkey(log_key(k)) == seq![1u8] + enc_bytes(vv));
                    assert forall|w: LogKeyV|
                        lkey_encodable(w) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_lkey(w),
                        ) implies log_key(k) == w by {
                        lemma_lkey_split(b@, p as int, w);
                    }
                }
                Some((k, q))
            },
        }
    } else {
        proof {
                assert forall|w: LogKeyV|
                    lkey_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_lkey(w)) implies false by {
                    lemma_lkey_split(b@, p as int, w);
                }
        }
        None
    }
}

fn parse_tabledef(b: &[u8], p: usize) -> (r: Option<(TableDef, usize)>)
    ensures
        r matches Some((t, q)) ==> q == p + enc_tabledef(t@).len() && prefix_at(
            b@,
            p as int,
            enc_tabledef(t@),
        ) && tabledef_encodable(t@),
        forall|w: TableDefV|
            tabledef_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_tabledef(w)) ==> (r matches Some(
                (t, q),
            ) && t@ == w),
{
    let r1 = read_u32(b, p);
    let (id, q1) = match r1 {
        None => {
            proof {
                assert forall|w: TableDefV|
                    tabledef_encodable(w) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_tabledef(w),
                    ) implies false by {
                    lemma_tabledef_split(b@, p as int, w);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|w: TableDefV|
            tabledef_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_tabledef(w)) implies w.0
            == id by {
            lemma_tabledef_split(b@, p as int, w);
            lemma_prefix_eq(b@, p as int, enc_u32(w.0), enc_u32(id));
        }
    }
    let r2 = parse_bytes(b, q1);
    let (name, q2) = match r2 {
        None => {
            proof {
                assert forall|w: TableDefV|
                    tabledef_encodable(w) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_tabledef(w),
                    ) implies false by {
                    lemma_tabledef_split(b@, p as int, w);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|w: TableDefV|
            tabledef_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_tabledef(w)) implies w.1
            == name@ by {
            lemma_tabledef_split(b@, p as int, w);
        }
    }
    let r3 = read_len(b, q2);
    let (n, q3) = match r3 {
        None => {
            proof {
                assert forall|w: TableDefV|
                    tabledef_encodable(w) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_tabledef(w),
                    ) implies false by {
                    lemma_tabledef_split(b@, p as int, w);
                    lemma_coldefs_len(w.2);
                    assert(prefix_at(b@, q2 as int, enc_len(w.2.len())));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|w: TableDefV|
            tabledef_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_tabledef(w)) implies w.2.len()
            == n by {
            lemma_tabledef_split(b@, p as int, w);
            lemma_prefix_eq(b@, q2 as int, enc_len(w.2.len()), enc_len(n as nat));
        }
    }
    let r4 = parse_coldefs(b, q3, n);
    let (cols, q4) = match r4 {
        None => {
            proof {
                assert forall|w: TableDefV|
                    tabledef_encodable(w) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_tabledef(w),
                    ) implies false by {
                    lemma_tabledef_split(b@, p as int, w);
                    assert(coldefs_ok(w.2));
                    assert(prefix_at(b@, q3 as int, enc_coldefs(w.2)));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|w: TableDefV|
            tabledef_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_tabledef(w)) implies w.2
            == cols.deep_view() && prefix_at(b@, q4 as int, enc_tail(w.3, w.4, w.5)) by {
            lemma_tabledef_split(b@, p as int, w);
            assert(coldefs_ok(w.2));
            assert(prefix_at(b@, q3 as int, enc_coldefs(w.2)));
        }
    }
    let r5 = parse_tail(b, q4);
    let (pk, on, unique, q5) = match r5 {
        None => {
            proof {
                assert forall|w: TableDefV|
                    tabledef_encodable(w) && #[trigger] prefix_at(
                        b@,
                        p as int,
                        enc_tabledef(w),
                    ) implies false by {
                    assert(prefix_at(b@, q4 as int, enc_tail(w.3, w.4, w.5)));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    let t = TableDef { id, name, cols, pk, on, unique };
    proof {
        lemma_tabledef_split(b@, p as int, t@);
        assert forall|w: TableDefV|
            tabledef_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_tabledef(w)) implies t@
            == w by {
            assert(prefix_at(b@, q4 as int, enc_tail(w.3, w.4, w.5)));
        }
    }
    Some((t, q5))
}

/// Parses the end of a definition (`enc_tail`).
fn parse_tail(b: &[u8], p: usize) -> (r: Option<(Vec<u32>, u32, bool, usize)>)
    ensures
        r matches Some((v, on, u, q)) ==> q == p + enc_tail(v@, on, u).len() && prefix_at(
            b@,
            p as int,
            enc_tail(v@, on, u),
        ) && len_ok(v@.len()),
        forall|s: Seq<u32>, on: u32, u: bool|
            len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, on, u)) ==> (r matches Some(
                (v, on2, u2, q),
            ) && v@ == s && on2 == on && u2 == u),
{
    let r1 = parse_pk(b, p);
    let (pk, q1) = match r1 {
        None => {
            proof {
                assert forall|s: Seq<u32>, on: u32, u: bool|
                    len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, on, u)) implies false by {
                    lemma_tail_split(b@, p as int, s, on, u);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|s: Seq<u32>, on: u32, u: bool|
            len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, on, u)) implies s
            == pk@ && prefix_at(b@, q1 as int, enc_u32(on)) && prefix_at(
            b@,
            q1 + 4,
            seq![flag_byte(u)],
        ) by {
            lemma_tail_split(b@, p as int, s, on, u);
        }
    }
    let r2 = read_u32(b, q1);
    let (on, q2) = match r2 {
        None => {
            proof {
                assert forall|s: Seq<u32>, on: u32, u: bool|
                    len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, on, u)) implies false by {
                    assert(prefix_at(b@, q1 as int, enc_u32(on)));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        assert forall|s: Seq<u32>, o: u32, u: bool|
            len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, o, u)) implies o
            == on by {
            assert(prefix_at(b@, q1 as int, enc_u32(o)));
            lemma_prefix_eq(b@, q1 as int, enc_u32(o), enc_u32(on));
        }
    }
    let r3 = read_flag(b, q2);
    let (unique, q3) = match r3 {
        None => {
            proof {
                assert forall|s: Seq<u32>, on: u32, u: bool|
                    len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, on, u)) implies false by {
                    assert(prefix_at(b@, q2 as int, seq![flag_byte(u)]));
                    lemma_prefix_byte(b@, q2 as int, flag_byte(u));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    proof {
        lemma_prefix_byte(b@, q2 as int, flag_byte(unique));
        lemma_tail_split(b@, p as int, pk@, on, unique);
        assert forall|s: Seq<u32>, o: u32, u: bool|
            len_ok(s.len()) && #[trigger] prefix_at(b@, p as int, enc_tail(s, o, u)) implies u
            == unique by {
            assert(prefix_at(b@, q2 as int, seq![flag_byte(u)]));
            lemma_prefix_byte(b@, q2 as int, flag_byte(u));
        }
    }
    Some((pk, on, unique, q3))
}

fn parse_op_create(b: &[u8], p: usize) -> (r: Option<(LogOp, usize)>)
    requires
        p < b@.len(),
        b@[p as int] == 1,
    ensures
        r matches Some((op, q)) ==> q == p + enc_op(op@).len() && prefix_at(
            b@,
            p as int,
            enc_op(op@),
        ) && op_encodable(op@),
        forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) ==> (r matches Some(
                (op, q),
            ) && op@ == w),
{
    let _ = b.len();
    let r1 = parse_tabledef(b, p + 1);
    match r1 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                }
            }
            None
        },
        Some((t, q)) => {
            proof {
                lemma_prefix_byte(b@, p as int, 1u8);
                lemma_prefix_cat(b@, p as int, seq![1u8], enc_tabledef(t@));
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies w
                    == LogOpV::CreateTable(t@) by {
                    lemma_op_split(b@, p as int, w);
                }
            }
            Some((LogOp::CreateTable(t), q))
        },
    }
}

fn parse_op_drop(b: &[u8], p: usize) -> (r: Option<(LogOp, usize)>)
    requires
        p < b@.len(),
        b@[p as int] == 2,
    ensures
        r matches Some((op, q)) ==> q == p + enc_op(op@).len() && prefix_at(
            b@,
            p as int,
            enc_op(op@),
        ) && op_encodable(op@),
        forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) ==> (r matches Some(
                (op, q),
            ) && op@ == w),
{
    let _ = b.len();
    let r1 = read_u32(b, p + 1);
    match r1 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                }
            }
            None
        },
        Some((t, q)) => {
            proof {
                lemma_prefix_byte(b@, p as int, 2u8);
                lemma_prefix_cat(b@, p as int, seq![2u8], enc_u32(t));
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies w
                    == LogOpV::DropTable(t) by {
                    lemma_op_split(b@, p as int, w);
                    match w {
                        LogOpV::DropTable(t2) => {
                            lemma_prefix_eq(b@, p + 1, enc_u32(t2), enc_u32(t));
                        },
                        _ => {},
                    }
                }
            }
            Some((LogOp::DropTable { table: t }, q))
        },
    }
}

fn parse_op_put(b: &[u8], p: usize) -> (r: Option<(LogOp, usize)>)
    requires
        p < b@.len(),
        b@[p as int] == 3,
    ensures
        r matches Some((op, q)) ==> q == p + enc_op(op@).len() && prefix_at(
            b@,
            p as int,
            enc_op(op@),
        ) && op_encodable(op@),
        forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) ==> (r matches Some(
                (op, q),
            ) && op@ == w),
{
    let _ = b.len();
    let r1 = read_u32(b, p + 1);
    let (t, q1) = match r1 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    let r2 = parse_key(b, q1);
    let (k, q2) = match r2 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                    match w {
                        LogOpV::Put(_, k2, _) => {
                            assert(prefix_at(b@, q1 as int, enc_lkey(k2)));
                        },
                        _ => {},
                    }
                }
            }
            return None;
        },
        Some(y) => y,
    };
    let r3 = parse_row(b, q2);
    let (row, q3) = match r3 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                    match w {
                        LogOpV::Put(_, k2, rw) => {
                            assert(prefix_at(b@, q1 as int, enc_lkey(k2)));
                            assert(k2 == log_key(k));
                            assert(prefix_at(b@, q2 as int, enc_row(rw)));
                        },
                        _ => {},
                    }
                }
            }
            return None;
        },
        Some(y) => y,
    };
    proof {
        lemma_prefix_byte(b@, p as int, 3u8);
        lemma_prefix_cat4(
            b@,
            p as int,
            seq![3u8],
            enc_u32(t),
            enc_lkey(log_key(k)),
            enc_row(row.deep_view()),
        );
        assert forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies w
            == LogOpV::Put(t, log_key(k), row.deep_view()) by {
            lemma_op_split(b@, p as int, w);
            match w {
                LogOpV::Put(t2, k2, rw) => {
                    lemma_prefix_eq(b@, p + 1, enc_u32(t2), enc_u32(t));
                    assert(prefix_at(b@, q1 as int, enc_lkey(k2)));
                    assert(k2 == log_key(k));
                    assert(prefix_at(b@, q2 as int, enc_row(rw)));
                },
                _ => {},
            }
        }
    }
    Some((LogOp::Put { table: t, key: k, row }, q3))
}

fn parse_op_del(b: &[u8], p: usize) -> (r: Option<(LogOp, usize)>)
    requires
        p < b@.len(),
        b@[p as int] == 4,
    ensures
        r matches Some((op, q)) ==> q == p + enc_op(op@).len() && prefix_at(
            b@,
            p as int,
            enc_op(op@),
        ) && op_encodable(op@),
        forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) ==> (r matches Some(
                (op, q),
            ) && op@ == w),
{
    let _ = b.len();
    let r1 = read_u32(b, p + 1);
    let (t, q1) = match r1 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                }
            }
            return None;
        },
        Some(x) => x,
    };
    let r2 = parse_key(b, q1);
    let (k, q2) = match r2 {
        None => {
            proof {
                assert forall|w: LogOpV|
                    op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                    lemma_op_split(b@, p as int, w);
                    match w {
                        LogOpV::Del(_, k2) => {
                            assert(prefix_at(b@, q1 as int, enc_lkey(k2)));
                        },
                        _ => {},
                    }
                }
            }
            return None;
        },
        Some(y) => y,
    };
    proof {
        lemma_prefix_byte(b@, p as int, 4u8);
        lemma_prefix_cat3(b@, p as int, seq![4u8], enc_u32(t), enc_lkey(log_key(k)));
        assert forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies w
            == LogOpV::Del(t, log_key(k)) by {
            lemma_op_split(b@, p as int, w);
            match w {
                LogOpV::Del(t2, k2) => {
                    lemma_prefix_eq(b@, p + 1, enc_u32(t2), enc_u32(t));
                    assert(prefix_at(b@, q1 as int, enc_lkey(k2)));
                },
                _ => {},
            }
        }
    }
    Some((LogOp::Del { table: t, key: k }, q2))
}

fn parse_op(b: &[u8], p: usize) -> (r: Option<(LogOp, usize)>)
    ensures
        r matches Some((op, q)) ==> q == p + enc_op(op@).len() && prefix_at(
            b@,
            p as int,
            enc_op(op@),
        ) && op_encodable(op@),
        forall|w: LogOpV|
            op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) ==> (r matches Some(
                (op, q),
            ) && op@ == w),
{
    if p >= b.len() {
        proof {
            assert forall|w: LogOpV|
                op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                lemma_op_split(b@, p as int, w);
            }
        }
        return None;
    }
    let tag = b[p];
    if tag == 1 {
        parse_op_create(b, p)
    } else if tag == 2 {
        parse_op_drop(b, p)
    } else if tag == 3 {
        parse_op_put(b, p)
    } else if tag == 4 {
        parse_op_del(b, p)
    } else {
        proof {
            assert forall|w: LogOpV|
                op_encodable(w) && #[trigger] prefix_at(b@, p as int, enc_op(w)) implies false by {
                lemma_op_split(b@, p as int, w);
            }
        }
        None
    }
}

/// Parses `n` operations.
fn parse_ops(b: &[u8], p: usize, n: usize) -> (r: Option<(Vec<LogOp>, usize)>)
    requires
        p <= b@.len(),
    ensures
        r matches Some((ops, q)) ==> ops.deep_view().len() == n && q == p + enc_ops(
            ops.deep_view(),
        ).len() && prefix_at(b@, p as int, enc_ops(ops.deep_view())) && ops_ok(ops.deep_view()),
        forall|s: Seq<LogOpV>|
            s.len() == n && ops_ok(s) && #[trigger] prefix_at(b@, p as int, enc_ops(s)) ==> (r matches Some(
                (ops, q),
            ) && ops.deep_view() == s),
{
    // The count is untrusted. Seed at most one block of operation
    // storage and never more bytes than remain in the payload.
    let bytes = (b.len() - p).min(crate::frame::BLOCK_SIZE);
    let room = bytes / core::mem::size_of::<LogOp>().max(1);
    let mut ops: Vec<LogOp> = Vec::with_capacity(n.min(room));
    let mut q = p;
    let mut i: usize = 0;
    assert(ops.deep_view() =~= Seq::<LogOpV>::empty());
    assert(b@.subrange(p as int, p as int) =~= Seq::<u8>::empty());
    while i < n
        invariant
            i <= n,
            p <= q <= b@.len(),
            ops.deep_view().len() == i,
            q == p + enc_ops(ops.deep_view()).len(),
            prefix_at(b@, p as int, enc_ops(ops.deep_view())),
            ops_ok(ops.deep_view()),
            forall|s: Seq<LogOpV>|
                s.len() == n && ops_ok(s) && #[trigger] prefix_at(b@, p as int, enc_ops(s))
                    ==> ops.deep_view() == s.take(i as int),
        decreases n - i,
    {
        let r1 = parse_op(b, q);
        match r1 {
            None => {
                proof {
                    assert forall|s: Seq<LogOpV>|
                        s.len() == n && ops_ok(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_ops(s),
                        ) implies false by {
                        lemma_ops_step(b@, p as int, s, i as int);
                        assert(op_encodable(s[i as int]));
                        assert(prefix_at(b@, q as int, enc_op(s[i as int])));
                    }
                }
                return None;
            },
            Some((op, q2)) => {
                let ghost old_dv = ops.deep_view();
                ops.push(op);
                proof {
                    assert(ops.deep_view() =~= old_dv.push(op@));
                    assert(ops.deep_view().drop_last() =~= old_dv);
                    lemma_prefix_cat(b@, p as int, enc_ops(old_dv), enc_op(op@));
                    assert forall|s: Seq<LogOpV>|
                        s.len() == n && ops_ok(s) && #[trigger] prefix_at(
                            b@,
                            p as int,
                            enc_ops(s),
                        ) implies ops.deep_view() == s.take(i + 1) by {
                        lemma_ops_step(b@, p as int, s, i as int);
                        assert(op_encodable(s[i as int]));
                        assert(prefix_at(b@, q as int, enc_op(s[i as int])));
                        assert(s.take(i + 1) =~= s.take(i as int).push(s[i as int]));
                    }
                }
                q = q2;
                i += 1;
            },
        }
    }
    proof {
        assert forall|s: Seq<LogOpV>|
            s.len() == n && ops_ok(s) && #[trigger] prefix_at(
                b@,
                p as int,
                enc_ops(s),
            ) implies ops.deep_view() == s by {
            assert(s.take(n as int) =~= s);
        }
    }
    Some((ops, q))
}

/// Exact inverse of `enc_record` on encodable records.
pub fn decode_record(b: &[u8]) -> (r: Option<EpochRecord>)
    ensures
        r matches Some(rec) ==> enc_record(rec@) == b@ && record_encodable(rec@),
        forall|rv: RecordV|
            record_encodable(rv) && #[trigger] enc_record(rv) == b@ ==> (r matches Some(rec)
                && rec@ == rv),
{
    proof {
        lemma_prefix_whole(b@);
        assert forall|rv: RecordV| #[trigger] enc_record(rv) == b@ implies prefix_at(
            b@,
            0,
            enc_u64(rv.0),
        ) && prefix_at(b@, 8, enc_len(rv.1.len())) && prefix_at(b@, 16, enc_ops(rv.1)) && b@.len()
            == 16 + enc_ops(rv.1).len() by {
            lemma_record_split(b@, rv);
        }
    }
    let r1 = read_u64(b, 0);
    let (epoch, q1) = match r1 {
        None => {
            return None;
        },
        Some(x) => x,
    };
    let r2 = read_len(b, q1);
    let (n, q2) = match r2 {
        None => {
            proof {
                assert forall|rv: RecordV|
                    record_encodable(rv) && #[trigger] enc_record(rv) == b@ implies false by {
                    lemma_ops_len(rv.1);
                    assert(prefix_at(b@, 8, enc_len(rv.1.len())));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    let r3 = parse_ops(b, q2, n);
    let (ops, q3) = match r3 {
        None => {
            proof {
                assert forall|rv: RecordV|
                    record_encodable(rv) && #[trigger] enc_record(rv) == b@ implies false by {
                    lemma_prefix_eq(b@, 8, enc_len(rv.1.len()), enc_len(n as nat));
                    assert(ops_ok(rv.1));
                    assert(prefix_at(b@, 16, enc_ops(rv.1)));
                }
            }
            return None;
        },
        Some(x) => x,
    };
    if q3 != b.len() {
        proof {
            assert forall|rv: RecordV|
                record_encodable(rv) && #[trigger] enc_record(rv) == b@ implies false by {
                lemma_prefix_eq(b@, 8, enc_len(rv.1.len()), enc_len(n as nat));
                assert(ops_ok(rv.1));
                assert(prefix_at(b@, 16, enc_ops(rv.1)));
            }
        }
        return None;
    }
    let rec = EpochRecord { epoch, ops };
    proof {
        lemma_record_split(b@, rec@);
        assert(b@.subrange(0, b@.len() as int) =~= b@);
        assert forall|rv: RecordV|
            record_encodable(rv) && #[trigger] enc_record(rv) == b@ implies rec@ == rv by {
            lemma_prefix_eq(b@, 0, enc_u64(rv.0), enc_u64(epoch));
            lemma_prefix_eq(b@, 8, enc_len(rv.1.len()), enc_len(n as nat));
            assert(ops_ok(rv.1));
            assert(prefix_at(b@, 16, enc_ops(rv.1)));
        }
    }
    Some(rec)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cursor_matches_decoder_at_every_prefix() {
        use super::cursor::{Advance, RecordCursor};

        fn check(b: &[u8]) {
            for end in 0..b.len().min(16) {
                assert!(RecordCursor::start(&b[..end]).is_none());
                assert!(decode_record(&b[..end]).is_none());
            }
            let Some(mut c) = RecordCursor::start(b) else { return };
            let mut at = 16;
            let mut r = EpochRecord { epoch: c.epoch(), ops: vec![] };
            for end in 16..=b.len() {
                let whole = decode_record(&b[..end]);
                loop {
                    match c.advance(&b[at..end]) {
                        Advance::Op(op, n) => {
                            assert!(n > 0 && n <= end - at);
                            at += n;
                            r.ops.push(op);
                        },
                        Advance::Exact => {
                            assert_eq!(enc(&whole.unwrap()), enc(&r));
                            assert_eq!(at, end);
                            break;
                        },
                        Advance::Pending => {
                            assert!(whole.is_none());
                            break;
                        },
                        Advance::Invalid => {
                            assert!((end..=b.len()).all(|i| decode_record(&b[..i]).is_none()));
                            return;
                        },
                    }
                }
            }
        }

        let mut b = enc(&sample());
        check(&b);
        for i in 0..b.len() {
            b[i] ^= 0xff;
            check(&b);
            b[i] ^= 0xff;
        }
        check(&[0; 20]);
        check(&[255; 16]);
        b[8..16].fill(255);
        check(&b);
    }

    #[test]
    fn cursor_distinguishes_terminal_from_uncertain_prefixes() {
        use super::cursor::{Advance, RecordCursor};

        let mut zero = RecordCursor::start(&[0; 16]).unwrap();
        assert!(matches!(zero.advance(&[]), Advance::Exact));
        assert!(matches!(zero.advance(&[0]), Advance::Invalid));

        let mut c = RecordCursor::start(&[255; 16]).unwrap();
        assert!(matches!(c.advance(&[]), Advance::Pending));
        assert!(matches!(c.advance(&[255]), Advance::Invalid));
        // A bad key tag cannot be repaired, but parse_op returns the
        // same failure as for incomplete input. LAST must reject both.
        assert!(matches!(c.advance(&[4, 0, 0, 0, 0, 255]), Advance::Pending | Advance::Invalid));
    }

    fn sample() -> EpochRecord {
        EpochRecord {
            epoch: 0x0102_0304_0506_0708,
            ops: vec![
                LogOp::CreateTable(TableDef {
                    id: 7,
                    name: b"users".to_vec(),
                    cols: vec![
                        ColDef { name: b"id".to_vec(), ty: ColType::Int, not_null: true },
                        ColDef { name: b"name".to_vec(), ty: ColType::Text, not_null: false },
                    ],
                    pk: vec![1, 0],
                    on: 0,
                    unique: false,
                }),
                LogOp::CreateTable(TableDef { id: 8, name: vec![], cols: vec![], pk: vec![], on: 0, unique: false }),
                LogOp::Put {
                    table: 7,
                    key: Key::W(5),
                    row: vec![
                        Value::Int(-5),
                        Value::Text(b"bob".to_vec()),
                        Value::Text(vec![]),
                        Value::Null,
                        Value::Bool(true),
                        Value::Bool(false),
                        Value::Int(i64::MIN),
                        Value::Int(i64::MAX),
                    ],
                },
                LogOp::Put { table: 8, key: Key::B(b"k".to_vec()), row: vec![] },
                LogOp::Del { table: 7, key: Key::W(u64::MAX) },
                LogOp::Del { table: 7, key: Key::B(vec![0; 8]) },
                LogOp::DropTable { table: 8 },
                LogOp::CreateTable(TableDef {
                    id: 9,
                    name: b"users_name".to_vec(),
                    cols: vec![ColDef { name: b"name".to_vec(), ty: ColType::Text, not_null: false }],
                    pk: vec![1],
                    on: 7,
                    unique: true,
                }),
            ],
        }
    }

    fn enc(r: &EpochRecord) -> Vec<u8> {
        let mut v = Vec::new();
        encode_record(r, &mut v);
        v
    }

    fn one_op(op: LogOp) -> Vec<u8> {
        enc(&EpochRecord { epoch: 1, ops: vec![op] })
    }

    #[test]
    fn roundtrip() {
        let r = sample();
        let b = enc(&r);
        let d = decode_record(&b).expect("valid encoding decodes");
        assert_eq!(d.epoch, r.epoch);
        assert_eq!(d.ops.len(), r.ops.len());
        match (&d.ops[0], &d.ops[2]) {
            (LogOp::CreateTable(t), LogOp::Put { table, key, row }) => {
                assert_eq!(
                    (t.id, t.name.as_slice(), t.cols.len(), t.pk.as_slice()),
                    (7, &b"users"[..], 2, &[1u32, 0][..])
                );
                assert_eq!(t.cols[1].name, b"name".to_vec());
                assert_eq!(t.cols[1].ty, ColType::Text);
                assert!(t.cols[0].not_null && !t.cols[1].not_null);
                assert_eq!((*table, key), (7, &Key::W(5)));
                assert_eq!(row[1], Value::Text(b"bob".to_vec()));
                assert_eq!(row[6], Value::Int(i64::MIN));
                assert_eq!(row[4], Value::Bool(true));
            },
            _ => panic!("wrong op kinds"),
        }
        match (&d.ops[1], &d.ops[3], &d.ops[5]) {
            (LogOp::CreateTable(t), LogOp::Put { key: k, .. }, LogOp::Del { key: l, .. }) => {
                assert!(t.pk.is_empty());
                assert_eq!(k, &Key::B(b"k".to_vec()));
                // Eight bytes stay a byte string.
                assert_eq!(l, &Key::B(vec![0; 8]));
            },
            _ => panic!("wrong op kinds"),
        }
        match (&d.ops[0], &d.ops[7]) {
            (LogOp::CreateTable(t), LogOp::CreateTable(x)) => {
                assert_eq!((t.on, t.unique), (0, false));
                assert_eq!((x.id, x.on, x.unique, x.pk.as_slice()), (9, 7, true, &[1u32][..]));
            },
            _ => panic!("wrong op kinds"),
        }
        // Re-encoding the decoded record gives the same bytes.
        assert_eq!(enc(&d), b);

        let empty = EpochRecord { epoch: 0, ops: vec![] };
        let b = enc(&empty);
        assert_eq!(b.len(), 16);
        assert_eq!(enc(&decode_record(&b).unwrap()), b);
    }

    #[test]
    fn encode_appends() {
        let r = sample();
        let mut v = vec![9u8, 9];
        encode_record(&r, &mut v);
        encode_record(&r, &mut v);
        let one = enc(&r);
        assert_eq!(&v[..2], &[9, 9]);
        assert_eq!(&v[2..2 + one.len()], &one[..]);
        assert_eq!(&v[2 + one.len()..], &one[..]);
    }

    #[test]
    fn rejects_trailing_and_truncated() {
        let b = enc(&sample());
        let mut t = b.clone();
        t.push(0);
        assert!(decode_record(&t).is_none());
        for n in 0..b.len() {
            assert!(decode_record(&b[..n]).is_none(), "prefix of length {n} accepted");
        }
    }

    #[test]
    fn keys_keep_their_shape() {
        let keys = [Key::W(0), Key::W(u64::MAX), Key::B(vec![]), Key::B(vec![0; 8]), Key::B(vec![7; 9])];
        for key in keys {
            let b = one_op(LogOp::Del { table: 2, key: key.clone() });
            // epoch(8) count(8) op-tag(1) table(4) key-tag(1) ...
            assert_eq!(b.len(), 16 + 1 + 4 + 1 + if let Key::B(v) = &key { 8 + v.len() } else { 8 });
            match &decode_record(&b).expect("valid encoding decodes").ops[0] {
                LogOp::Del { table: 2, key: k } => assert_eq!(k, &key),
                _ => panic!("wrong op kind"),
            }
        }
    }

    #[test]
    fn rejects_bad_tags_and_flags() {
        // epoch(8) count(8) op-tag(1) ...
        let mut b = one_op(LogOp::Del { table: 1, key: Key::W(2) });
        assert!(decode_record(&b).is_some());
        for tag in [0u8, 5, 255] {
            b[16] = tag;
            assert!(decode_record(&b).is_none(), "op tag {tag} accepted");
        }

        // Put: op-tag(1) table(4) key-tag(1) key(8) row-len(8) value-tag(1)
        // payload
        let base = one_op(LogOp::Put { table: 1, key: Key::W(2), row: vec![Value::Bool(true)] });
        assert!(decode_record(&base).is_some());
        let kt = 16 + 1 + 4;
        assert_eq!(base[kt], 0);
        for tag in [2u8, 255] {
            let mut b = base.clone();
            b[kt] = tag;
            assert!(decode_record(&b).is_none(), "key tag {tag} accepted");
        }
        let vt = kt + 1 + 8 + 8;
        assert_eq!(base[vt], 3);
        for tag in [4u8, 200] {
            let mut b = base.clone();
            b[vt] = tag;
            assert!(decode_record(&b).is_none(), "value tag {tag} accepted");
        }
        let mut b = base.clone();
        b[vt + 1] = 2; // bool byte must be 0 or 1
        assert!(decode_record(&b).is_none());

        // CreateTable: op-tag(1) id(4) name-len(8) name(1) ncols(8)
        //   col: name-len(8) name(1) coltype(1) not-null(1)
        //   then pk-len(8) on(4) unique(1)
        let base = one_op(LogOp::CreateTable(TableDef {
            id: 3,
            name: b"t".to_vec(),
            cols: vec![ColDef { name: b"c".to_vec(), ty: ColType::Int, not_null: true }],
            pk: vec![],
            on: 0,
            unique: false,
        }));
        assert!(decode_record(&base).is_some());
        let col = 16 + 1 + 4 + 8 + 1 + 8;
        let ty = col + 8 + 1;
        let nn = ty + 1;
        let pk = nn + 1;
        assert_eq!((base[ty], base[nn], &base[pk..]), (0, 1, &[0u8; 13][..]));
        // A pk count with no columns after it, or a huge one, or a bad
        // unique flag.
        for (at, v) in [(ty, 2u8), (nn, 2), (pk, 1), (pk + 7, 1), (pk + 12, 2)] {
            let mut b = base.clone();
            b[at] = v;
            assert!(decode_record(&b).is_none(), "byte {at} = {v} accepted");
        }

        // A huge count must be rejected without allocating.
        let mut b = enc(&EpochRecord { epoch: 1, ops: vec![] });
        b[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(decode_record(&b).is_none());
    }
}
