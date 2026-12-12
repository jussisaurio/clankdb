//! Block framing and crash recovery.
//!
//! Block layout (4096 bytes):
//!   0..4   magic "CLNK" (u32 LE 0x4B4E4C43)
//!   4..12  generation (u64)        — one generation per log file
//!   12..20 block number (u64)      — position in the file
//!   20..24 payload length (u32)    — <= PAYLOAD_MAX
//!   24     flags: FIRST=1, LAST=2
//!   25..28 reserved, zero
//!   28..36 mark (u64)              — blocks of the file that were durable
//!                                    when the block's record was framed
//!   36..40 CRC32C of the whole block with this field zeroed
//!   40..   payload, zero padded
//!
//! The mark lets recovery tell a torn tail from a bad block in the durable
//! part of the log: every block of the intended log has a mark at most the
//! durable prefix, so a valid block after the point where recovery stopped
//! whose mark is past that point shows that recovery stopped inside the
//! durable prefix (`tail_ok`, `lemma_tail_crash`, `tail_witness`).
use crate::codec::*;
use crate::crc::*;
use vstd::bytes::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

broadcast use crate::codec::le::group_le;

pub const BLOCK_SIZE: usize = 4096;

pub const HEADER_SIZE: usize = 40;

pub const PAYLOAD_MAX: usize = 4056;

pub const MAGIC: u32 = 0x4B4E4C43;

pub const FLAG_FIRST: u8 = 1;

pub const FLAG_LAST: u8 = 2;

pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

/// Header bytes 0..36 (everything before the CRC).
pub open spec fn header_prefix(gen: u64, no: u64, plen: u32, flags: u8, mark: u64) -> Seq<u8> {
    spec_u32_to_le_bytes(MAGIC) + spec_u64_to_le_bytes(gen) + spec_u64_to_le_bytes(no)
        + spec_u32_to_le_bytes(plen) + seq![flags, 0u8, 0u8, 0u8] + spec_u64_to_le_bytes(mark)
}

/// The canonical block carrying `chunk` (requires chunk.len() <= PAYLOAD_MAX).
pub open spec fn block_bytes(gen: u64, no: u64, mark: u64, flags: u8, chunk: Seq<u8>) -> Seq<u8> {
    let pre = header_prefix(gen, no, chunk.len() as u32, flags, mark);
    let body = chunk + zeros((PAYLOAD_MAX - chunk.len()) as nat);
    pre + spec_u32_to_le_bytes(spec_crc32c(pre + zeros(4) + body)) + body
}

/// `b` is a valid block for position `no` of generation `gen`: it is exactly
/// the canonical block for the length, flags and mark it declares.
pub open spec fn block_valid(gen: u64, no: u64, b: Seq<u8>) -> bool {
    b.len() == BLOCK_SIZE && {
        let plen = spec_u32_from_le_bytes(b.subrange(20, 24));
        let flags = b[24];
        &&& plen <= PAYLOAD_MAX
        &&& flags < 4
        &&& b == block_bytes(gen, no, blk_mark(b), flags, b.subrange(40, 40 + plen))
    }
}

pub open spec fn nblocks(n: nat) -> nat {
    if n == 0 {
        1
    } else {
        ((n + PAYLOAD_MAX - 1) as int / (PAYLOAD_MAX as int)) as nat
    }
}

pub open spec fn chunk_of(payload: Seq<u8>, i: nat) -> Seq<u8> {
    let s = i * PAYLOAD_MAX;
    let e = if s + PAYLOAD_MAX <= payload.len() {
        s + PAYLOAD_MAX
    } else {
        payload.len() as int
    };
    payload.subrange(s as int, e)
}

pub open spec fn frame_flags(i: nat, k: nat) -> u8 {
    ((if i == 0 {
        FLAG_FIRST
    } else {
        0u8
    }) + (if i + 1 == k {
        FLAG_LAST
    } else {
        0u8
    })) as u8
}

/// The blocks a payload is framed into, numbered from `first`, each with
/// mark `mark`.
pub open spec fn frame(gen: u64, first: nat, mark: u64, payload: Seq<u8>) -> Seq<Seq<u8>> {
    let k = nblocks(payload.len());
    Seq::new(
        k,
        |i: int|
            block_bytes(
                gen,
                (first + i) as u64,
                mark,
                frame_flags(i as nat, k),
                chunk_of(payload, i as nat),
            ),
    )
}

pub open spec fn flatten(s: Seq<Seq<u8>>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        flatten(s.drop_last()) + s.last()
    }
}

/// The mark of record `k`: entry `k` of `ms`, or 0 past its end. A record
/// keeps its mark when later records are added or dropped.
pub open spec fn mark_of(ms: Seq<u64>, k: int) -> u64 {
    if 0 <= k < ms.len() {
        ms[k]
    } else {
        0
    }
}

/// The blocks of a log containing `recs`, in order, numbered from 0; record
/// `k` carries mark `mark_of(ms, k)`.
pub open spec fn log_blocks(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>) -> Seq<Seq<u8>>
    decreases recs.len(),
{
    if recs.len() == 0 {
        Seq::empty()
    } else {
        let prev = log_blocks(gen, recs.drop_last(), ms);
        prev + frame(gen, prev.len(), mark_of(ms, recs.len() - 1), enc_record(recs.last()))
    }
}

/// Split a byte image into whole blocks (a trailing partial block is ignored).
pub open spec fn disk_blocks(disk: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(
        disk.len() / (BLOCK_SIZE as nat),
        |i: int| disk.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE),
    )
}

/// CRASH MODEL. The log intended to contain `recs`, with marks `ms`, was
/// written to a file of generation `gen`, the first `synced` records were
/// made durable (fsync completed), and then the machine crashed. No record's
/// mark is past the durable prefix (the writer marks a record with the
/// blocks that were durable when it framed it). Then on disk:
/// * every block of the durable records is intact, and
/// * every other block either is the intended block for its position, or is
///   *not* a valid block for its position (torn, stale, zero, garbage: the
///   CRC/magic/generation/position check rejects it).
///
/// Storage-device and environment assumptions encoded by this predicate
/// (they are assumptions, not theorems; `recover` is proven correct for every
/// disk image that satisfies them):
/// 1. Durability: blocks written before a completed fsync are read back
///    exactly as written (first clause on `0 <= i < sb`).
/// 2. Un-synced blocks may be lost or torn: a block after the durable prefix
///    may hold the intended bytes, old bytes, zeros, a mix of old and new
///    sectors, or garbage, and the file may be shorter or longer than the
///    intended log (any trailing partial block is ignored by `disk_blocks`).
/// 3. The device does not invent blocks valid for the current generation:
///    a block that is not the intended one never passes `block_valid` for
///    its position. This needs the generation `gen` to be fresh for this
///    file (never reused for different contents, also not by an earlier
///    incarnation of the same file), and it needs CRC32C collisions not to
///    happen: a torn or corrupted block whose header names this generation
///    and position is assumed to fail the CRC check. The CRC is modelled by
///    the uninterpreted `spec_crc32c`, so no proof depends on its value.
/// 4. Records are encodable and the intended log fits in `u64` block numbers.
///
/// Operational consequence: after `recover` returns `(recs, n)`, a writer that
/// continues the same generation must first truncate the file to `n` blocks
/// (or start a fresh generation). Otherwise stale valid blocks of this
/// generation that follow block `n` can survive a later crash, and the image
/// then no longer satisfies assumption 3.
pub open spec fn crash_ok(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    disk: Seq<Seq<u8>>,
) -> bool {
    let intended = log_blocks(gen, recs, ms);
    let sb = log_blocks(gen, recs.take(synced as int), ms).len();
    &&& synced <= recs.len()
    &&& forall|i: int| 0 <= i < recs.len() ==> record_encodable(#[trigger] recs[i])
    &&& forall|k: int| 0 <= k < recs.len() ==> #[trigger] mark_of(ms, k) <= sb
    &&& intended.len() <= u64::MAX
    &&& sb <= disk.len()
    &&& forall|i: int| 0 <= i < sb ==> #[trigger] disk[i] == intended[i]
    &&& forall|i: int|
        sb <= i < disk.len() ==> (i < intended.len() && #[trigger] disk[i] == intended[i])
            || !block_valid(gen, i as u64, disk[i])
}

// ------------------------------------------------------- block field views

/// Declared payload length of a block (bytes 20..24).
pub open spec fn blk_plen(b: Seq<u8>) -> nat {
    spec_u32_from_le_bytes(b.subrange(20, 24)) as nat
}

/// Flags byte of a block.
pub open spec fn blk_flags(b: Seq<u8>) -> u8 {
    b[24]
}

/// Payload bytes of a block, as declared by its length field.
pub open spec fn blk_chunk(b: Seq<u8>) -> Seq<u8> {
    b.subrange(40, 40 + blk_plen(b) as int)
}

/// Mark of a block (bytes 28..36).
pub open spec fn blk_mark(b: Seq<u8>) -> u64 {
    spec_u64_from_le_bytes(b.subrange(28, 36))
}

/// No block at or after block `n` that is valid for its position has a mark
/// past `n`. Under the crash model this holds where recovery stops
/// (`lemma_tail_crash`); where it fails, recovery stopped inside the durable
/// prefix, at a block that the device returned wrong.
pub open spec fn tail_ok(gen: u64, d: Seq<Seq<u8>>, n: int) -> bool {
    forall|j: int|
        n <= j < d.len() && block_valid(gen, j as u64, #[trigger] d[j]) ==> blk_mark(d[j]) <= n
}

pub open spec fn has_first(f: u8) -> bool {
    f == 1 || f == 3
}

pub open spec fn has_last(f: u8) -> bool {
    f == 2 || f == 3
}

/// Block `t` is valid for its position and carries FIRST exactly when it
/// starts the group that begins at block `i`.
pub open spec fn blk_ok_at(gen: u64, d: Seq<Seq<u8>>, i: int, t: int) -> bool {
    &&& block_valid(gen, t as u64, d[t])
    &&& (has_first(blk_flags(d[t])) <==> t == i)
}

/// Blocks `i..j` are acceptable members of the group starting at `i`, and
/// none of them closes the group.
pub open spec fn run_ok(gen: u64, d: Seq<Seq<u8>>, i: int, j: int) -> bool {
    forall|t: int| i <= t < j ==> #[trigger] blk_ok_at(gen, d, i, t) && !has_last(blk_flags(d[t]))
}

/// Concatenated payloads of blocks `i .. i + n`.
pub open spec fn group_payload(d: Seq<Seq<u8>>, i: int, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        group_payload(d, i, (n - 1) as nat) + blk_chunk(d[i + n - 1])
    }
}

/// Concatenation of the first `n` chunks of `payload`.
pub open spec fn chunks(payload: Seq<u8>, n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        chunks(payload, (n - 1) as nat) + chunk_of(payload, (n - 1) as nat)
    }
}

/// Recovery progress: under every crash scenario consistent with the disk,
/// the records found so far are the first `rs.len()` logged records and they
/// end at block `i`.
pub open spec fn rec_inv(gen: u64, d: Seq<Seq<u8>>, rs: Seq<RecordV>, i: int) -> bool {
    forall|recs: Seq<RecordV>, ms: Seq<u64>, synced: nat|
        #[trigger] crash_ok(gen, recs, ms, synced, d) ==> rs.len() <= recs.len() && rs == recs.take(
            rs.len() as int,
        ) && i == log_blocks(gen, rs, ms).len()
}

/// Stopping is justified: every durable record has been found.
pub open spec fn stop_ok(gen: u64, d: Seq<Seq<u8>>, rs: Seq<RecordV>) -> bool {
    forall|recs: Seq<RecordV>, ms: Seq<u64>, synced: nat|
        #[trigger] crash_ok(gen, recs, ms, synced, d) ==> synced <= rs.len()
}

/// Blocks `i..j` form a complete group: each valid for its position, FIRST
/// only on block `i`, LAST only on block `j - 1`.
pub open spec fn grp(gen: u64, d: Seq<Seq<u8>>, i: int, j: int) -> bool {
    &&& 0 <= i < j <= d.len()
    &&& run_ok(gen, d, i, j - 1)
    &&& blk_ok_at(gen, d, i, j - 1)
    &&& has_last(blk_flags(d[j - 1]))
}

/// The record that payload `b` encodes, if any.
pub open spec fn dec(b: Seq<u8>) -> Option<RecordV> {
    if exists|rv: RecordV| record_encodable(rv) && #[trigger] enc_record(rv) == b {
        Some(choose|rv: RecordV| record_encodable(rv) && #[trigger] enc_record(rv) == b)
    } else {
        None
    }
}

/// RECOVERY, FUNCTIONALLY. The records `recover` finds from block `i` on,
/// after `rs`, and the block it stops at: it reads complete groups until a
/// gap or a payload that decodes to no record.
pub open spec fn scan(gen: u64, d: Seq<Seq<u8>>, i: int, rs: Seq<RecordV>) -> (Seq<RecordV>, int)
    decreases d.len() - i,
{
    if exists|j: int| grp(gen, d, i, j) {
        let j = choose|j: int| grp(gen, d, i, j);
        match dec(group_payload(d, i, (j - i) as nat)) {
            Some(r) => scan(gen, d, j, rs.push(r)),
            None => (rs, i),
        }
    } else {
        (rs, i)
    }
}

/// A group has one end.
proof fn lemma_grp_unique(gen: u64, d: Seq<Seq<u8>>, i: int, j: int, k: int)
    requires
        grp(gen, d, i, j),
        grp(gen, d, i, k),
    ensures
        j == k,
{
    if j < k {
        assert(blk_ok_at(gen, d, i, j - 1));
    } else if k < j {
        assert(blk_ok_at(gen, d, i, k - 1));
    }
}

// ------------------------------------------------------------ arithmetic

proof fn lemma_nblocks(n: nat)
    ensures
        nblocks(n) >= 1,
        n == 0 ==> nblocks(n) == 1,
        n > 0 ==> (nblocks(n) - 1) * 4056 < n <= nblocks(n) * 4056,
{
    if n > 0 {
        let x = (n + 4055) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 4056);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(x, 4056);
        assert(nblocks(n) == x / 4056);
    }
}

/// `(n - 1) / PAYLOAD_MAX + 1` is the number of blocks of a non-empty payload.
proof fn lemma_nblocks_exec(n: nat)
    requires
        n > 0,
    ensures
        nblocks(n) == (n - 1) / 4056 + 1,
{
    let q = (n - 1) / 4056;
    let r = (n - 1) % 4056;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((n - 1) as int, 4056);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound((n - 1) as int, 4056);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        (n + 4055) as int,
        4056,
        q + 1,
        r,
    );
}

/// Block `j` of a disk image of `len` bytes lies inside the image.
proof fn lemma_blk_off(j: int, len: int)
    requires
        0 <= j < len / 4096,
        0 <= len,
    ensures
        (j + 1) * 4096 <= len,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, 4096);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(len, 4096);
}

// ------------------------------------------------------------ block lemmas

/// A canonical block is valid, and its header fields read back as written.
proof fn lemma_block_bytes(gen: u64, no: u64, mk: u64, f: u8, c: Seq<u8>)
    requires
        c.len() <= PAYLOAD_MAX,
        f < 4,
    ensures
        block_bytes(gen, no, mk, f, c).len() == BLOCK_SIZE,
        blk_plen(block_bytes(gen, no, mk, f, c)) == c.len(),
        blk_flags(block_bytes(gen, no, mk, f, c)) == f,
        blk_chunk(block_bytes(gen, no, mk, f, c)) == c,
        blk_mark(block_bytes(gen, no, mk, f, c)) == mk,
        block_valid(gen, no, block_bytes(gen, no, mk, f, c)),
{
    let b = block_bytes(gen, no, mk, f, c);
    let l = spec_u32_to_le_bytes(c.len() as u32);
    let ml = spec_u64_to_le_bytes(mk);
    let pre = header_prefix(gen, no, c.len() as u32, f, mk);
    let body = c + zeros((PAYLOAD_MAX - c.len()) as nat);
    assert(spec_u32_to_le_bytes(MAGIC).len() == 4);
    assert(spec_u64_to_le_bytes(gen).len() == 8);
    assert(spec_u64_to_le_bytes(no).len() == 8);
    assert(l.len() == 4);
    assert(ml.len() == 8);
    assert(spec_u32_to_le_bytes(spec_crc32c(pre + zeros(4) + body)).len() == 4);
    assert(pre.len() == 36);
    assert(b.subrange(20, 24) =~= l);
    assert(spec_u32_from_le_bytes(l) == c.len() as u32);
    assert(b[24] == f);
    assert(b.subrange(28, 36) =~= ml);
    assert(spec_u64_from_le_bytes(ml) == mk);
    assert(b.subrange(40, 40 + c.len() as int) =~= c);
}

proof fn lemma_frame_flags(t: nat, k: nat)
    requires
        t < k,
    ensures
        frame_flags(t, k) < 4,
        has_first(frame_flags(t, k)) <==> t == 0,
        has_last(frame_flags(t, k)) <==> t + 1 == k,
{
}

/// Facts about block `t` of the framing of `payload`.
proof fn lemma_frame_block(gen: u64, first: nat, mk: u64, payload: Seq<u8>, t: int)
    requires
        0 <= t < nblocks(payload.len()),
    ensures
        frame(gen, first, mk, payload).len() == nblocks(payload.len()),
        chunk_of(payload, t as nat).len() <= PAYLOAD_MAX,
        block_valid(gen, (first + t) as u64, frame(gen, first, mk, payload)[t]),
        blk_flags(frame(gen, first, mk, payload)[t]) == frame_flags(t as nat, nblocks(payload.len())),
        blk_chunk(frame(gen, first, mk, payload)[t]) == chunk_of(payload, t as nat),
        blk_mark(frame(gen, first, mk, payload)[t]) == mk,
        has_first(blk_flags(frame(gen, first, mk, payload)[t])) <==> t == 0,
        has_last(blk_flags(frame(gen, first, mk, payload)[t])) <==> t + 1 == nblocks(payload.len()),
{
    let k = nblocks(payload.len());
    lemma_nblocks(payload.len());
    assert(t * 4056 <= payload.len()) by {
        if payload.len() > 0 {
            assert(t * 4056 <= (k - 1) * 4056) by (nonlinear_arith)
                requires
                    t <= k - 1,
            ;
        }
    }
    lemma_frame_flags(t as nat, k);
    lemma_block_bytes(
        gen,
        (first + t) as u64,
        mk,
        frame_flags(t as nat, k),
        chunk_of(payload, t as nat),
    );
}

/// The chunks of a payload, concatenated in order, give back the payload.
proof fn lemma_chunks(payload: Seq<u8>, n: nat)
    requires
        n <= nblocks(payload.len()),
    ensures
        chunks(payload, n) == payload.subrange(
            0,
            if n * 4056 <= payload.len() {
                (n * 4056) as int
            } else {
                payload.len() as int
            },
        ),
    decreases n,
{
    let k = nblocks(payload.len());
    lemma_nblocks(payload.len());
    if n > 0 {
        lemma_chunks(payload, (n - 1) as nat);
        assert((n - 1) * 4056 <= payload.len()) by {
            if payload.len() > 0 {
                assert((n - 1) * 4056 <= (k - 1) * 4056) by (nonlinear_arith)
                    requires
                        n - 1 <= k - 1,
                ;
            }
        }
        assert(n * 4056 == (n - 1) * 4056 + 4056) by (nonlinear_arith);
        let e = if n * 4056 <= payload.len() {
            (n * 4056) as int
        } else {
            payload.len() as int
        };
        assert(chunks(payload, n) =~= payload.subrange(0, e));
    }
}

proof fn lemma_chunks_all(payload: Seq<u8>)
    ensures
        chunks(payload, nblocks(payload.len())) == payload,
{
    let k = nblocks(payload.len());
    lemma_nblocks(payload.len());
    lemma_chunks(payload, k);
    assert(payload.subrange(0, payload.len() as int) =~= payload);
}

proof fn lemma_flatten_take(s: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        flatten(s.take(i + 1)) == flatten(s.take(i)) + s[i],
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

// ------------------------------------------------------ log_blocks lemmas

proof fn lemma_log_take_snoc(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>, m: int)
    requires
        0 <= m < recs.len(),
    ensures
        log_blocks(gen, recs.take(m + 1), ms) == log_blocks(gen, recs.take(m), ms) + frame(
            gen,
            log_blocks(gen, recs.take(m), ms).len(),
            mark_of(ms, m),
            enc_record(recs[m]),
        ),
{
    assert(recs.take(m + 1).drop_last() =~= recs.take(m));
}

/// The log of a prefix of the records is a prefix of the log, and it grows
/// strictly with every record.
proof fn lemma_log_prefix(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>, m: int, n: int)
    requires
        0 <= m <= n <= recs.len(),
    ensures
        log_blocks(gen, recs.take(m), ms).len() <= log_blocks(gen, recs.take(n), ms).len(),
        m < n ==> log_blocks(gen, recs.take(m), ms).len() < log_blocks(gen, recs.take(n), ms).len(),
        forall|t: int|
            0 <= t < log_blocks(gen, recs.take(m), ms).len() ==> #[trigger] log_blocks(
                gen,
                recs.take(n),
                ms,
            )[t] == log_blocks(gen, recs.take(m), ms)[t],
    decreases n - m,
{
    if m < n {
        lemma_log_prefix(gen, recs, ms, m, n - 1);
        lemma_log_take_snoc(gen, recs, ms, n - 1);
        lemma_nblocks(enc_record(recs[n - 1]).len());
    }
}

proof fn lemma_take_all<T>(s: Seq<T>)
    ensures
        s.take(s.len() as int) == s,
{
    assert(s.take(s.len() as int) =~= s);
}

/// Where the framing of record `m` sits in the full log.
proof fn lemma_intended(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>, m: int)
    requires
        0 <= m < recs.len(),
    ensures
        log_blocks(gen, recs.take(m), ms).len() + nblocks(enc_record(recs[m]).len())
            == log_blocks(gen, recs.take(m + 1), ms).len(),
        log_blocks(gen, recs.take(m + 1), ms).len() <= log_blocks(gen, recs, ms).len(),
        forall|t: int|
            0 <= t < nblocks(enc_record(recs[m]).len()) ==> log_blocks(gen, recs, ms)[log_blocks(
                gen,
                recs.take(m),
                ms,
            ).len() + t] == #[trigger] frame(
                gen,
                log_blocks(gen, recs.take(m), ms).len(),
                mark_of(ms, m),
                enc_record(recs[m]),
            )[t],
{
    let l = log_blocks(gen, recs.take(m), ms).len();
    let f = frame(gen, l, mark_of(ms, m), enc_record(recs[m]));
    lemma_log_take_snoc(gen, recs, ms, m);
    lemma_log_prefix(gen, recs, ms, m + 1, recs.len() as int);
    lemma_take_all(recs);
    assert forall|t: int| 0 <= t < nblocks(enc_record(recs[m]).len()) implies log_blocks(
        gen,
        recs,
        ms,
    )[l + t] == #[trigger] f[t] by {
        assert(log_blocks(gen, recs.take(m + 1), ms)[l + t] == f[t]);
    }
}

/// Under the crash model, a block that is valid for its position is the
/// intended block.
proof fn lemma_valid_intended(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
    j: int,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
        0 <= j < d.len(),
        block_valid(gen, j as u64, d[j]),
    ensures
        j < log_blocks(gen, recs, ms).len(),
        d[j] == log_blocks(gen, recs, ms)[j],
{
    lemma_log_prefix(gen, recs, ms, synced as int, recs.len() as int);
    lemma_take_all(recs);
}

/// Under the crash model, valid blocks inside the framing of record `m` are
/// the framing blocks.
proof fn lemma_run_frame(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    i: int,
    t: int,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
        0 <= m < recs.len(),
        i == log_blocks(gen, recs.take(m), ms).len(),
        0 <= t < nblocks(enc_record(recs[m]).len()),
        i + t < d.len(),
        block_valid(gen, (i + t) as u64, d[i + t]),
    ensures
        d[i + t] == frame(gen, i as nat, mark_of(ms, m), enc_record(recs[m]))[t],
{
    lemma_valid_intended(gen, recs, ms, synced, d, i + t);
    lemma_intended(gen, recs, ms, m);
    assert(log_blocks(gen, recs, ms)[i + t] == frame(
        gen,
        i as nat,
        mark_of(ms, m),
        enc_record(recs[m]),
    )[t]);
}

/// The payload read from blocks that are a record's framing is the record's
/// encoding (prefix by prefix).
proof fn lemma_payload_frames(d: Seq<Seq<u8>>, i: int, gen: u64, mk: u64, e: Seq<u8>, n: nat)
    requires
        n <= nblocks(e.len()),
        0 <= i,
        i + nblocks(e.len()) <= d.len(),
        forall|t: int|
            0 <= t < nblocks(e.len()) ==> d[i + t] == #[trigger] frame(gen, i as nat, mk, e)[t],
    ensures
        group_payload(d, i, n) == chunks(e, n),
    decreases n,
{
    if n > 0 {
        lemma_payload_frames(d, i, gen, mk, e, (n - 1) as nat);
        let t = n - 1;
        assert(d[i + t] == frame(gen, i as nat, mk, e)[t]);
        lemma_frame_block(gen, i as nat, mk, e, t);
    }
}

/// A complete group (blocks `i..j`, LAST only on `j - 1`) that starts where
/// record `m` starts is exactly the framing of record `m`.
proof fn lemma_group(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    i: int,
    j: int,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
        0 <= m <= recs.len(),
        i == log_blocks(gen, recs.take(m), ms).len(),
        i < j <= d.len(),
        run_ok(gen, d, i, j - 1),
        blk_ok_at(gen, d, i, j - 1),
        has_last(blk_flags(d[j - 1])),
    ensures
        m < recs.len(),
        group_payload(d, i, (j - i) as nat) == enc_record(recs[m]),
        j == log_blocks(gen, recs.take(m + 1), ms).len(),
{
    assert(blk_ok_at(gen, d, i, i));
    lemma_valid_intended(gen, recs, ms, synced, d, i);
    if m == recs.len() {
        lemma_take_all(recs);
        assert(false);
    }
    let e = enc_record(recs[m]);
    let k = nblocks(e.len()) as int;
    let mk = mark_of(ms, m);
    let f = frame(gen, i as nat, mk, e);
    lemma_intended(gen, recs, ms, m);
    lemma_nblocks(e.len());
    if j - i > k {
        assert(blk_ok_at(gen, d, i, i + k - 1));
        lemma_run_frame(gen, recs, ms, synced, d, m, i, k - 1);
        lemma_frame_block(gen, i as nat, mk, e, k - 1);
        assert(false);
    }
    if j - i < k {
        lemma_run_frame(gen, recs, ms, synced, d, m, i, j - i - 1);
        lemma_frame_block(gen, i as nat, mk, e, j - i - 1);
        assert(false);
    }
    assert forall|t: int| 0 <= t < k implies d[i + t] == #[trigger] f[t] by {
        assert(blk_ok_at(gen, d, i, i + t));
        lemma_run_frame(gen, recs, ms, synced, d, m, i, t);
    }
    lemma_payload_frames(d, i, gen, mk, e, k as nat);
    lemma_chunks_all(e);
}

/// If reading the group that starts where record `m` starts fails at block
/// `j` (end of disk, invalid block, or FIRST in the wrong place), then
/// record `m` was not durable.
proof fn lemma_stop(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    i: int,
    j: int,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
        0 <= m <= recs.len(),
        i == log_blocks(gen, recs.take(m), ms).len(),
        i <= j <= d.len(),
        run_ok(gen, d, i, j),
        j == d.len() || !blk_ok_at(gen, d, i, j),
    ensures
        synced <= m,
{
    if m < synced {
        let e = enc_record(recs[m]);
        let k = nblocks(e.len()) as int;
        let mk = mark_of(ms, m);
        let f = frame(gen, i as nat, mk, e);
        let sb = log_blocks(gen, recs.take(synced as int), ms).len();
        lemma_intended(gen, recs, ms, m);
        lemma_log_prefix(gen, recs, ms, m + 1, synced as int);
        lemma_log_prefix(gen, recs, ms, synced as int, recs.len() as int);
        lemma_take_all(recs);
        lemma_nblocks(e.len());
        assert(i + k <= sb);
        if j >= i + k {
            assert(blk_ok_at(gen, d, i, i + k - 1));
            assert(d[i + k - 1] == log_blocks(gen, recs, ms)[i + k - 1]);
            assert(f[k - 1] == log_blocks(gen, recs, ms)[i + (k - 1)]);
            lemma_frame_block(gen, i as nat, mk, e, k - 1);
            assert(false);
        } else {
            let t = j - i;
            assert(d[j] == log_blocks(gen, recs, ms)[j]);
            assert(f[t] == log_blocks(gen, recs, ms)[i + t]);
            lemma_frame_block(gen, i as nat, mk, e, t);
            assert(blk_ok_at(gen, d, i, j));
            assert(false);
        }
    }
}

/// Decoding a record's encoding gives the record back.
pub proof fn lemma_dec_enc(r: RecordV)
    requires
        record_encodable(r),
    ensures
        dec(enc_record(r)) == Some(r),
{
    assert(record_encodable(r) && enc_record(r) == enc_record(r));
    let w = choose|w: RecordV| record_encodable(w) && #[trigger] enc_record(w) == enc_record(r);
    lemma_record_inj(w, r);
}

/// With no complete group at block `i`, the run from `i` ends at a block
/// that is missing or not acceptable, so `lemma_stop` applies.
proof fn lemma_no_grp(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    t: int,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
        0 <= m <= recs.len(),
        log_blocks(gen, recs.take(m), ms).len() <= t <= d.len(),
        run_ok(gen, d, log_blocks(gen, recs.take(m), ms).len() as int, t),
        !exists|j: int| grp(gen, d, log_blocks(gen, recs.take(m), ms).len() as int, j),
    ensures
        synced <= m,
    decreases d.len() - t,
{
    let i = log_blocks(gen, recs.take(m), ms).len() as int;
    if t == d.len() || !blk_ok_at(gen, d, i, t) {
        lemma_stop(gen, recs, ms, synced, d, m, i, t);
    } else if has_last(blk_flags(d[t])) {
        assert(grp(gen, d, i, t + 1));
    } else {
        assert(run_ok(gen, d, i, t + 1)) by {
            assert forall|u: int| i <= u < t + 1 implies #[trigger] blk_ok_at(gen, d, i, u) && !has_last(
                blk_flags(d[u]),
            ) by {
                if u < t {
                    assert(blk_ok_at(gen, d, i, u));
                }
            }
        }
        lemma_no_grp(gen, recs, ms, synced, d, m, t + 1);
    }
}

/// `scan` from where record `k` starts, having found the first `k`.
proof fn lemma_scan_from(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
    k: int,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
        0 <= k <= recs.len(),
        log_blocks(gen, recs.take(k), ms).len() <= d.len(),
    ensures
        exists|m: int|
            #![trigger recs.take(m)]
            k <= m <= recs.len() && synced <= m && scan(
                gen,
                d,
                log_blocks(gen, recs.take(k), ms).len() as int,
                recs.take(k),
            ) == (recs.take(m), log_blocks(gen, recs.take(m), ms).len() as int),
    decreases recs.len() - k,
{
    let i = log_blocks(gen, recs.take(k), ms).len() as int;
    if exists|j: int| grp(gen, d, i, j) {
        let j = choose|j: int| grp(gen, d, i, j);
        lemma_group(gen, recs, ms, synced, d, k, i, j);
        lemma_dec_enc(recs[k]);
        assert(recs.take(k).push(recs[k]) =~= recs.take(k + 1));
        assert(scan(gen, d, i, recs.take(k)) == scan(gen, d, j, recs.take(k + 1)));
        lemma_scan_from(gen, recs, ms, synced, d, k + 1);
    } else {
        lemma_no_grp(gen, recs, ms, synced, d, k, i);
        assert(scan(gen, d, i, recs.take(k)) == (recs.take(k), i));
    }
}

/// RECOVERY ON A CRASH IMAGE, AS A SPEC: under the crash model, `scan`
/// finds a prefix of the logged records that holds every durable one.
pub proof fn lemma_scan_crash(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
    ensures
        exists|m: int|
            #![trigger recs.take(m)]
            synced <= m <= recs.len() && scan(gen, d, 0, Seq::empty()) == (
                recs.take(m),
                log_blocks(gen, recs.take(m), ms).len() as int,
            ),
{
    assert(recs.take(0) =~= Seq::<RecordV>::empty());
    assert(log_blocks(gen, recs.take(0), ms).len() == 0);
    lemma_scan_from(gen, recs, ms, synced, d, 0);
}

/// Every block of the log has a mark at most `b` when every record's does.
proof fn lemma_log_marks(gen: u64, recs: Seq<RecordV>, ms: Seq<u64>, b: int)
    requires
        forall|k: int| 0 <= k < recs.len() ==> #[trigger] mark_of(ms, k) <= b,
    ensures
        forall|t: int|
            0 <= t < log_blocks(gen, recs, ms).len() ==> blk_mark(
                #[trigger] log_blocks(gen, recs, ms)[t],
            ) <= b,
    decreases recs.len(),
{
    if recs.len() > 0 {
        let r0 = recs.drop_last();
        let k = recs.len() - 1;
        lemma_log_marks(gen, r0, ms, b);
        let prev = log_blocks(gen, r0, ms);
        let e = enc_record(recs.last());
        assert(mark_of(ms, k) <= b);
        assert forall|t: int| 0 <= t < log_blocks(gen, recs, ms).len() implies blk_mark(
            #[trigger] log_blocks(gen, recs, ms)[t],
        ) <= b by {
            if t >= prev.len() {
                lemma_frame_block(gen, prev.len(), mark_of(ms, k), e, t - prev.len());
            } else {
                assert(log_blocks(gen, recs, ms)[t] == prev[t]);
            }
        }
    }
}

/// UNDER THE CRASH MODEL, RECOVERY STOPS AT A CUT: no valid block after the
/// point where `scan` stops has a mark past that point. A mark past it
/// (`tail_witness`) means the device returned a durable block wrong.
pub proof fn lemma_tail_crash(
    gen: u64,
    recs: Seq<RecordV>,
    ms: Seq<u64>,
    synced: nat,
    d: Seq<Seq<u8>>,
)
    requires
        crash_ok(gen, recs, ms, synced, d),
    ensures
        tail_ok(gen, d, scan(gen, d, 0, Seq::empty()).1),
{
    let sb = log_blocks(gen, recs.take(synced as int), ms).len() as int;
    lemma_scan_crash(gen, recs, ms, synced, d);
    let m = choose|m: int|
        #![trigger recs.take(m)]
        synced <= m <= recs.len() && scan(gen, d, 0, Seq::empty()) == (
            recs.take(m),
            log_blocks(gen, recs.take(m), ms).len() as int,
        );
    let n = scan(gen, d, 0, Seq::empty()).1;
    lemma_log_prefix(gen, recs, ms, synced as int, m);
    assert(sb <= n);
    lemma_log_marks(gen, recs, ms, sb);
    assert forall|j: int|
        n <= j < d.len() && block_valid(gen, j as u64, #[trigger] d[j]) implies blk_mark(d[j]) <= n by {
        lemma_valid_intended(gen, recs, ms, synced, d, j);
    }
}

// ------------------------------------------------------------ exec helpers

/// Appends the canonical block `no` carrying `chunk`.
fn write_block(gen: u64, no: u64, mark: u64, flags: u8, chunk: &[u8], out: &mut Vec<u8>)
    requires
        chunk@.len() <= PAYLOAD_MAX,
    ensures
        final(out)@ == old(out)@ + block_bytes(gen, no, mark, flags, chunk@),
{
    let ghost o = out@;
    let ghost pre = header_prefix(gen, no, chunk@.len() as u32, flags, mark);
    let ghost body = chunk@ + zeros((PAYLOAD_MAX - chunk@.len()) as nat);
    // One allocation for the block, not one per header field.
    out.reserve(BLOCK_SIZE);
    let start = out.len();
    push_u32(out, MAGIC);
    push_u64(out, gen);
    push_u64(out, no);
    push_u32(out, chunk.len() as u32);
    out.push(flags);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    push_u64(out, mark);
    assert(out@ =~= o + pre);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    out.extend_from_slice(chunk);
    let z = [0u8; PAYLOAD_MAX];
    assert(z@ =~= zeros(PAYLOAD_MAX as nat));
    out.extend_from_slice(slice_subrange(z.as_slice(), 0, PAYLOAD_MAX - chunk.len()));
    assert(out@ =~= o + (pre + zeros(4) + body));
    let end = out.len();
    assert(out@.subrange(start as int, end as int) =~= pre + zeros(4) + body);
    let c = crc32c(slice_subrange(out.as_slice(), start, end));
    let a = u32_le(c);
    out.set(start + 36, a[0]);
    out.set(start + 37, a[1]);
    out.set(start + 38, a[2]);
    out.set(start + 39, a[3]);
    assert(out@ =~= o + block_bytes(gen, no, mark, flags, chunk@));
}

/// Byte-wise equality of two slices.
pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r <==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    // Recovery compares a complete 4096-byte block in the common case.
    // The slice loads also work for unaligned frame and page headers.
    let mut i: usize = 0;
    while a.len() - i >= 8
        invariant
            i <= a.len(),
            a.len() == b.len(),
            a@.take(i as int) == b@.take(i as int),
        decreases a.len() - i,
    {
        let x = u64_from_le_bytes(slice_subrange(a, i, i + 8));
        let y = u64_from_le_bytes(slice_subrange(b, i, i + 8));
        if x != y {
            return false;
        }
        proof {
            let ca = a@.subrange(i as int, i + 8);
            let cb = b@.subrange(i as int, i + 8);
            lemma_auto_spec_u64_to_from_le_bytes();
            assert(spec_u64_to_le_bytes(spec_u64_from_le_bytes(ca)) == ca);
            assert(spec_u64_to_le_bytes(spec_u64_from_le_bytes(cb)) == cb);
            assert(a@.take(i + 8) =~= a@.take(i as int) + ca);
            assert(b@.take(i + 8) =~= b@.take(i as int) + cb);
        }
        i += 8;
    }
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

/// Checks block `no`. Returns its flags, payload length and mark iff it is
/// valid. `scratch` is reused working memory.
pub fn check_block(gen: u64, no: u64, b: &[u8], scratch: &mut Vec<u8>) -> (r: Option<(u8, usize, u64)>)
    requires
        b@.len() == BLOCK_SIZE,
    ensures
        r is Some <==> block_valid(gen, no, b@),
        r matches Some((f, n, m)) ==> f == blk_flags(b@) && n == blk_plen(b@) && n <= PAYLOAD_MAX
            && f < 4 && m == blk_mark(b@),
{
    let plen32 = u32_from_le_bytes(slice_subrange(b, 20, 24));
    let flags = b[24];
    if plen32 > PAYLOAD_MAX as u32 || flags >= 4 {
        return None;
    }
    let mark = u64_from_le_bytes(slice_subrange(b, 28, 36));
    let plen = plen32 as usize;
    scratch.clear();
    write_block(gen, no, mark, flags, slice_subrange(b, HEADER_SIZE, HEADER_SIZE + plen), scratch);
    assert(scratch@ =~= block_bytes(gen, no, blk_mark(b@), flags, b@.subrange(40, 40 + plen)));
    // write_block copied the declared payload from b and checksummed
    // the whole canonical block. Compare every generated byte (header,
    // including the CRC, and padding), without rereading the copied span.
    let end = HEADER_SIZE + plen;
    assert(scratch@.len() == BLOCK_SIZE);
    assert(scratch@.subrange(HEADER_SIZE as int, end as int) =~= b@.subrange(HEADER_SIZE as int, end as int));
    let frame = scratch.as_slice();
    if bytes_eq(slice_subrange(frame, 0, HEADER_SIZE), slice_subrange(b, 0, HEADER_SIZE))
        && bytes_eq(slice_subrange(frame, end, BLOCK_SIZE), slice_subrange(b, end, BLOCK_SIZE)) {
        proof {
            assert forall|i: int| 0 <= i < BLOCK_SIZE implies #[trigger] frame@[i] == b@[i] by {
                if i < HEADER_SIZE {
                    assert(frame@.take(HEADER_SIZE as int)[i] == b@.take(HEADER_SIZE as int)[i]);
                } else if i < end {
                    assert(frame@.subrange(HEADER_SIZE as int, end as int)[i - HEADER_SIZE]
                        == b@.subrange(HEADER_SIZE as int, end as int)[i - HEADER_SIZE]);
                } else {
                    assert(frame@.subrange(end as int, BLOCK_SIZE as int)[i - end]
                        == b@.subrange(end as int, BLOCK_SIZE as int)[i - end]);
                }
            }
            assert(frame@ =~= b@);
        }
        Some((flags, plen, mark))
    } else {
        None
    }
}

/// Reads the group of blocks that starts at block `i`: blocks `i..j`, all
/// valid, FIRST only on block `i`, LAST only on block `j - 1`. Returns the
/// concatenated payload, `j`, and whether a complete group was found. On
/// failure, `j` is the block at which reading stopped.
fn read_group(gen: u64, disk: &[u8], i: usize, scratch: &mut Vec<u8>) -> (r: (Vec<u8>, usize, bool))
    requires
        i <= disk@.len() / (BLOCK_SIZE as nat),
    ensures
        i <= r.1 <= disk_blocks(disk@).len(),
        r.2 ==> i < r.1 && run_ok(gen, disk_blocks(disk@), i as int, r.1 - 1) && blk_ok_at(
            gen,
            disk_blocks(disk@),
            i as int,
            r.1 - 1,
        ) && has_last(blk_flags(disk_blocks(disk@)[r.1 - 1])) && r.0@ == group_payload(
            disk_blocks(disk@),
            i as int,
            (r.1 - i) as nat,
        ),
        !r.2 ==> run_ok(gen, disk_blocks(disk@), i as int, r.1 as int) && (r.1 == disk_blocks(
            disk@,
        ).len() || !blk_ok_at(gen, disk_blocks(disk@), i as int, r.1 as int)),
{
    let ghost d = disk_blocks(disk@);
    let nb = disk.len() / BLOCK_SIZE;
    let mut payload: Vec<u8> = Vec::new();
    let mut j = i;
    loop
        invariant
            d == disk_blocks(disk@),
            disk@.len() <= usize::MAX,
            nb == d.len(),
            i <= j <= nb,
            run_ok(gen, d, i as int, j as int),
            payload@ == group_payload(d, i as int, (j - i) as nat),
        decreases nb - j,
    {
        if j >= nb {
            return (payload, j, false);
        }
        proof {
            lemma_blk_off(j as int, disk@.len() as int);
            assert(j * 4096 + 4096 <= disk@.len());
        }
        let off = j * BLOCK_SIZE;
        let blk = slice_subrange(disk, off, off + BLOCK_SIZE);
        assert(blk@ == d[j as int]);
        match check_block(gen, j as u64, blk, scratch) {
            None => {
                return (payload, j, false);
            },
            Some((flags, plen, _)) => {
                let first = flags & 1u8 != 0u8;
                let last = flags & 2u8 != 0u8;
                assert((flags & 1u8 != 0u8) <==> (flags == 1u8 || flags == 3u8)) by (bit_vector)
                    requires
                        flags < 4u8,
                ;
                assert((flags & 2u8 != 0u8) <==> (flags == 2u8 || flags == 3u8)) by (bit_vector)
                    requires
                        flags < 4u8,
                ;
                if first != (j == i) {
                    return (payload, j, false);
                }
                let ghost old_payload = payload@;
                payload.extend_from_slice(slice_subrange(blk, HEADER_SIZE, HEADER_SIZE + plen));
                assert(payload@ == group_payload(d, i as int, (j + 1 - i) as nat)) by {
                    assert(old_payload == group_payload(d, i as int, (j + 1 - i - 1) as nat));
                }
                j += 1;
                if last {
                    return (payload, j, true);
                }
                assert(run_ok(gen, d, i as int, j as int)) by {
                    assert forall|t: int| i <= t < j implies #[trigger] blk_ok_at(gen, d, i as int, t)
                        && !has_last(blk_flags(d[t])) by {
                        if t < j - 1 {
                            assert(blk_ok_at(gen, d, i as int, t));
                        }
                    }
                }
            },
        }
    }
}

/// Append the framing of `payload` (blocks `first_block ..`, each with mark
/// `mark`) to `out`. Returns the number of blocks appended.
pub fn frame_record(gen: u64, first_block: u64, mark: u64, payload: &[u8], out: &mut Vec<u8>) -> (n: u64)
    requires
        first_block + nblocks(payload@.len()) <= u64::MAX,
    ensures
        n == nblocks(payload@.len()),
        final(out)@ == old(out)@ + flatten(frame(gen, first_block as nat, mark, payload@)),
{
    let ghost fr = frame(gen, first_block as nat, mark, payload@);
    let len = payload.len();
    proof {
        lemma_nblocks(len as nat);
        if len > 0 {
            lemma_nblocks_exec(len as nat);
        }
    }
    let k: usize = if len == 0 {
        1
    } else {
        (len - 1) / PAYLOAD_MAX + 1
    };
    assert(k == nblocks(len as nat));
    let mut i: usize = 0;
    let mut s: usize = 0;
    while i < k
        invariant
            k == nblocks(len as nat),
            len == payload@.len(),
            fr == frame(gen, first_block as nat, mark, payload@),
            first_block + k <= u64::MAX,
            i <= k,
            s <= len,
            i < k ==> s == i * 4056,
            out@ == old(out)@ + flatten(fr.take(i as int)),
        decreases k - i,
    {
        proof {
            lemma_frame_block(gen, first_block as nat, mark, payload@, i as int);
            lemma_nblocks(len as nat);
            if i + 1 < k {
                assert((i + 1) * 4056 <= (k - 1) * 4056) by (nonlinear_arith)
                    requires
                        i + 1 <= k - 1,
                ;
            }
        }
        let e = if len - s >= PAYLOAD_MAX {
            s + PAYLOAD_MAX
        } else {
            len
        };
        let flags: u8 = (if i == 0 {
            FLAG_FIRST
        } else {
            0u8
        }) + (if i + 1 == k {
            FLAG_LAST
        } else {
            0u8
        });
        let chunk = slice_subrange(payload, s, e);
        assert(chunk@ == chunk_of(payload@, i as nat));
        write_block(gen, first_block + i as u64, mark, flags, chunk, out);
        proof {
            lemma_flatten_take(fr, i as int);
        }
        i += 1;
        s = e;
    }
    assert(fr.take(k as int) =~= fr);
    k as u64
}

/// `frame_record` behind a check that the block numbers fit in a `u64`:
/// `None`, with `out` unchanged, exactly when they do not. The glue calls
/// this, so it has no precondition to meet.
pub fn frame_record_checked(
    gen: u64,
    first_block: u64,
    mark: u64,
    payload: &[u8],
    out: &mut Vec<u8>,
) -> (r: Option<u64>)
    ensures
        r matches Some(n) ==> {
            &&& n == nblocks(payload@.len())
            &&& first_block + n <= u64::MAX
            &&& final(out)@ == old(out)@ + flatten(frame(gen, first_block as nat, mark, payload@))
        },
        r is None ==> final(out)@ == old(out)@ && first_block + nblocks(payload@.len()) > u64::MAX,
{
    let len = payload.len();
    proof {
        lemma_nblocks(len as nat);
        if len > 0 {
            lemma_nblocks_exec(len as nat);
        }
    }
    let k: usize = if len == 0 {
        1
    } else {
        (len - 1) / PAYLOAD_MAX + 1
    };
    if k as u64 > u64::MAX - first_block {
        return None;
    }
    Some(frame_record(gen, first_block, mark, payload, out))
}

/// The first block at or after block `from` that is valid for its position
/// and has a mark past `from`, as (block, mark). Run after `recover` with
/// `from` its stop block: `Some` means the scan stopped inside the durable
/// prefix (a block the device returned wrong), which `lemma_tail_crash` shows
/// no crash produces.
pub fn tail_witness(gen: u64, disk: &[u8], from: u64) -> (r: Option<(u64, u64)>)
    ensures
        r is None ==> tail_ok(gen, disk_blocks(disk@), from as int),
        r matches Some((j, m)) ==> {
            &&& from <= j < disk_blocks(disk@).len()
            &&& block_valid(gen, j, disk_blocks(disk@)[j as int])
            &&& m == blk_mark(disk_blocks(disk@)[j as int])
            &&& from < m
        },
{
    let ghost d = disk_blocks(disk@);
    let nb = disk.len() / BLOCK_SIZE;
    if from >= nb as u64 {
        return None;
    }
    let mut scratch: Vec<u8> = Vec::new();
    let mut j = from as usize;
    while j < nb
        invariant
            d == disk_blocks(disk@),
            disk@.len() <= usize::MAX,
            nb == d.len(),
            from <= j <= nb,
            forall|t: int|
                from <= t < j && block_valid(gen, t as u64, #[trigger] d[t]) ==> blk_mark(d[t])
                    <= from,
        decreases nb - j,
    {
        proof {
            lemma_blk_off(j as int, disk@.len() as int);
        }
        let off = j * BLOCK_SIZE;
        let blk = slice_subrange(disk, off, off + BLOCK_SIZE);
        assert(blk@ == d[j as int]);
        // A block whose mark is not past `from` is no witness, valid or
        // not: check only the others.
        let m = u64_from_le_bytes(slice_subrange(blk, 28, 36));
        if m > from && check_block(gen, j as u64, blk, &mut scratch).is_some() {
            return Some((j as u64, m));
        }
        j += 1;
    }
    None
}

/// Recover the records of generation `gen` from a raw file image.
///
/// Returns the records and the number of blocks they occupy (the valid log
/// prefix). Under the crash model, the result is a prefix of what was
/// logged that includes everything that was durable.
///
/// Recovery scans block groups from block 0. It stops at the first block
/// that is missing, invalid for its position, or has a FIRST flag in the
/// wrong place, and at the first group whose payload does not decode. Each
/// block is read and checked once, so the scan is linear in the disk size.
pub fn recover(gen: u64, disk: &[u8]) -> (r: (Vec<EpochRecord>, u64))
    ensures
        r.1 <= disk_blocks(disk@).len(),
        (records_view(r.0@), r.1 as int) == scan(gen, disk_blocks(disk@), 0, Seq::empty()),
        forall|recs: Seq<RecordV>, ms: Seq<u64>, synced: nat|
            #[trigger] crash_ok(gen, recs, ms, synced, disk_blocks(disk@)) ==> exists|m: nat|
                #![trigger recs.take(m as int)]
                synced <= m <= recs.len() && records_view(r.0@) == recs.take(m as int) && r.1
                    == log_blocks(gen, recs.take(m as int), ms).len(),
{
    let ghost d = disk_blocks(disk@);
    let nb = disk.len() / BLOCK_SIZE;
    let mut recs: Vec<EpochRecord> = Vec::new();
    let mut scratch: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(records_view(recs@) =~= Seq::<RecordV>::empty());
        assert forall|rs: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
            crash_ok(gen, rs, ms, synced, d) implies 0 <= rs.len() && records_view(recs@) == rs.take(
            0,
        ) && i == log_blocks(gen, records_view(recs@), ms).len() by {
            assert(rs.take(0) =~= Seq::<RecordV>::empty());
        }
    }
    loop
        invariant
            d == disk_blocks(disk@),
            nb == d.len(),
            i <= nb,
            rec_inv(gen, d, records_view(recs@), i as int),
            scan(gen, d, i as int, records_view(recs@)) == scan(gen, d, 0, Seq::empty()),
        ensures
            i <= nb,
            rec_inv(gen, d, records_view(recs@), i as int),
            stop_ok(gen, d, records_view(recs@)),
            scan(gen, d, 0, Seq::empty()) == (records_view(recs@), i as int),
        decreases nb - i,
    {
        let ghost rv = records_view(recs@);
        if i >= nb {
            proof {
                assert forall|rs: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
                    crash_ok(gen, rs, ms, synced, d) implies synced <= rv.len() by {
                    lemma_stop(gen, rs, ms, synced, d, rv.len() as int, i as int, i as int);
                }
                assert(!exists|j: int| grp(gen, d, i as int, j));
            }
            break;
        }
        let (payload, j, found) = read_group(gen, disk, i, &mut scratch);
        if !found {
            proof {
                assert forall|rs: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
                    crash_ok(gen, rs, ms, synced, d) implies synced <= rv.len() by {
                    lemma_stop(gen, rs, ms, synced, d, rv.len() as int, i as int, j as int);
                }
                assert forall|k: int| !grp(gen, d, i as int, k) by {
                    if grp(gen, d, i as int, k) {
                        if k - 1 < j {
                            assert(blk_ok_at(gen, d, i as int, k - 1));
                        } else if j < k - 1 {
                            assert(blk_ok_at(gen, d, i as int, j as int));
                        }
                    }
                }
            }
            break;
        }
        proof {
            assert(grp(gen, d, i as int, j as int));
            let k = choose|k: int| grp(gen, d, i as int, k);
            lemma_grp_unique(gen, d, i as int, j as int, k);
        }
        match decode_record(payload.as_slice()) {
            None => {
                proof {
                    assert(dec(payload@) is None);
                    assert forall|rs: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
                        crash_ok(gen, rs, ms, synced, d) implies synced <= rv.len() by {
                        let m = rv.len() as int;
                        lemma_group(gen, rs, ms, synced, d, m, i as int, j as int);
                        assert(record_encodable(rs[m]));
                        assert(enc_record(rs[m]) == payload@);
                    }
                }
                break;
            },
            Some(rec) => {
                let ghost rec_v = rec@;
                recs.push(rec);
                proof {
                    assert(records_view(recs@) =~= rv.push(rec_v));
                    assert forall|rs: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
                        crash_ok(gen, rs, ms, synced, d) implies records_view(recs@).len()
                        <= rs.len() && records_view(recs@) == rs.take(
                        records_view(recs@).len() as int,
                    ) && j == log_blocks(gen, records_view(recs@), ms).len() by {
                        let m = rv.len() as int;
                        lemma_group(gen, rs, ms, synced, d, m, i as int, j as int);
                        assert(record_encodable(rs[m]));
                        assert(enc_record(rs[m]) == payload@);
                        assert(rec_v == rs[m]);
                        assert(rs.take(m + 1) =~= rv.push(rec_v));
                    }
                    let w = choose|w: RecordV| record_encodable(w) && #[trigger] enc_record(w) == payload@;
                    assert(record_encodable(rec_v) && enc_record(rec_v) == payload@);
                    assert(dec(payload@) == Some(rec_v));
                }
                i = j;
            },
        }
    }
    proof {
        let rv = records_view(recs@);
        assert forall|rs: Seq<RecordV>, ms: Seq<u64>, synced: nat| #[trigger]
            crash_ok(gen, rs, ms, synced, disk_blocks(disk@)) implies exists|m: nat|
            #![trigger rs.take(m as int)]
            synced <= m <= rs.len() && records_view(recs@) == rs.take(m as int) && i as u64
                == log_blocks(gen, rs.take(m as int), ms).len() by {
            let m: nat = rv.len();
            assert(rs.take(m as int) == rv);
        }
    }
    (recs, i as u64)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use clank_spec::Value;

    #[test]
    fn equality_handles_unaligned_words_and_tails() {
        let data: Vec<u8> = (0..BLOCK_SIZE + 1).map(|i| i as u8).collect();
        for n in (0..=32).chain([BLOCK_SIZE - 1, BLOCK_SIZE]) {
            let a = &data[1..=n];
            let mut other = a.to_vec();
            assert!(bytes_eq(a, &other));
            assert!(!bytes_eq(a, &data[..=n]));
            for i in 0..n {
                other[i] ^= 1;
                assert!(!bytes_eq(a, &other));
                other[i] ^= 1;
            }
        }
    }

    /// A record whose encoding is `47 + n` bytes.
    fn rec(epoch: u64, n: usize) -> EpochRecord {
        EpochRecord {
            epoch,
            ops: vec![LogOp::Put { table: 1, key: Key::W(epoch), row: vec![Value::Text(vec![epoch as u8; n])] }],
        }
    }

    fn enc(r: &EpochRecord) -> Vec<u8> {
        let mut v = Vec::new();
        encode_record(r, &mut v);
        v
    }

    /// Writes the log of `recs`, each record synced before the next is
    /// framed (so its mark is its first block); returns the image and the
    /// end block of each record.
    fn write_log(gen: u64, recs: &[EpochRecord]) -> (Vec<u8>, Vec<usize>) {
        let mut disk = Vec::new();
        let mut buf = Vec::new();
        let mut ends = Vec::new();
        let mut blk = 0u64;
        for r in recs {
            buf.clear();
            encode_record(r, &mut buf);
            blk += frame_record(gen, blk, blk, &buf, &mut disk);
            ends.push(blk as usize);
        }
        assert_eq!(disk.len(), blk as usize * BLOCK_SIZE);
        (disk, ends)
    }

    fn sample() -> Vec<EpochRecord> {
        vec![
            rec(1, 10),
            rec(2, 5000),             // 2 blocks
            rec(3, PAYLOAD_MAX - 47), // exactly one full block
            rec(4, PAYLOAD_MAX - 46), // one byte into a second block
            rec(5, 3 * PAYLOAD_MAX),  // 4 blocks
            rec(6, 0),
        ]
    }

    fn check_prefix(got: &[EpochRecord], want: &[EpochRecord]) {
        assert_eq!(got.len(), want.len());
        for (g, w) in got.iter().zip(want) {
            assert_eq!(enc(g), enc(w));
        }
    }

    #[test]
    fn block_counts_and_layout() {
        let mut out = vec![7u8];
        assert_eq!(frame_record(5, 9, 4, &[], &mut out), 1);
        assert_eq!(out.len(), 1 + BLOCK_SIZE);
        let b = &out[1..];
        assert_eq!(&b[0..4], b"CLNK");
        assert_eq!(u64::from_le_bytes(b[4..12].try_into().unwrap()), 5);
        assert_eq!(u64::from_le_bytes(b[12..20].try_into().unwrap()), 9);
        assert_eq!(u32::from_le_bytes(b[20..24].try_into().unwrap()), 0);
        assert_eq!(b[24], FLAG_FIRST | FLAG_LAST);
        assert_eq!(u64::from_le_bytes(b[28..36].try_into().unwrap()), 4);
        let mut z = b.to_vec();
        z[36..40].copy_from_slice(&[0; 4]);
        assert_eq!(u32::from_le_bytes(b[36..40].try_into().unwrap()), crate::crc::crc32c(&z));

        for (n, k) in [(1usize, 1u64), (PAYLOAD_MAX, 1), (PAYLOAD_MAX + 1, 2), (3 * PAYLOAD_MAX, 3)] {
            let p = vec![0xEEu8; n];
            let mut out = Vec::new();
            assert_eq!(frame_record(1, 0, 0, &p, &mut out), k);
            assert_eq!(out.len(), k as usize * BLOCK_SIZE);
            let mut total = 0;
            for i in 0..k as usize {
                let b = &out[i * BLOCK_SIZE..(i + 1) * BLOCK_SIZE];
                let plen = u32::from_le_bytes(b[20..24].try_into().unwrap()) as usize;
                let want = (if i == 0 { FLAG_FIRST } else { 0 }) | (if i + 1 == k as usize { FLAG_LAST } else { 0 });
                assert_eq!(b[24], want);
                assert!(b[HEADER_SIZE..HEADER_SIZE + plen].iter().all(|&x| x == 0xEE));
                assert!(b[HEADER_SIZE + plen..].iter().all(|&x| x == 0));
                total += plen;
            }
            assert_eq!(total, n);
        }
    }

    #[test]
    fn block_check_covers_header_payload_and_padding() {
        let mut scratch = Vec::new();
        for n in [0, 1, 7, 8, PAYLOAD_MAX - 1, PAYLOAD_MAX] {
            let mut block = Vec::new();
            frame_record(5, 9, 4, &vec![0xA5; n], &mut block);
            assert_eq!(check_block(5, 9, &block, &mut scratch), Some((3, n, 4)));
            for i in 0..BLOCK_SIZE {
                block[i] ^= 1;
                assert_eq!(check_block(5, 9, &block, &mut scratch), None, "payload {n}, byte {i}");
                block[i] ^= 1;
            }
            // Even with a checksum of the modified image, the reserved
            // bytes and every byte after the declared payload must be zero.
            for i in [25, 27, HEADER_SIZE + n, BLOCK_SIZE - 1] {
                if i >= BLOCK_SIZE || (HEADER_SIZE..HEADER_SIZE + n).contains(&i) {
                    continue;
                }
                let mut bad = block.clone();
                bad[i] = 1;
                bad[36..40].fill(0);
                let crc = crate::crc::crc32c(&bad);
                bad[36..40].copy_from_slice(&crc.to_le_bytes());
                assert_eq!(check_block(5, 9, &bad, &mut scratch), None, "payload {n}, byte {i}");
            }
        }
    }

    #[test]
    fn frame_then_recover() {
        let recs = sample();
        let (disk, ends) = write_log(7, &recs);
        assert_eq!(ends, vec![1, 3, 4, 6, 10, 11]);
        let (got, n) = recover(7, &disk);
        check_prefix(&got, &recs);
        assert_eq!(n, 11);
        // Another generation sees nothing.
        let (got, n) = recover(8, &disk);
        assert!(got.is_empty());
        assert_eq!(n, 0);
        // Empty image.
        let (got, n) = recover(7, &[]);
        assert!(got.is_empty() && n == 0);
        // Trailing zeros and a trailing partial block are ignored.
        let mut d = disk.clone();
        d.resize(disk.len() + 3 * BLOCK_SIZE + 100, 0);
        let (got, n) = recover(7, &d);
        check_prefix(&got, &recs);
        assert_eq!(n, 11);
    }

    #[test]
    fn recover_truncated_tail() {
        let recs = sample();
        let (disk, ends) = write_log(3, &recs);
        for cut in (0..=disk.len()).step_by(512) {
            let full_blocks = cut / BLOCK_SIZE;
            let m = ends.iter().take_while(|&&e| e <= full_blocks).count();
            let (got, n) = recover(3, &disk[..cut]);
            check_prefix(&got, &recs[..m]);
            assert_eq!(n as usize, if m == 0 { 0 } else { ends[m - 1] });
        }
    }

    #[test]
    fn recover_torn_tail() {
        let recs = sample();
        let (disk, ends) = write_log(3, &recs);

        // A torn byte anywhere in record 5's blocks (blocks 6..10) loses
        // record 5 and everything after it.
        for blk in 6..10 {
            for off in [0usize, 13, 24, 30, 37, 40, 4095] {
                let mut d = disk.clone();
                d[blk * BLOCK_SIZE + off] ^= 0x40;
                let (got, n) = recover(3, &d);
                check_prefix(&got, &recs[..4]);
                assert_eq!(n as usize, ends[3]);
            }
        }

        // Lost (zeroed) last block of a multi-block record.
        let mut d = disk.clone();
        d[9 * BLOCK_SIZE..10 * BLOCK_SIZE].fill(0);
        let (got, n) = recover(3, &d);
        check_prefix(&got, &recs[..4]);
        assert_eq!(n, 6);

        // Half-written tail block: new first half, old garbage second half.
        let mut d = disk.clone();
        d[10 * BLOCK_SIZE + 2048..11 * BLOCK_SIZE].fill(0xFF);
        let (got, n) = recover(3, &d);
        check_prefix(&got, &recs[..5]);
        assert_eq!(n, 10);

        // A stale block from an older generation after the valid prefix.
        let (old, _) = write_log(2, &recs);
        let mut d = disk[..6 * BLOCK_SIZE].to_vec();
        d.extend_from_slice(&old[6 * BLOCK_SIZE..]);
        let (got, n) = recover(3, &d);
        check_prefix(&got, &recs[..4]);
        assert_eq!(n, 6);

        // A valid block moved to the wrong position is rejected.
        let mut d = disk.clone();
        d.copy_within(BLOCK_SIZE * 10..BLOCK_SIZE * 11, BLOCK_SIZE * 6);
        let (got, n) = recover(3, &d);
        check_prefix(&got, &recs[..4]);
        assert_eq!(n, 6);
    }

    #[test]
    fn tail_witness_tells_a_bad_block_from_a_torn_tail() {
        let recs = sample();
        let (disk, ends) = write_log(4, &recs);
        // An intact log: no witness from where recovery stops.
        let (_, n) = recover(4, &disk);
        assert_eq!(tail_witness(4, &disk, n), None);
        // A torn tail in the last record: the scan stops at its first block,
        // and no later block claims more.
        for blk in ends[4]..ends[5] {
            let mut d = disk.clone();
            d[blk * BLOCK_SIZE + 100] ^= 1;
            let (_, n) = recover(4, &d);
            assert_eq!(n as usize, ends[4]);
            assert_eq!(tail_witness(4, &d, n), None);
        }
        // A bad block in an earlier record: the scan stops at that record,
        // and a later block's mark shows the stop is inside the durable part.
        for blk in 0..ends[4] {
            let mut d = disk.clone();
            d[blk * BLOCK_SIZE + 100] ^= 1;
            let (got, n) = recover(4, &d);
            let m = ends.iter().take_while(|&&e| e <= blk).count();
            check_prefix(&got, &recs[..m]);
            let (j, mark) = tail_witness(4, &d, n).expect("a witness");
            assert!(j >= n && mark > n);
            assert_eq!(mark as usize, ends[m]);
        }
        // Another generation's blocks are never a witness.
        assert_eq!(tail_witness(5, &disk, 0), None);
        // From past the end.
        assert_eq!(tail_witness(4, &disk, 100), None);
    }
}
