//! Block framing and crash recovery.
//!
//! Block layout (4096 bytes):
//!   0..4   magic "CLNK" (u32 LE 0x4B4E4C43)
//!   4..12  generation (u64)        — one generation per log file
//!   12..20 block number (u64)      — position in the file
//!   20..24 payload length (u32)    — <= PAYLOAD_MAX
//!   24     flags: FIRST=1, LAST=2
//!   25..28 reserved, zero
//!   28..32 CRC32C of the whole block with this field zeroed
//!   32..   payload, zero padded
use crate::codec::*;
use crate::crc::*;
use vstd::bytes::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

broadcast use crate::codec::le::group_le;

pub const BLOCK_SIZE: usize = 4096;

pub const HEADER_SIZE: usize = 32;

pub const PAYLOAD_MAX: usize = 4064;

pub const MAGIC: u32 = 0x4B4E4C43;

pub const FLAG_FIRST: u8 = 1;

pub const FLAG_LAST: u8 = 2;

pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

/// Header bytes 0..28 (everything before the CRC).
pub open spec fn header_prefix(gen: u64, no: u64, plen: u32, flags: u8) -> Seq<u8> {
    spec_u32_to_le_bytes(MAGIC) + spec_u64_to_le_bytes(gen) + spec_u64_to_le_bytes(no)
        + spec_u32_to_le_bytes(plen) + seq![flags, 0u8, 0u8, 0u8]
}

/// The canonical block carrying `chunk` (requires chunk.len() <= PAYLOAD_MAX).
pub open spec fn block_bytes(gen: u64, no: u64, flags: u8, chunk: Seq<u8>) -> Seq<u8> {
    let pre = header_prefix(gen, no, chunk.len() as u32, flags);
    let body = chunk + zeros((PAYLOAD_MAX - chunk.len()) as nat);
    pre + spec_u32_to_le_bytes(spec_crc32c(pre + zeros(4) + body)) + body
}

/// `b` is a valid block for position `no` of generation `gen`: it is exactly
/// the canonical block for the length and flags it declares.
pub open spec fn block_valid(gen: u64, no: u64, b: Seq<u8>) -> bool {
    b.len() == BLOCK_SIZE && {
        let plen = spec_u32_from_le_bytes(b.subrange(20, 24));
        let flags = b[24];
        &&& plen <= PAYLOAD_MAX
        &&& flags < 4
        &&& b == block_bytes(gen, no, flags, b.subrange(32, 32 + plen))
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

/// The blocks a payload is framed into, numbered from `first`.
pub open spec fn frame(gen: u64, first: nat, payload: Seq<u8>) -> Seq<Seq<u8>> {
    let k = nblocks(payload.len());
    Seq::new(
        k,
        |i: int| block_bytes(gen, (first + i) as u64, frame_flags(i as nat, k), chunk_of(payload, i as nat)),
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

/// The blocks of a log containing `recs`, in order, numbered from 0.
pub open spec fn log_blocks(gen: u64, recs: Seq<RecordV>) -> Seq<Seq<u8>>
    decreases recs.len(),
{
    if recs.len() == 0 {
        Seq::empty()
    } else {
        let prev = log_blocks(gen, recs.drop_last());
        prev + frame(gen, prev.len(), enc_record(recs.last()))
    }
}

/// Split a byte image into whole blocks (a trailing partial block is ignored).
pub open spec fn disk_blocks(disk: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(
        disk.len() / (BLOCK_SIZE as nat),
        |i: int| disk.subrange(i * BLOCK_SIZE, (i + 1) * BLOCK_SIZE),
    )
}

/// CRASH MODEL. The log intended to contain `recs` was written to a file of
/// generation `gen`, the first `synced` records were made durable (fsync
/// completed), and then the machine crashed. Then on disk:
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
pub open spec fn crash_ok(gen: u64, recs: Seq<RecordV>, synced: nat, disk: Seq<Seq<u8>>) -> bool {
    let intended = log_blocks(gen, recs);
    let sb = log_blocks(gen, recs.take(synced as int)).len();
    &&& synced <= recs.len()
    &&& forall|i: int| 0 <= i < recs.len() ==> record_encodable(#[trigger] recs[i])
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
    b.subrange(32, 32 + blk_plen(b) as int)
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
    forall|recs: Seq<RecordV>, synced: nat|
        #[trigger] crash_ok(gen, recs, synced, d) ==> rs.len() <= recs.len() && rs == recs.take(
            rs.len() as int,
        ) && i == log_blocks(gen, rs).len()
}

/// Stopping is justified: every durable record has been found.
pub open spec fn stop_ok(gen: u64, d: Seq<Seq<u8>>, rs: Seq<RecordV>) -> bool {
    forall|recs: Seq<RecordV>, synced: nat| #[trigger] crash_ok(gen, recs, synced, d) ==> synced <= rs.len()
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
        n > 0 ==> (nblocks(n) - 1) * 4064 < n <= nblocks(n) * 4064,
{
    if n > 0 {
        let x = (n + 4063) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 4064);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(x, 4064);
        assert(nblocks(n) == x / 4064);
    }
}

/// `(n - 1) / PAYLOAD_MAX + 1` is the number of blocks of a non-empty payload.
proof fn lemma_nblocks_exec(n: nat)
    requires
        n > 0,
    ensures
        nblocks(n) == (n - 1) / 4064 + 1,
{
    let q = (n - 1) / 4064;
    let r = (n - 1) % 4064;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod((n - 1) as int, 4064);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound((n - 1) as int, 4064);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        (n + 4063) as int,
        4064,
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
proof fn lemma_block_bytes(gen: u64, no: u64, f: u8, c: Seq<u8>)
    requires
        c.len() <= PAYLOAD_MAX,
        f < 4,
    ensures
        block_bytes(gen, no, f, c).len() == BLOCK_SIZE,
        blk_plen(block_bytes(gen, no, f, c)) == c.len(),
        blk_flags(block_bytes(gen, no, f, c)) == f,
        blk_chunk(block_bytes(gen, no, f, c)) == c,
        block_valid(gen, no, block_bytes(gen, no, f, c)),
{
    let b = block_bytes(gen, no, f, c);
    let l = spec_u32_to_le_bytes(c.len() as u32);
    let pre = header_prefix(gen, no, c.len() as u32, f);
    let body = c + zeros((PAYLOAD_MAX - c.len()) as nat);
    assert(spec_u32_to_le_bytes(MAGIC).len() == 4);
    assert(spec_u64_to_le_bytes(gen).len() == 8);
    assert(spec_u64_to_le_bytes(no).len() == 8);
    assert(l.len() == 4);
    assert(spec_u32_to_le_bytes(spec_crc32c(pre + zeros(4) + body)).len() == 4);
    assert(pre.len() == 28);
    assert(b.subrange(20, 24) =~= l);
    assert(spec_u32_from_le_bytes(l) == c.len() as u32);
    assert(b[24] == f);
    assert(b.subrange(32, 32 + c.len() as int) =~= c);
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
proof fn lemma_frame_block(gen: u64, first: nat, payload: Seq<u8>, t: int)
    requires
        0 <= t < nblocks(payload.len()),
    ensures
        frame(gen, first, payload).len() == nblocks(payload.len()),
        chunk_of(payload, t as nat).len() <= PAYLOAD_MAX,
        block_valid(gen, (first + t) as u64, frame(gen, first, payload)[t]),
        blk_flags(frame(gen, first, payload)[t]) == frame_flags(t as nat, nblocks(payload.len())),
        blk_chunk(frame(gen, first, payload)[t]) == chunk_of(payload, t as nat),
        has_first(blk_flags(frame(gen, first, payload)[t])) <==> t == 0,
        has_last(blk_flags(frame(gen, first, payload)[t])) <==> t + 1 == nblocks(payload.len()),
{
    let k = nblocks(payload.len());
    lemma_nblocks(payload.len());
    assert(t * 4064 <= payload.len()) by {
        if payload.len() > 0 {
            assert(t * 4064 <= (k - 1) * 4064) by (nonlinear_arith)
                requires
                    t <= k - 1,
            ;
        }
    }
    lemma_frame_flags(t as nat, k);
    lemma_block_bytes(
        gen,
        (first + t) as u64,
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
            if n * 4064 <= payload.len() {
                (n * 4064) as int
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
        assert((n - 1) * 4064 <= payload.len()) by {
            if payload.len() > 0 {
                assert((n - 1) * 4064 <= (k - 1) * 4064) by (nonlinear_arith)
                    requires
                        n - 1 <= k - 1,
                ;
            }
        }
        assert(n * 4064 == (n - 1) * 4064 + 4064) by (nonlinear_arith);
        let e = if n * 4064 <= payload.len() {
            (n * 4064) as int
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

proof fn lemma_log_take_snoc(gen: u64, recs: Seq<RecordV>, m: int)
    requires
        0 <= m < recs.len(),
    ensures
        log_blocks(gen, recs.take(m + 1)) == log_blocks(gen, recs.take(m)) + frame(
            gen,
            log_blocks(gen, recs.take(m)).len(),
            enc_record(recs[m]),
        ),
{
    assert(recs.take(m + 1).drop_last() =~= recs.take(m));
}

/// The log of a prefix of the records is a prefix of the log, and it grows
/// strictly with every record.
proof fn lemma_log_prefix(gen: u64, recs: Seq<RecordV>, m: int, n: int)
    requires
        0 <= m <= n <= recs.len(),
    ensures
        log_blocks(gen, recs.take(m)).len() <= log_blocks(gen, recs.take(n)).len(),
        m < n ==> log_blocks(gen, recs.take(m)).len() < log_blocks(gen, recs.take(n)).len(),
        forall|t: int|
            0 <= t < log_blocks(gen, recs.take(m)).len() ==> #[trigger] log_blocks(
                gen,
                recs.take(n),
            )[t] == log_blocks(gen, recs.take(m))[t],
    decreases n - m,
{
    if m < n {
        lemma_log_prefix(gen, recs, m, n - 1);
        lemma_log_take_snoc(gen, recs, n - 1);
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
proof fn lemma_intended(gen: u64, recs: Seq<RecordV>, m: int)
    requires
        0 <= m < recs.len(),
    ensures
        log_blocks(gen, recs.take(m)).len() + nblocks(enc_record(recs[m]).len()) == log_blocks(
            gen,
            recs.take(m + 1),
        ).len(),
        log_blocks(gen, recs.take(m + 1)).len() <= log_blocks(gen, recs).len(),
        forall|t: int|
            0 <= t < nblocks(enc_record(recs[m]).len()) ==> log_blocks(gen, recs)[log_blocks(
                gen,
                recs.take(m),
            ).len() + t] == #[trigger] frame(
                gen,
                log_blocks(gen, recs.take(m)).len(),
                enc_record(recs[m]),
            )[t],
{
    let l = log_blocks(gen, recs.take(m)).len();
    let f = frame(gen, l, enc_record(recs[m]));
    lemma_log_take_snoc(gen, recs, m);
    lemma_log_prefix(gen, recs, m + 1, recs.len() as int);
    lemma_take_all(recs);
    assert forall|t: int| 0 <= t < nblocks(enc_record(recs[m]).len()) implies log_blocks(
        gen,
        recs,
    )[l + t] == #[trigger] f[t] by {
        assert(log_blocks(gen, recs.take(m + 1))[l + t] == f[t]);
    }
}

/// Under the crash model, a block that is valid for its position is the
/// intended block.
proof fn lemma_valid_intended(
    gen: u64,
    recs: Seq<RecordV>,
    synced: nat,
    d: Seq<Seq<u8>>,
    j: int,
)
    requires
        crash_ok(gen, recs, synced, d),
        0 <= j < d.len(),
        block_valid(gen, j as u64, d[j]),
    ensures
        j < log_blocks(gen, recs).len(),
        d[j] == log_blocks(gen, recs)[j],
{
    lemma_log_prefix(gen, recs, synced as int, recs.len() as int);
    lemma_take_all(recs);
}

/// Under the crash model, valid blocks inside the framing of record `m` are
/// the framing blocks.
proof fn lemma_run_frame(
    gen: u64,
    recs: Seq<RecordV>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    i: int,
    t: int,
)
    requires
        crash_ok(gen, recs, synced, d),
        0 <= m < recs.len(),
        i == log_blocks(gen, recs.take(m)).len(),
        0 <= t < nblocks(enc_record(recs[m]).len()),
        i + t < d.len(),
        block_valid(gen, (i + t) as u64, d[i + t]),
    ensures
        d[i + t] == frame(gen, i as nat, enc_record(recs[m]))[t],
{
    lemma_valid_intended(gen, recs, synced, d, i + t);
    lemma_intended(gen, recs, m);
    assert(log_blocks(gen, recs)[i + t] == frame(gen, i as nat, enc_record(recs[m]))[t]);
}

/// The payload read from blocks that are a record's framing is the record's
/// encoding (prefix by prefix).
proof fn lemma_payload_frames(d: Seq<Seq<u8>>, i: int, gen: u64, e: Seq<u8>, n: nat)
    requires
        n <= nblocks(e.len()),
        0 <= i,
        i + nblocks(e.len()) <= d.len(),
        forall|t: int| 0 <= t < nblocks(e.len()) ==> d[i + t] == #[trigger] frame(gen, i as nat, e)[t],
    ensures
        group_payload(d, i, n) == chunks(e, n),
    decreases n,
{
    if n > 0 {
        lemma_payload_frames(d, i, gen, e, (n - 1) as nat);
        let t = n - 1;
        assert(d[i + t] == frame(gen, i as nat, e)[t]);
        lemma_frame_block(gen, i as nat, e, t);
    }
}

/// A complete group (blocks `i..j`, LAST only on `j - 1`) that starts where
/// record `m` starts is exactly the framing of record `m`.
proof fn lemma_group(
    gen: u64,
    recs: Seq<RecordV>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    i: int,
    j: int,
)
    requires
        crash_ok(gen, recs, synced, d),
        0 <= m <= recs.len(),
        i == log_blocks(gen, recs.take(m)).len(),
        i < j <= d.len(),
        run_ok(gen, d, i, j - 1),
        blk_ok_at(gen, d, i, j - 1),
        has_last(blk_flags(d[j - 1])),
    ensures
        m < recs.len(),
        group_payload(d, i, (j - i) as nat) == enc_record(recs[m]),
        j == log_blocks(gen, recs.take(m + 1)).len(),
{
    assert(blk_ok_at(gen, d, i, i));
    lemma_valid_intended(gen, recs, synced, d, i);
    if m == recs.len() {
        lemma_take_all(recs);
        assert(false);
    }
    let e = enc_record(recs[m]);
    let k = nblocks(e.len()) as int;
    let f = frame(gen, i as nat, e);
    lemma_intended(gen, recs, m);
    lemma_nblocks(e.len());
    if j - i > k {
        assert(blk_ok_at(gen, d, i, i + k - 1));
        lemma_run_frame(gen, recs, synced, d, m, i, k - 1);
        lemma_frame_block(gen, i as nat, e, k - 1);
        assert(false);
    }
    if j - i < k {
        lemma_run_frame(gen, recs, synced, d, m, i, j - i - 1);
        lemma_frame_block(gen, i as nat, e, j - i - 1);
        assert(false);
    }
    assert forall|t: int| 0 <= t < k implies d[i + t] == #[trigger] f[t] by {
        assert(blk_ok_at(gen, d, i, i + t));
        lemma_run_frame(gen, recs, synced, d, m, i, t);
    }
    lemma_payload_frames(d, i, gen, e, k as nat);
    lemma_chunks_all(e);
}

/// If reading the group that starts where record `m` starts fails at block
/// `j` (end of disk, invalid block, or FIRST in the wrong place), then
/// record `m` was not durable.
proof fn lemma_stop(
    gen: u64,
    recs: Seq<RecordV>,
    synced: nat,
    d: Seq<Seq<u8>>,
    m: int,
    i: int,
    j: int,
)
    requires
        crash_ok(gen, recs, synced, d),
        0 <= m <= recs.len(),
        i == log_blocks(gen, recs.take(m)).len(),
        i <= j <= d.len(),
        run_ok(gen, d, i, j),
        j == d.len() || !blk_ok_at(gen, d, i, j),
    ensures
        synced <= m,
{
    if m < synced {
        let e = enc_record(recs[m]);
        let k = nblocks(e.len()) as int;
        let f = frame(gen, i as nat, e);
        let sb = log_blocks(gen, recs.take(synced as int)).len();
        lemma_intended(gen, recs, m);
        lemma_log_prefix(gen, recs, m + 1, synced as int);
        lemma_log_prefix(gen, recs, synced as int, recs.len() as int);
        lemma_take_all(recs);
        lemma_nblocks(e.len());
        assert(i + k <= sb);
        if j >= i + k {
            assert(blk_ok_at(gen, d, i, i + k - 1));
            assert(d[i + k - 1] == log_blocks(gen, recs)[i + k - 1]);
            assert(f[k - 1] == log_blocks(gen, recs)[i + (k - 1)]);
            lemma_frame_block(gen, i as nat, e, k - 1);
            assert(false);
        } else {
            let t = j - i;
            assert(d[j] == log_blocks(gen, recs)[j]);
            assert(f[t] == log_blocks(gen, recs)[i + t]);
            lemma_frame_block(gen, i as nat, e, t);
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
proof fn lemma_no_grp(gen: u64, recs: Seq<RecordV>, synced: nat, d: Seq<Seq<u8>>, m: int, t: int)
    requires
        crash_ok(gen, recs, synced, d),
        0 <= m <= recs.len(),
        log_blocks(gen, recs.take(m)).len() <= t <= d.len(),
        run_ok(gen, d, log_blocks(gen, recs.take(m)).len() as int, t),
        !exists|j: int| grp(gen, d, log_blocks(gen, recs.take(m)).len() as int, j),
    ensures
        synced <= m,
    decreases d.len() - t,
{
    let i = log_blocks(gen, recs.take(m)).len() as int;
    if t == d.len() || !blk_ok_at(gen, d, i, t) {
        lemma_stop(gen, recs, synced, d, m, i, t);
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
        lemma_no_grp(gen, recs, synced, d, m, t + 1);
    }
}

/// `scan` from where record `k` starts, having found the first `k`.
proof fn lemma_scan_from(gen: u64, recs: Seq<RecordV>, synced: nat, d: Seq<Seq<u8>>, k: int)
    requires
        crash_ok(gen, recs, synced, d),
        0 <= k <= recs.len(),
        log_blocks(gen, recs.take(k)).len() <= d.len(),
    ensures
        exists|m: int|
            #![trigger recs.take(m)]
            k <= m <= recs.len() && synced <= m && scan(
                gen,
                d,
                log_blocks(gen, recs.take(k)).len() as int,
                recs.take(k),
            ) == (recs.take(m), log_blocks(gen, recs.take(m)).len() as int),
    decreases recs.len() - k,
{
    let i = log_blocks(gen, recs.take(k)).len() as int;
    if exists|j: int| grp(gen, d, i, j) {
        let j = choose|j: int| grp(gen, d, i, j);
        lemma_group(gen, recs, synced, d, k, i, j);
        lemma_dec_enc(recs[k]);
        assert(recs.take(k).push(recs[k]) =~= recs.take(k + 1));
        assert(scan(gen, d, i, recs.take(k)) == scan(gen, d, j, recs.take(k + 1)));
        lemma_scan_from(gen, recs, synced, d, k + 1);
    } else {
        lemma_no_grp(gen, recs, synced, d, k, i);
        assert(scan(gen, d, i, recs.take(k)) == (recs.take(k), i));
    }
}

/// RECOVERY ON A CRASH IMAGE, AS A SPEC: under the crash model, `scan`
/// finds a prefix of the logged records that holds every durable one.
pub proof fn lemma_scan_crash(gen: u64, recs: Seq<RecordV>, synced: nat, d: Seq<Seq<u8>>)
    requires
        crash_ok(gen, recs, synced, d),
    ensures
        exists|m: int|
            #![trigger recs.take(m)]
            synced <= m <= recs.len() && scan(gen, d, 0, Seq::empty()) == (
                recs.take(m),
                log_blocks(gen, recs.take(m)).len() as int,
            ),
{
    assert(recs.take(0) =~= Seq::<RecordV>::empty());
    assert(log_blocks(gen, recs.take(0)).len() == 0);
    lemma_scan_from(gen, recs, synced, d, 0);
}

// ------------------------------------------------------------ exec helpers

/// Appends the canonical block `no` carrying `chunk`.
fn write_block(gen: u64, no: u64, flags: u8, chunk: &[u8], out: &mut Vec<u8>)
    requires
        chunk@.len() <= PAYLOAD_MAX,
    ensures
        final(out)@ == old(out)@ + block_bytes(gen, no, flags, chunk@),
{
    let ghost o = out@;
    let ghost pre = header_prefix(gen, no, chunk@.len() as u32, flags);
    let ghost body = chunk@ + zeros((PAYLOAD_MAX - chunk@.len()) as nat);
    let start = out.len();
    push_u32(out, MAGIC);
    push_u64(out, gen);
    push_u64(out, no);
    push_u32(out, chunk.len() as u32);
    out.push(flags);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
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
    out.set(start + 28, a[0]);
    out.set(start + 29, a[1]);
    out.set(start + 30, a[2]);
    out.set(start + 31, a[3]);
    assert(out@ =~= o + block_bytes(gen, no, flags, chunk@));
}

/// Byte-wise equality of two slices.
pub(crate) fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r <==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// Checks block `no`. Returns its flags and payload length iff it is valid.
/// `scratch` is reused working memory.
fn check_block(gen: u64, no: u64, b: &[u8], scratch: &mut Vec<u8>) -> (r: Option<(u8, usize)>)
    requires
        b@.len() == BLOCK_SIZE,
    ensures
        r is Some <==> block_valid(gen, no, b@),
        r matches Some((f, n)) ==> f == blk_flags(b@) && n == blk_plen(b@) && n <= PAYLOAD_MAX
            && f < 4,
{
    let plen32 = u32_from_le_bytes(slice_subrange(b, 20, 24));
    let flags = b[24];
    if plen32 > PAYLOAD_MAX as u32 || flags >= 4 {
        return None;
    }
    let plen = plen32 as usize;
    scratch.clear();
    write_block(gen, no, flags, slice_subrange(b, HEADER_SIZE, HEADER_SIZE + plen), scratch);
    assert(scratch@ =~= block_bytes(gen, no, flags, b@.subrange(32, 32 + plen)));
    if bytes_eq(scratch.as_slice(), b) {
        Some((flags, plen))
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
            Some((flags, plen)) => {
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

/// Append the framing of `payload` (blocks `first_block ..`) to `out`.
/// Returns the number of blocks appended.
pub fn frame_record(gen: u64, first_block: u64, payload: &[u8], out: &mut Vec<u8>) -> (n: u64)
    requires
        first_block + nblocks(payload@.len()) <= u64::MAX,
    ensures
        n == nblocks(payload@.len()),
        final(out)@ == old(out)@ + flatten(frame(gen, first_block as nat, payload@)),
{
    let ghost fr = frame(gen, first_block as nat, payload@);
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
            fr == frame(gen, first_block as nat, payload@),
            first_block + k <= u64::MAX,
            i <= k,
            s <= len,
            i < k ==> s == i * 4064,
            out@ == old(out)@ + flatten(fr.take(i as int)),
        decreases k - i,
    {
        proof {
            lemma_frame_block(gen, first_block as nat, payload@, i as int);
            lemma_nblocks(len as nat);
            if i + 1 < k {
                assert((i + 1) * 4064 <= (k - 1) * 4064) by (nonlinear_arith)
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
        write_block(gen, first_block + i as u64, flags, chunk, out);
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
pub fn frame_record_checked(gen: u64, first_block: u64, payload: &[u8], out: &mut Vec<u8>) -> (r: Option<u64>)
    ensures
        r matches Some(n) ==> {
            &&& n == nblocks(payload@.len())
            &&& first_block + n <= u64::MAX
            &&& final(out)@ == old(out)@ + flatten(frame(gen, first_block as nat, payload@))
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
    Some(frame_record(gen, first_block, payload, out))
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
        forall|recs: Seq<RecordV>, synced: nat|
            #[trigger] crash_ok(gen, recs, synced, disk_blocks(disk@)) ==> exists|m: nat| #![trigger recs.take(m as int)]
                synced <= m <= recs.len() && records_view(r.0@) == recs.take(m as int) && r.1
                    == log_blocks(gen, recs.take(m as int)).len(),
{
    let ghost d = disk_blocks(disk@);
    let nb = disk.len() / BLOCK_SIZE;
    let mut recs: Vec<EpochRecord> = Vec::new();
    let mut scratch: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(records_view(recs@) =~= Seq::<RecordV>::empty());
        assert forall|rs: Seq<RecordV>, synced: nat| #[trigger] crash_ok(gen, rs, synced, d) implies 0
            <= rs.len() && records_view(recs@) == rs.take(0) && i == log_blocks(
            gen,
            records_view(recs@),
        ).len() by {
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
                assert forall|rs: Seq<RecordV>, synced: nat| #[trigger]
                    crash_ok(gen, rs, synced, d) implies synced <= rv.len() by {
                    lemma_stop(gen, rs, synced, d, rv.len() as int, i as int, i as int);
                }
                assert(!exists|j: int| grp(gen, d, i as int, j));
            }
            break;
        }
        let (payload, j, found) = read_group(gen, disk, i, &mut scratch);
        if !found {
            proof {
                assert forall|rs: Seq<RecordV>, synced: nat| #[trigger]
                    crash_ok(gen, rs, synced, d) implies synced <= rv.len() by {
                    lemma_stop(gen, rs, synced, d, rv.len() as int, i as int, j as int);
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
                    assert forall|rs: Seq<RecordV>, synced: nat| #[trigger]
                        crash_ok(gen, rs, synced, d) implies synced <= rv.len() by {
                        let m = rv.len() as int;
                        lemma_group(gen, rs, synced, d, m, i as int, j as int);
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
                    assert forall|rs: Seq<RecordV>, synced: nat| #[trigger]
                        crash_ok(gen, rs, synced, d) implies records_view(recs@).len() <= rs.len()
                        && records_view(recs@) == rs.take(records_view(recs@).len() as int) && j
                        == log_blocks(gen, records_view(recs@)).len() by {
                        let m = rv.len() as int;
                        lemma_group(gen, rs, synced, d, m, i as int, j as int);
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
        assert forall|rs: Seq<RecordV>, synced: nat| #[trigger]
            crash_ok(gen, rs, synced, disk_blocks(disk@)) implies exists|m: nat| #![trigger rs.take(m as int)]
            synced <= m <= rs.len() && records_view(recs@) == rs.take(m as int) && i as u64
                == log_blocks(gen, rs.take(m as int)).len() by {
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

    /// A record whose encoding is `46 + n` bytes.
    fn rec(epoch: u64, n: usize) -> EpochRecord {
        EpochRecord {
            epoch,
            ops: vec![LogOp::Put { table: 1, key: epoch as i64, row: vec![Value::Text(vec![epoch as u8; n])] }],
        }
    }

    fn enc(r: &EpochRecord) -> Vec<u8> {
        let mut v = Vec::new();
        encode_record(r, &mut v);
        v
    }

    /// Writes the log of `recs`; returns the image and the end block of each record.
    fn write_log(gen: u64, recs: &[EpochRecord]) -> (Vec<u8>, Vec<usize>) {
        let mut disk = Vec::new();
        let mut buf = Vec::new();
        let mut ends = Vec::new();
        let mut blk = 0u64;
        for r in recs {
            buf.clear();
            encode_record(r, &mut buf);
            blk += frame_record(gen, blk, &buf, &mut disk);
            ends.push(blk as usize);
        }
        assert_eq!(disk.len(), blk as usize * BLOCK_SIZE);
        (disk, ends)
    }

    fn sample() -> Vec<EpochRecord> {
        vec![
            rec(1, 10),
            rec(2, 5000),             // 2 blocks
            rec(3, PAYLOAD_MAX - 46), // exactly one full block
            rec(4, PAYLOAD_MAX - 45), // one byte into a second block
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
        assert_eq!(frame_record(5, 9, &[], &mut out), 1);
        assert_eq!(out.len(), 1 + BLOCK_SIZE);
        let b = &out[1..];
        assert_eq!(&b[0..4], b"CLNK");
        assert_eq!(u64::from_le_bytes(b[4..12].try_into().unwrap()), 5);
        assert_eq!(u64::from_le_bytes(b[12..20].try_into().unwrap()), 9);
        assert_eq!(u32::from_le_bytes(b[20..24].try_into().unwrap()), 0);
        assert_eq!(b[24], FLAG_FIRST | FLAG_LAST);
        let mut z = b.to_vec();
        z[28..32].copy_from_slice(&[0; 4]);
        assert_eq!(u32::from_le_bytes(b[28..32].try_into().unwrap()), crate::crc::crc32c(&z));

        for (n, k) in [(1usize, 1u64), (PAYLOAD_MAX, 1), (PAYLOAD_MAX + 1, 2), (3 * PAYLOAD_MAX, 3)] {
            let p = vec![0xEEu8; n];
            let mut out = Vec::new();
            assert_eq!(frame_record(1, 0, &p, &mut out), k);
            assert_eq!(out.len(), k as usize * BLOCK_SIZE);
            let mut total = 0;
            for i in 0..k as usize {
                let b = &out[i * BLOCK_SIZE..(i + 1) * BLOCK_SIZE];
                let plen = u32::from_le_bytes(b[20..24].try_into().unwrap()) as usize;
                let want = (if i == 0 { FLAG_FIRST } else { 0 }) | (if i + 1 == k as usize { FLAG_LAST } else { 0 });
                assert_eq!(b[24], want);
                assert!(b[32..32 + plen].iter().all(|&x| x == 0xEE));
                assert!(b[32 + plen..].iter().all(|&x| x == 0));
                total += plen;
            }
            assert_eq!(total, n);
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
            for off in [0usize, 13, 24, 30, 32, 4095] {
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
}
