//! The superblock: which checkpoint is current and which log generation
//! replay starts from. Stored in two alternating 4 KiB slots of MANIFEST;
//! recovery picks the valid slot with the highest sequence number.
use crate::codec::*;
use crate::crc::*;
use crate::frame::bytes_eq;
use vstd::bytes::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

broadcast use crate::codec::le::group_le;

pub const SB_MAGIC: u32 = 0x42534C43;  // "CLSB"

pub const SB_VERSION: u32 = 1;

pub const SB_SIZE: usize = 64;

pub const SB_SLOT: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Superblock {
    /// Monotone write sequence number.
    pub seq: u64,
    /// Epoch reflected by the checkpoint.
    pub ckpt_epoch: u64,
    /// Checkpoint file id (0 = no checkpoint: empty database).
    pub ckpt_id: u64,
    /// Number of blocks in the checkpoint file.
    pub ckpt_blocks: u64,
    /// First log generation to replay after the checkpoint.
    pub log_gen: u64,
}

pub open spec fn sb_body(s: Superblock) -> Seq<u8> {
    spec_u32_to_le_bytes(SB_MAGIC) + spec_u32_to_le_bytes(SB_VERSION) + spec_u64_to_le_bytes(s.seq)
        + spec_u64_to_le_bytes(s.ckpt_epoch) + spec_u64_to_le_bytes(s.ckpt_id)
        + spec_u64_to_le_bytes(s.ckpt_blocks) + spec_u64_to_le_bytes(s.log_gen)
}

/// 48 body bytes, CRC32C of the body, 12 zero bytes.
pub open spec fn enc_superblock(s: Superblock) -> Seq<u8> {
    sb_body(s) + spec_u32_to_le_bytes(spec_crc32c(sb_body(s))) + Seq::new(12, |i: int| 0u8)
}

/// Layout facts: the encoding is 64 bytes and each field sits at its offset.
proof fn lemma_sb_layout(s: Superblock)
    ensures
        enc_superblock(s).len() == SB_SIZE,
        enc_superblock(s).subrange(8, 16) == spec_u64_to_le_bytes(s.seq),
        enc_superblock(s).subrange(16, 24) == spec_u64_to_le_bytes(s.ckpt_epoch),
        enc_superblock(s).subrange(24, 32) == spec_u64_to_le_bytes(s.ckpt_id),
        enc_superblock(s).subrange(32, 40) == spec_u64_to_le_bytes(s.ckpt_blocks),
        enc_superblock(s).subrange(40, 48) == spec_u64_to_le_bytes(s.log_gen),
{
    let e = enc_superblock(s);
    assert(spec_u32_to_le_bytes(SB_MAGIC).len() == 4);
    assert(spec_u32_to_le_bytes(SB_VERSION).len() == 4);
    assert(spec_u64_to_le_bytes(s.seq).len() == 8);
    assert(spec_u64_to_le_bytes(s.ckpt_epoch).len() == 8);
    assert(spec_u64_to_le_bytes(s.ckpt_id).len() == 8);
    assert(spec_u64_to_le_bytes(s.ckpt_blocks).len() == 8);
    assert(spec_u64_to_le_bytes(s.log_gen).len() == 8);
    assert(spec_u32_to_le_bytes(spec_crc32c(sb_body(s))).len() == 4);
    assert(sb_body(s).len() == 48);
    assert(e.subrange(8, 16) =~= spec_u64_to_le_bytes(s.seq));
    assert(e.subrange(16, 24) =~= spec_u64_to_le_bytes(s.ckpt_epoch));
    assert(e.subrange(24, 32) =~= spec_u64_to_le_bytes(s.ckpt_id));
    assert(e.subrange(32, 40) =~= spec_u64_to_le_bytes(s.ckpt_blocks));
    assert(e.subrange(40, 48) =~= spec_u64_to_le_bytes(s.log_gen));
}

pub fn encode_superblock(s: &Superblock) -> (b: Vec<u8>)
    ensures
        b@ == enc_superblock(*s),
{
    let mut b: Vec<u8> = Vec::with_capacity(SB_SIZE);
    push_u32(&mut b, SB_MAGIC);
    push_u32(&mut b, SB_VERSION);
    push_u64(&mut b, s.seq);
    push_u64(&mut b, s.ckpt_epoch);
    push_u64(&mut b, s.ckpt_id);
    push_u64(&mut b, s.ckpt_blocks);
    push_u64(&mut b, s.log_gen);
    assert(b@ =~= sb_body(*s));
    let c = crc32c(b.as_slice());
    push_u32(&mut b, c);
    let z = [0u8; 12];
    b.extend_from_slice(&z);
    assert(b@ =~= enc_superblock(*s));
    b
}

/// Decodes the first SB_SIZE bytes of `b`.
///
/// The fields are read at their offsets, then the superblock is re-encoded
/// and compared with the input, which checks magic, version, CRC and the
/// zero tail in one step.
pub fn decode_superblock(b: &[u8]) -> (r: Option<Superblock>)
    ensures
        r matches Some(s) ==> b@.len() >= SB_SIZE && b@.subrange(0, SB_SIZE as int)
            == enc_superblock(s),
        forall|s: Superblock|
            b@.len() >= SB_SIZE && #[trigger] enc_superblock(s) == b@.subrange(0, SB_SIZE as int)
                ==> r == Some(s),
{
    if b.len() < SB_SIZE {
        return None;
    }
    let s = Superblock {
        seq: u64_from_le_bytes(slice_subrange(b, 8, 16)),
        ckpt_epoch: u64_from_le_bytes(slice_subrange(b, 16, 24)),
        ckpt_id: u64_from_le_bytes(slice_subrange(b, 24, 32)),
        ckpt_blocks: u64_from_le_bytes(slice_subrange(b, 32, 40)),
        log_gen: u64_from_le_bytes(slice_subrange(b, 40, 48)),
    };
    let e = encode_superblock(&s);
    let w = slice_subrange(b, 0, SB_SIZE);
    proof {
        assert forall|s2: Superblock| #[trigger]
            enc_superblock(s2) == b@.subrange(0, SB_SIZE as int) implies s2 == s by {
            lemma_sb_layout(s2);
            let w2 = b@.subrange(0, SB_SIZE as int);
            assert(b@.subrange(8, 16) =~= w2.subrange(8, 16));
            assert(b@.subrange(16, 24) =~= w2.subrange(16, 24));
            assert(b@.subrange(24, 32) =~= w2.subrange(24, 32));
            assert(b@.subrange(32, 40) =~= w2.subrange(32, 40));
            assert(b@.subrange(40, 48) =~= w2.subrange(40, 48));
        }
    }
    if bytes_eq(e.as_slice(), w) {
        Some(s)
    } else {
        None
    }
}

/// Choose the current superblock from the two slots.
pub fn pick_superblock(a: Option<Superblock>, b: Option<Superblock>) -> (r: Option<Superblock>)
    ensures
        a is None && b is None ==> r is None,
        r matches Some(s) ==> (a == Some(s) || b == Some(s)),
        r matches Some(s) ==> (a matches Some(x) ==> x.seq <= s.seq) && (b matches Some(y)
            ==> y.seq <= s.seq),
{
    match (a, b) {
        (Some(x), Some(y)) => if x.seq >= y.seq {
            Some(x)
        } else {
            Some(y)
        },
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Superblock {
        Superblock {
            seq: 42,
            ckpt_epoch: 0x1122_3344_5566_7788,
            ckpt_id: 3,
            ckpt_blocks: u64::MAX,
            log_gen: 9,
        }
    }

    #[test]
    fn roundtrip() {
        let s = sample();
        let b = encode_superblock(&s);
        assert_eq!(b.len(), SB_SIZE);
        assert_eq!(&b[0..4], b"CLSB");
        assert_eq!(decode_superblock(&b), Some(s));
        // A full slot: the bytes after SB_SIZE are ignored.
        let mut slot = b.clone();
        slot.resize(SB_SLOT, 0xAB);
        assert_eq!(decode_superblock(&slot), Some(s));
        let z = Superblock { seq: 0, ckpt_epoch: 0, ckpt_id: 0, ckpt_blocks: 0, log_gen: 0 };
        assert_eq!(decode_superblock(&encode_superblock(&z)), Some(z));
    }

    #[test]
    fn rejects_corruption() {
        let b = encode_superblock(&sample());
        for i in 0..SB_SIZE {
            for bit in [0x01u8, 0x80] {
                let mut c = b.clone();
                c[i] ^= bit;
                assert_eq!(decode_superblock(&c), None, "flip at byte {i} accepted");
            }
        }
        assert_eq!(decode_superblock(&b[..SB_SIZE - 1]), None);
        assert_eq!(decode_superblock(&[]), None);
        assert_eq!(decode_superblock(&[0u8; SB_SIZE]), None);
    }

    #[test]
    fn pick() {
        let a = sample();
        let b = Superblock { seq: 43, ..a };
        assert_eq!(pick_superblock(Some(a), Some(b)), Some(b));
        assert_eq!(pick_superblock(Some(b), Some(a)), Some(b));
        assert_eq!(pick_superblock(None, Some(a)), Some(a));
        assert_eq!(pick_superblock(Some(a), None), Some(a));
        assert_eq!(pick_superblock(None, None), None);
    }
}
