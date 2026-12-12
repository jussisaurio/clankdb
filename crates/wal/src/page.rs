//! The frame of a page in the page file: one node's image, written by a
//! checkpoint at a block boundary and never rewritten while a superblock
//! reaches it.
//!
//! Layout: the CRC32C of the rest of the frame, the magic "CLPG", the
//! number of the page's first block, the epoch of the checkpoint that wrote
//! it, the payload length, then the payload. The writer pads the frame
//! with zeros to a block boundary, so no two pages share a block.
//!
//! What fails to decode: a torn page (the CRC), a page written to the wrong
//! place (the block number), anything that is not a page (the magic). A
//! stale page, a valid frame that the parent no longer names, is caught by
//! the parent, which keeps a copy of its child's CRC.
use crate::codec::*;
use crate::crc::*;
use crate::frame::{bytes_eq, BLOCK_SIZE};
use vstd::bytes::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

broadcast use crate::codec::le::group_le;

pub const PAGE_MAGIC: u32 = 0x47504C43;  // "CLPG"

/// The bytes before the payload.
pub const PAGE_HDR: usize = 32;

/// Bytes 4..32: magic, block, epoch, payload length.
pub open spec fn page_head(block: u64, epoch: u64, n: u64) -> Seq<u8> {
    spec_u32_to_le_bytes(PAGE_MAGIC) + spec_u64_to_le_bytes(block) + spec_u64_to_le_bytes(epoch)
        + spec_u64_to_le_bytes(n)
}

/// What the CRC covers.
pub open spec fn page_body(block: u64, epoch: u64, p: Seq<u8>) -> Seq<u8> {
    page_head(block, epoch, p.len() as u64) + p
}

/// The frame of payload `p` as the page at `block`, written at `epoch`
/// (without the padding).
pub open spec fn page_bytes(block: u64, epoch: u64, p: Seq<u8>) -> Seq<u8> {
    spec_u32_to_le_bytes(spec_crc32c(page_body(block, epoch, p))) + page_body(block, epoch, p)
}

proof fn lemma_page_layout(block: u64, epoch: u64, p: Seq<u8>)
    ensures
        page_head(block, epoch, p.len() as u64).len() == 28,
        page_bytes(block, epoch, p).len() == PAGE_HDR + p.len(),
        page_bytes(block, epoch, p).subrange(4, PAGE_HDR as int) == page_head(
            block,
            epoch,
            p.len() as u64,
        ),
        page_bytes(block, epoch, p).subrange(16, 24) == spec_u64_to_le_bytes(epoch),
        page_bytes(block, epoch, p).subrange(24, 32) == spec_u64_to_le_bytes(p.len() as u64),
{
    let c = spec_u32_to_le_bytes(spec_crc32c(page_body(block, epoch, p)));
    let h = page_head(block, epoch, p.len() as u64);
    let e = page_bytes(block, epoch, p);
    assert(c.len() == 4);
    assert(spec_u32_to_le_bytes(PAGE_MAGIC).len() == 4);
    assert(spec_u64_to_le_bytes(block).len() == 8);
    assert(spec_u64_to_le_bytes(epoch).len() == 8);
    assert(spec_u64_to_le_bytes(p.len() as u64).len() == 8);
    assert(h.len() == 28);
    assert(e =~= c + h + p);
    assert(e.subrange(4, PAGE_HDR as int) =~= h);
    assert(e.subrange(16, 24) =~= spec_u64_to_le_bytes(epoch));
    assert(e.subrange(24, 32) =~= spec_u64_to_le_bytes(p.len() as u64));
}

/// Appends the frame of `payload` as the page at `block`, written at
/// `epoch`, then zeros up to the next multiple of BLOCK_SIZE of `out`'s
/// length.
pub fn encode_page(block: u64, epoch: u64, payload: &[u8], out: &mut Vec<u8>)
    requires
        old(out)@.len() + PAGE_HDR + payload@.len() + BLOCK_SIZE <= usize::MAX,
    ensures
        final(out)@.subrange(0, old(out)@.len() + PAGE_HDR + payload@.len()) == old(out)@
            + page_bytes(block, epoch, payload@),
        forall|i: int|
            old(out)@.len() + PAGE_HDR + payload@.len() <= i < final(out)@.len() ==> #[trigger] final(out)@[i] == 0,
        final(out)@.len() % (BLOCK_SIZE as nat) == 0,
        final(out)@.len() < old(out)@.len() + PAGE_HDR + payload@.len() + BLOCK_SIZE,
{
    let ghost o = out@;
    let ghost h = page_head(block, epoch, payload@.len() as u64);
    let start = out.len();
    out.reserve(PAGE_HDR + payload.len() + BLOCK_SIZE);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    out.push(0u8);
    push_u32(out, PAGE_MAGIC);
    push_u64(out, block);
    push_u64(out, epoch);
    push_u64(out, payload.len() as u64);
    out.extend_from_slice(payload);
    let end = out.len();
    proof {
        lemma_page_layout(block, epoch, payload@);
        assert(out@ =~= o + seq![0u8, 0u8, 0u8, 0u8] + h + payload@);
        assert(out@.subrange(start + 4, end as int) =~= page_body(block, epoch, payload@));
    }
    let c = crc32c(slice_subrange(out.as_slice(), start + 4, end));
    let a = u32_le(c);
    out.set(start, a[0]);
    out.set(start + 1, a[1]);
    out.set(start + 2, a[2]);
    out.set(start + 3, a[3]);
    assert(out@ =~= o + page_bytes(block, epoch, payload@));
    let ghost framed = out@;
    let r = end % BLOCK_SIZE;
    if r != 0 {
        let z = [0u8; BLOCK_SIZE];
        out.extend_from_slice(slice_subrange(z.as_slice(), 0, BLOCK_SIZE - r));
        assert(out@.subrange(0, end as int) =~= framed);
    } else {
        assert(out@.subrange(0, end as int) =~= framed);
    }
}

/// What `decode_page` reads from a valid frame. The payload is the bytes
/// `PAGE_HDR..PAGE_HDR + len` of the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageHead {
    pub epoch: u64,
    pub len: usize,
    /// The frame's CRC, which the page's parent keeps a copy of.
    pub crc: u32,
}

/// Decodes the frame at the start of `b` as the page at `block`. It returns
/// a head iff `b` starts with the frame of some payload at `block`.
pub fn decode_page(b: &[u8], block: u64) -> (r: Option<PageHead>)
    ensures
        r matches Some(h) ==> PAGE_HDR + h.len <= b@.len() && prefix_at(
            b@,
            0,
            page_bytes(block, h.epoch, b@.subrange(PAGE_HDR as int, PAGE_HDR + h.len)),
        ) && h.crc == spec_crc32c(
            page_body(block, h.epoch, b@.subrange(PAGE_HDR as int, PAGE_HDR + h.len)),
        ),
        forall|e: u64, p: Seq<u8>| #[trigger]
            prefix_at(b@, 0, page_bytes(block, e, p)) ==> r == Some(
                PageHead { epoch: e, len: p.len() as usize, crc: spec_crc32c(page_body(block, e, p)) },
            ),
{
    if b.len() < PAGE_HDR {
        proof {
            assert forall|e: u64, p: Seq<u8>| #[trigger]
                prefix_at(b@, 0, page_bytes(block, e, p)) implies false by {
                lemma_page_layout(block, e, p);
            }
        }
        return None;
    }
    let epoch = u64_from_le_bytes(slice_subrange(b, 16, 24));
    let n64 = u64_from_le_bytes(slice_subrange(b, 24, 32));
    proof {
        // A frame at the start of `b` declares its epoch and length.
        assert forall|e: u64, p: Seq<u8>| #[trigger]
            prefix_at(b@, 0, page_bytes(block, e, p)) implies e == epoch && n64 == p.len() as u64
            && p.len() <= b@.len() - PAGE_HDR by {
            lemma_page_layout(block, e, p);
            let w = b@.subrange(0, PAGE_HDR + p.len());
            assert(b@.subrange(16, 24) =~= w.subrange(16, 24));
            assert(b@.subrange(24, 32) =~= w.subrange(24, 32));
        }
    }
    if n64 > (b.len() - PAGE_HDR) as u64 {
        return None;
    }
    let n = n64 as usize;
    let mut h: Vec<u8> = Vec::with_capacity(PAGE_HDR - 4);
    push_u32(&mut h, PAGE_MAGIC);
    push_u64(&mut h, block);
    push_u64(&mut h, epoch);
    push_u64(&mut h, n64);
    let ghost p = b@.subrange(PAGE_HDR as int, PAGE_HDR + n);
    proof {
        lemma_page_layout(block, epoch, p);
        assert(h@ =~= page_head(block, epoch, p.len() as u64));
        assert forall|e: u64, q: Seq<u8>| #[trigger]
            prefix_at(b@, 0, page_bytes(block, e, q)) implies q == p by {
            lemma_page_layout(block, e, q);
            assert(b@.subrange(0, PAGE_HDR + q.len()).subrange(PAGE_HDR as int, PAGE_HDR + q.len())
                =~= q);
            assert(q =~= p);
        }
    }
    if !bytes_eq(h.as_slice(), slice_subrange(b, 4, PAGE_HDR)) {
        proof {
            assert forall|e: u64, q: Seq<u8>| #[trigger]
                prefix_at(b@, 0, page_bytes(block, e, q)) implies false by {
                lemma_page_layout(block, e, q);
                assert(b@.subrange(4, PAGE_HDR as int) =~= b@.subrange(0, PAGE_HDR + q.len()).subrange(
                    4,
                    PAGE_HDR as int,
                ));
            }
        }
        return None;
    }
    let body = slice_subrange(b, 4, PAGE_HDR + n);
    assert(body@ =~= page_body(block, epoch, p));
    let c = crc32c(body);
    let a = u32_le(c);
    if !bytes_eq(a.as_slice(), slice_subrange(b, 0, 4)) {
        proof {
            assert forall|e: u64, q: Seq<u8>| #[trigger]
                prefix_at(b@, 0, page_bytes(block, e, q)) implies false by {
                lemma_page_layout(block, e, q);
                assert(b@.subrange(0, 4) =~= b@.subrange(0, PAGE_HDR + q.len()).subrange(0, 4));
                assert(page_bytes(block, e, q).subrange(0, 4) =~= spec_u32_to_le_bytes(
                    spec_crc32c(page_body(block, e, q)),
                ));
            }
        }
        return None;
    }
    proof {
        assert(b@.subrange(0, PAGE_HDR + n) =~= a@ + body@);
        assert(b@.subrange(0, PAGE_HDR + n) =~= page_bytes(block, epoch, p));
    }
    Some(PageHead { epoch, len: n, crc: c })
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn payload(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 7 + 1) as u8).collect()
    }

    fn page(block: u64, epoch: u64, p: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        encode_page(block, epoch, p, &mut out);
        out
    }

    #[test]
    fn roundtrip() {
        for n in [0usize, 1, 100, BLOCK_SIZE - PAGE_HDR, BLOCK_SIZE - PAGE_HDR + 1, 3 * BLOCK_SIZE] {
            let p = payload(n);
            let b = page(7, 99, &p);
            assert_eq!(b.len() % BLOCK_SIZE, 0);
            assert_eq!(b.len(), (PAGE_HDR + n).div_ceil(BLOCK_SIZE) * BLOCK_SIZE);
            assert_eq!(&b[4..8], b"CLPG");
            let h = decode_page(&b, 7).unwrap();
            assert_eq!((h.epoch, h.len), (99, n));
            assert_eq!(&b[PAGE_HDR..PAGE_HDR + h.len], &p[..]);
            assert_eq!(h.crc.to_le_bytes(), b[0..4]);
            assert!(b[PAGE_HDR + n..].iter().all(|&x| x == 0));
        }
        // Pages follow each other at block boundaries.
        let mut run = page(3, 1, &payload(10));
        encode_page(4, 1, &payload(5000), &mut run);
        assert_eq!(run.len(), 3 * BLOCK_SIZE);
        assert_eq!(decode_page(&run[BLOCK_SIZE..], 4).unwrap().len, 5000);
        // The bytes after the frame are not read.
        assert_eq!(decode_page(&run, 3).unwrap().len, 10);
    }

    #[test]
    fn rejects_corruption() {
        let b = page(5, 2, &payload(300));
        for i in 0..PAGE_HDR + 300 {
            for bit in [0x01u8, 0x80] {
                let mut c = b.clone();
                c[i] ^= bit;
                assert_eq!(decode_page(&c, 5), None, "flip at byte {i} accepted");
            }
        }
        assert_eq!(decode_page(&b[..PAGE_HDR + 299], 5), None);
        assert_eq!(decode_page(&[], 5), None);
        assert_eq!(decode_page(&[0u8; BLOCK_SIZE], 0), None);
    }

    #[test]
    fn rejects_a_torn_or_misplaced_page() {
        let old = page(9, 1, &payload(2 * BLOCK_SIZE));
        let other: Vec<u8> = payload(2 * BLOCK_SIZE + 1).iter().map(|x| x ^ 0x5A).collect();
        let new = page(9, 2, &other);
        // A crash wrote the first block of the new page and not the rest.
        for k in 1..3 {
            let mut torn = new.clone();
            torn[k * BLOCK_SIZE..(k + 1) * BLOCK_SIZE].copy_from_slice(&old[k * BLOCK_SIZE..(k + 1) * BLOCK_SIZE]);
            assert_eq!(decode_page(&torn, 9), None);
        }
        let mut torn = old.clone();
        torn[..BLOCK_SIZE].copy_from_slice(&new[..BLOCK_SIZE]);
        assert_eq!(decode_page(&torn, 9), None);
        // A page read at another block.
        assert_eq!(decode_page(&new, 8), None);
        assert_eq!(decode_page(&new, 9).unwrap().epoch, 2);
    }
}
