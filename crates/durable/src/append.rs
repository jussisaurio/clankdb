//! Check the observed append boundary before issuing any image writes.
//! The caller supplies one-byte read counts at the advertised end and,
//! for a nonempty file, at the preceding byte. A backend can report an
//! arbitrary length. A truthful end probe protects
//! the complete file. The floor protects every byte below it even if
//! both probes and the reported length are wrong.
// Verus reasons directly about the remainder in the alignment contracts.
#![allow(clippy::manual_is_multiple_of)]

#[cfg(verus_keep_ghost)]
use crate::model::{lemma_write_outside, write_into};
use clank_wal::BLOCK_SIZE;
use vstd::prelude::*;

verus! {

/// Count returned by a successful one-byte read at the given offset.
pub open spec fn one_read(actual: u64, offset: u64) -> nat {
    if offset < actual { 1 } else { 0 }
}

pub struct AppendCursor {
    next: u64,
}

impl AppendCursor {
    pub closed spec fn pos(&self) -> int { self.next as int }

    /// The reported length is only a candidate. The last-byte count
    /// is zero by convention when there is no preceding byte.
    pub fn start(len: u64, floor: u64, last: usize, eof: usize) -> (r: Option<Self>)
        ensures
            r is Some <==> len >= floor && eof == 0 && last == (if len == 0 { 0int } else { 1int })
                && ((len as int + BLOCK_SIZE - 1) / (BLOCK_SIZE as int)) * BLOCK_SIZE <= u64::MAX,
            r matches Some(c) ==> {
                &&& c.pos() >= floor
                &&& len <= c.pos() < len + BLOCK_SIZE
                &&& c.pos() % (BLOCK_SIZE as int) == 0
                &&& forall|actual: u64| eof == #[trigger] one_read(actual, len) ==> c.pos() >= actual
                &&& forall|actual: u64| eof == #[trigger] one_read(actual, len)
                    && (len == 0 || last == one_read(actual, (len - 1) as u64)) ==> len == actual
            },
    {
        if len < floor || eof != 0 || last != (if len == 0 { 0 } else { 1 }) { return None; }
        let size = BLOCK_SIZE as u64;
        let blocks = len / size;
        let blocks = if len % size > 0 { blocks + 1 } else { blocks };
        if blocks > u64::MAX / size { return None; }
        Some(Self { next: blocks * size })
    }

    pub fn block(&self) -> (r: u64)
        ensures r as int == self.pos() / (BLOCK_SIZE as int),
    {
        self.next / (BLOCK_SIZE as u64)
    }

    pub fn end(&self) -> (r: u64)
        ensures r == self.pos(),
    { self.next }

    /// Any sequence of reservations is disjoint and moves forward.
    /// Even a torn write of a prefix cannot touch the previous bytes.
    pub fn reserve(&mut self, data: &[u8]) -> (r: Option<u64>)
        ensures
            r is Some <==> old(self).pos() % (BLOCK_SIZE as int) == 0
                && data.len() > 0 && data.len() % BLOCK_SIZE == 0
                && old(self).pos() + data.len() <= u64::MAX,
            r is None ==> final(self).pos() == old(self).pos(),
            r matches Some(off) ==> {
                &&& off == old(self).pos()
                &&& final(self).pos() == off + data.len()
                &&& final(self).pos() % (BLOCK_SIZE as int) == 0
                &&& forall|before: Seq<u8>, bytes: Seq<u8>| before.len() <= off ==>
                    #[trigger] write_into(before, off as int, bytes).take(before.len() as int) == before
            },
    {
        let start = self.next;
        if start % (BLOCK_SIZE as u64) > 0 || data.is_empty() || data.len() % BLOCK_SIZE > 0
            || data.len() as u64 > u64::MAX - start { return None; }
        self.next = start + data.len() as u64;
        proof {
            assert forall|before: Seq<u8>, bytes: Seq<u8>| before.len() <= start implies
                #[trigger] write_into(before, start as int, bytes).take(before.len() as int) == before by {
                lemma_write_outside(before, start as int, bytes, 0, before.len() as int);
                assert(before.subrange(0, before.len() as int) =~= before);
            }
        }
        Some(start)
    }
}

}
