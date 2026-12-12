//! Strict decoder for immutable checkpoint images. Completed records and
//! their original bytes exist only in the proof. Runtime storage is one
//! block of scratch and the largest record encountered so far.
use clank_wal::*;
use vstd::prelude::*;
use vstd::slice::*;

verus! {

pub struct CheckpointStream {
    id: u64,
    epoch: u64,
    blocks: u64,
    chunks: u64,
    payload: Vec<u8>,
    scratch: Vec<u8>,
    recs: Ghost<Seq<RecordV>>,
}

// Only full non-final chunks can be pending.
spec fn pending(id: u64, start: u64, count: u64, p: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(count as nat, |i: int| block_bytes(id, (start + i) as u64, 0,
        if i == 0 { FLAG_FIRST } else { 0u8 }, chunk_of(p, i as nat)))
}

impl CheckpointStream {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& self.blocks == log_blocks(self.id, self.recs@, Seq::empty()).len()
        &&& self.blocks + self.chunks <= u64::MAX
        &&& self.payload@.len() == self.chunks * PAYLOAD_MAX
        &&& forall|i: int| 0 <= i < self.recs@.len() ==>
            record_encodable(#[trigger] self.recs@[i]) && self.recs@[i].0 == self.epoch
    }

    pub closed spec fn bytes(&self) -> Seq<u8> {
        flatten(log_blocks(self.id, self.recs@, Seq::empty()))
            + flatten(pending(self.id, self.blocks, self.chunks, self.payload@))
    }

    pub closed spec fn records(&self) -> Seq<RecordV> {
        self.recs@
    }

    pub closed spec fn target(&self) -> (u64, u64) {
        (self.id, self.epoch)
    }

    pub fn new(id: u64, epoch: u64) -> (s: Self)
        ensures
            s.target() == (id, epoch),
            s.bytes().len() == 0,
            s.records().len() == 0,
    {
        Self { id, epoch, blocks: 0, chunks: 0, payload: Vec::new(), scratch: Vec::new(),
            recs: Ghost(Seq::empty()) }
    }

    pub closed spec fn accepts(&self, b: Seq<u8>) -> bool {
        let f = blk_flags(b);
        let n = blk_plen(b);
        &&& self.blocks + self.chunks < u64::MAX
        &&& block_valid(self.id, (self.blocks + self.chunks) as u64, b)
        &&& blk_mark(b) == 0
        &&& (f == 1 || f == 3) == (self.chunks == 0)
        &&& 0 < n
        &&& if f >= 2 {
            exists|r: RecordV| record_encodable(r) && r.0 == self.epoch
                && #[trigger] enc_record(r) == self.payload@ + blk_chunk(b)
        } else { n == PAYLOAD_MAX }
    }

    /// Consume exactly one physical block. A failure consumes the stream,
    /// so a caller cannot finish a checkpoint after skipping a bad block.
    pub fn feed(self, b: &[u8]) -> (r: Option<(Self, Option<EpochRecord>)>)
        ensures
            r is Some <==> self.accepts(b@),
            r matches Some((s, rec)) ==> {
                &&& s.target() == self.target()
                &&& s.bytes() == self.bytes() + b@
                &&& s.records() == match rec {
                    Some(v) => self.records().push(v@),
                    None => self.records(),
                }
            },
    {
        proof { use_type_invariant(&self); }
        let ghost rs = self.recs@;
        let ghost p = self.payload@;
        let id = self.id;
        let epoch = self.epoch;
        let blocks = self.blocks;
        let chunks = self.chunks;
        let mut payload = self.payload;
        let mut scratch = self.scratch;
        let _rs = self.recs;
        let no = blocks + chunks;
        if b.len() != BLOCK_SIZE || no == u64::MAX {
            return None;
        }
        let (f, n, mark) = check_block(id, no, b, &mut scratch)?;
        let last = f >= FLAG_LAST;
        if mark != 0 || (f == 1 || f == 3) != (chunks == 0) || n == 0 || (!last && n != PAYLOAD_MAX) {
            return None;
        }
        payload.extend_from_slice(slice_subrange(b, HEADER_SIZE, HEADER_SIZE + n));
        assert(payload@ =~= p + blk_chunk(b@));
        let ghost prev = pending(id, blocks, chunks, p);
        let ghost next = prev.push(b@);
        proof {
            assert(next.drop_last() =~= prev);
            assert(next.last() == b@);
            assert(flatten(next) == flatten(prev) + b@);
            assert(nblocks(payload@.len()) == chunks + 1);
            assert forall|i: int| 0 <= i < chunks implies
                chunk_of(payload@, i as nat) == #[trigger] chunk_of(p, i as nat) by {
                assert(chunk_of(payload@, i as nat) =~= chunk_of(p, i as nat));
            }
            assert(chunk_of(payload@, chunks as nat) =~= blk_chunk(b@));
            assert(b@ == block_bytes(id, no, 0, f, blk_chunk(b@)));
        }
        if !last {
            assert(next =~= pending(id, blocks, (chunks + 1) as u64, payload@));
            return Some((Self { id, epoch, blocks, chunks: chunks + 1, payload, scratch, recs: Ghost(rs) }, None));
        }
        let rec = decode_record(payload.as_slice())?;
        if rec.epoch != epoch {
            return None;
        }
        let ghost more = rs.push(rec@);
        proof {
            assert(next =~= frame(id, blocks as nat, 0, payload@));
            assert(more.drop_last() =~= rs);
            crate::model::lemma_flatten_cat(log_blocks(id, rs, Seq::empty()), next);
            assert forall|i: int| 0 <= i < more.len() implies
                record_encodable(#[trigger] more[i]) && more[i].0 == epoch by {
                if i < rs.len() { assert(more[i] == rs[i]); }
            }
        }
        payload.clear();
        Some((Self { id, epoch, blocks: no + 1, chunks: 0, payload, scratch, recs: Ghost(more) }, Some(rec)))
    }

    pub closed spec fn matches_target(&self, id: u64, epoch: u64, blocks: u64) -> bool {
        self.target() == (id, epoch) && self.chunks == 0 && self.blocks == blocks
    }

    pub fn complete(&self, id: u64, epoch: u64, blocks: u64) -> (ok: bool)
        ensures
            ok == self.matches_target(id, epoch, blocks),
            ok ==> self.target() == (id, epoch),
            ok ==> crate::recovery::recovered_from(id, self.bytes(), self.records(), blocks),
            ok ==> forall|i: int| 0 <= i < self.records().len() ==> (#[trigger] self.records()[i]).0 == epoch,
    {
        if self.id != id || self.epoch != epoch || self.chunks != 0 || self.blocks != blocks {
            return false;
        }
        proof {
            use_type_invariant(self);
            let rs = self.recs@;
            let ms = Seq::<u64>::empty();
            let d = log_blocks(id, rs, ms);
            assert(self.bytes() =~= flatten(d));
            crate::ckpt::lemma_log_disk(id, rs);
            assert(rs.take(rs.len() as int) =~= rs);
            assert(crash_ok(id, rs, ms, rs.len(), d));
            lemma_scan_crash(id, rs, ms, rs.len(), d);
            assert forall|w: Seq<RecordV>, marks: Seq<u64>, k: nat| #[trigger]
                crash_ok(id, w, marks, k, d) implies exists|m: nat| #![trigger w.take(m as int)]
                    k <= m <= w.len() && rs == w.take(m as int)
                    && blocks == log_blocks(id, w.take(m as int), marks).len() by {
                lemma_scan_crash(id, w, marks, k, d);
                let j = choose|j: int| #![trigger w.take(j)] k <= j <= w.len()
                    && rs == w.take(j) && blocks == log_blocks(id, w.take(j), marks).len();
                assert(w.take((j as nat) as int) == rs);
            }
        }
        true
    }
}

}
