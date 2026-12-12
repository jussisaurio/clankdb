//! Incremental record parsing. The caller retains only the undecoded
//! suffix. Operations are provisional until Exact coincides with LAST.
use super::*;

verus! {

broadcast use le::group_le;

pub struct RecordCursor {
    epoch: u64,
    count: u64,
    seen: u64,
    _ops: Ghost<Seq<LogOpV>>,
}

pub enum Advance {
    /// Discard exactly this many bytes, then call advance again.
    Op(LogOp, usize),
    /// No bytes remain and exactly the declared operations have arrived.
    Exact,
    /// No complete record yet. May still turn out to be malformed.
    Pending,
    /// No possible continuation encodes a record. Stop buffering.
    Invalid,
}

impl RecordCursor {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self._ops@.len() == self.seen <= self.count && ops_ok(self._ops@)
    }

    pub closed spec fn consumed(&self) -> Seq<u8> {
        enc_u64(self.epoch) + enc_u64(self.count) + enc_ops(self._ops@)
    }

    pub closed spec fn provisional(&self) -> RecordV {
        (self.epoch, self._ops@)
    }

    pub fn epoch(&self) -> (r: u64)
        ensures r == self.provisional().0,
    {
        self.epoch
    }

    /// Discard exactly the 16 header bytes on success.
    pub fn start(b: &[u8]) -> (r: Option<Self>)
        ensures
            r is Some <==> b.len() >= 16,
            r matches Some(c) ==> c.consumed() == b@.take(16) && c.provisional().1.len() == 0,
            r is None ==> forall|w: RecordV| #[trigger] enc_record(w) != b@,
    {
        proof {
            assert forall|w: RecordV| #[trigger] enc_record(w).len() >= 16 by {}
        }
        let epoch = match read_u64(b, 0) { Some((x, _)) => x, None => return None };
        let count = match read_u64(b, 8) { Some((x, _)) => x, None => return None };
        proof {
            lemma_prefix_cat(b@, 0, enc_u64(epoch), enc_u64(count));
            assert(b@.take(16) =~= b@.subrange(0, 16));
        }
        Some(Self { epoch, count, seen: 0, _ops: Ghost(Seq::empty()) })
    }

    /// Any valid completion agrees with every operation already returned.
    proof fn agree(&self, tail: Seq<u8>, w: RecordV)
        requires self.wf(), record_encodable(w), enc_record(w) == self.consumed() + tail,
        ensures
            self.provisional().0 == w.0,
            self.provisional().1.is_prefix_of(w.1),
            self.seen == w.1.len() ==> tail.len() == 0,
            self.seen < w.1.len() ==> prefix_at(tail, 0, enc_op(w.1[self.seen as int])),
            self.count == w.1.len(),
    {
        let b = enc_record(w);
        let i = self.seen as int;
        lemma_prefix_whole(b);
        lemma_record_split(b, w);
        lemma_prefix_cat(b, 0, self.consumed(), tail);
        lemma_prefix_cat3(b, 0, enc_u64(self.epoch), enc_u64(self.count), enc_ops(self._ops@));
        lemma_u64_at(b, 0, self.epoch, w.0);
        lemma_u64_at(b, 8, self.count, w.1.len() as u64);
        lemma_ops_prefix(b, 16, w.1, i);
        assert(ops_ok(w.1.take(i))) by {
            assert forall|j: int| 0 <= j < i implies op_encodable(#[trigger] w.1.take(i)[j]) by {
                assert(w.1.take(i)[j] == w.1[j]);
            }
        }
        lemma_ops_at(b, 16, self._ops@, w.1.take(i));
        if i == w.1.len() {
            assert(w.1.take(i) =~= w.1);
        } else {
            lemma_ops_step(b, 16, w.1, i);
            let e = enc_op(w.1[i]);
            let p = self.consumed().len() as int;
            assert(prefix_at(b, p, e));
            assert(tail.subrange(0, e.len() as int) =~= b.subrange(p, p + e.len()));
        }
    }

    pub fn advance(&mut self, tail: &[u8]) -> (r: Advance)
        ensures
            r matches Advance::Op(op, n) ==> {
                &&& 0 < n <= tail.len()
                &&& final(self).consumed() == old(self).consumed() + tail@.take(n as int)
                &&& final(self).provisional() == (old(self).provisional().0, old(self).provisional().1.push(op@))
            },
            !(r is Op) ==> *final(self) == *old(self),
            r is Exact ==> record_encodable(old(self).provisional())
                && enc_record(old(self).provisional()) == old(self).consumed() + tail@,
            r is Pending || r is Invalid ==> forall|w: RecordV|
                record_encodable(w) ==> #[trigger] enc_record(w) != old(self).consumed() + tail@,
            r is Invalid ==> forall|w: RecordV| record_encodable(w) ==>
                !(old(self).consumed() + tail@).is_prefix_of(#[trigger] enc_record(w)),
    {
        proof { use_type_invariant(&*self); }
        if self.seen == self.count {
            if tail.is_empty() {
                assert(self.consumed() + tail@ =~= self.consumed());
                return Advance::Exact;
            }
        } else if tail.is_empty() || (1 <= tail[0] && tail[0] <= 4) {
            match parse_op(tail, 0) {
                Some((op, n)) => {
                    let ghost s = self._ops@;
                    proof {
                        lemma_op_tag(op@);
                        assert(tail@.take(n as int) =~= enc_op(op@));
                        assert(s.push(op@).drop_last() =~= s);
                        assert forall|i: int| 0 <= i < s.len() + 1 implies op_encodable(#[trigger] s.push(op@)[i]) by {
                            if i < s.len() { assert(s.push(op@)[i] == s[i]); }
                        }
                    }
                    *self = Self { epoch: self.epoch, count: self.count, seen: self.seen + 1,
                        _ops: Ghost(s.push(op@)) };
                    assert(self.consumed() =~= old(self).consumed() + tail@.take(n as int));
                    return Advance::Op(op, n);
                },
                None => {
                    proof {
                        assert forall|w: RecordV| record_encodable(w) implies
                            #[trigger] enc_record(w) != self.consumed() + tail@ by {
                            if enc_record(w) == self.consumed() + tail@ {
                                self.agree(tail@, w);
                                assert(op_encodable(w.1[self.seen as int]));
                            }
                        }
                    }
                    return Advance::Pending;
                },
            }
        }
        proof {
            assert forall|w: RecordV| record_encodable(w) implies
                !(self.consumed() + tail@).is_prefix_of(#[trigger] enc_record(w)) by {
                let b = enc_record(w);
                let p = self.consumed() + tail@;
                if p.is_prefix_of(b) {
                    let t = tail@ + b.skip(p.len() as int);
                    assert(p =~= b.take(p.len() as int));
                    assert(b =~= p + b.skip(p.len() as int));
                    assert(b =~= self.consumed() + t);
                    self.agree(t, w);
                    if self.seen < self.count {
                        lemma_op_split(t, 0, w.1[self.seen as int]);
                        assert(t[0] == tail@[0]);
                    }
                }
            }
        }
        Advance::Invalid
    }
}

/// A single framed group. Only the unfinished operation and a batch of
/// new input need buffering on valid streams. On malformed input a nested
/// parse failure may remain Pending all the way to LAST.
pub struct RecordBuffer {
    cursor: Option<RecordCursor>,
    tail: Vec<u8>,
    retry: usize,
    invalid: bool,
    _bytes: Ghost<Seq<u8>>,
}

const BATCH: usize = 65536;

spec fn impossible(b: Seq<u8>) -> bool {
    forall|w: RecordV| record_encodable(w) ==> !b.is_prefix_of(#[trigger] enc_record(w))
}

proof fn extend_impossible(b: Seq<u8>, t: Seq<u8>)
    requires impossible(b),
    ensures impossible(b + t), crate::frame::dec(b + t) is None,
{
    assert forall|w: RecordV| record_encodable(w) implies
        !(b + t).is_prefix_of(#[trigger] enc_record(w)) by {
        if (b + t).is_prefix_of(enc_record(w)) {
            assert(b =~= enc_record(w).take(b.len() as int));
        }
    }
}

impl RecordBuffer {
    pub closed spec fn bytes(&self) -> Seq<u8> { self._bytes@ }

    pub closed spec fn ops(&self) -> Seq<LogOpV> {
        match self.cursor {
            None => Seq::empty(),
            Some(c) => c.provisional().1,
        }
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        if self.invalid {
            impossible(self.bytes())
        } else {
            match self.cursor {
                None => self.bytes() == self.tail@,
                Some(c) => self.bytes() == c.consumed() + self.tail@,
            }
        }
    }

    pub fn new() -> (b: Self)
        ensures b.bytes().len() == 0, b.ops().len() == 0,
    {
        Self { cursor: None, tail: Vec::new(), retry: BATCH, invalid: false, _bytes: Ghost(Seq::empty()) }
    }

    /// The caller stages returned operations privately. Only Some(epoch)
    /// on LAST accepts all staged batches, including the final one.
    pub fn push(self, chunk: &[u8], last: bool) -> (out: (Self, Vec<LogOp>, Option<u64>))
        ensures
            !last ==> {
                &&& out.2 is None
                &&& out.0.bytes() == self.bytes() + chunk@
                &&& out.0.ops() == self.ops() + out.1.deep_view()
            },
            last ==> {
                let d = crate::frame::dec(self.bytes() + chunk@);
                &&& out.0.bytes().len() == 0
                &&& out.0.ops().len() == 0
                &&& (out.2 is Some <==> d is Some)
                &&& (out.2 matches Some(e) ==> d == Some((e, self.ops() + out.1.deep_view())))
            },
    {
        proof { use_type_invariant(&self); }
        let ghost b = self.bytes() + chunk@;
        let ghost before = self.ops();
        let mut batch: Vec<LogOp> = Vec::new();
        assert(batch.deep_view() =~= Seq::<LogOpV>::empty());
        assert(before + batch.deep_view() =~= before);
        let mut buf = self.tail;
        let cursor = self.cursor;
        let retry = self.retry;
        let invalid = self.invalid;
        let _bytes = self._bytes;
        if invalid {
            proof { extend_impossible(self.bytes(), chunk@); }
            if last { return (Self::new(), batch, None); }
            return (Self { cursor, tail: buf, retry, invalid, _bytes: Ghost(b) }, batch, None);
        }
        buf.extend_from_slice(chunk);
        proof {
            if let Some(c) = &cursor {
                assert(b =~= c.consumed() + buf@);
            } else {
                assert(self.bytes() == self.tail@);
                assert(b == buf@);
            }
            assert(match cursor {
                None => b == buf@,
                Some(c) => b == c.consumed() + buf@,
            });
        }
        if !last && buf.len() < retry {
            return (Self { cursor, tail: buf, retry, invalid, _bytes: Ghost(b) }, batch, None);
        }
        let (mut c, mut at) = match cursor {
            Some(c) => (c, 0usize),
            None => match RecordCursor::start(buf.as_slice()) {
                Some(c) => {
                    assert(b =~= c.consumed() + buf@.skip(16));
                    assert(before =~= c.provisional().1);
                    (c, 16usize)
                },
                None => {
                    assert(b == buf@);
                    if last { return (Self::new(), batch, None); }
                    return (Self { cursor: None, tail: buf, retry, invalid, _bytes: Ghost(b) }, batch, None);
                },
            },
        };
        assert(buf@.skip(0) =~= buf@);
        loop
            invariant
                at <= buf.len(),
                b == self.bytes() + chunk@,
                before == self.ops(),
                b == c.consumed() + buf@.skip(at as int),
                c.provisional().1 == before + batch.deep_view(),
            decreases buf.len() - at,
        {
            let tail = slice_subrange(buf.as_slice(), at, buf.len());
            assert(tail@ =~= buf@.skip(at as int));
            match c.advance(tail) {
                Advance::Op(op, n) => {
                    let ghost old_ops = batch.deep_view();
                    batch.push(op);
                    proof {
                        assert(batch.deep_view() =~= old_ops.push(op@));
                        assert(c.provisional().1 =~= before + batch.deep_view());
                        assert(tail@ =~= tail@.take(n as int) + buf@.skip(at + n));
                        assert(b =~= c.consumed() + buf@.skip(at + n));
                    }
                    at += n;
                },
                status => {
                    if last {
                        if let Advance::Exact = status {
                            proof { crate::frame::lemma_dec_enc(c.provisional()); }
                            return (Self::new(), batch, Some(c.epoch()));
                        }
                        assert(crate::frame::dec(b) is None);
                        return (Self::new(), batch, None);
                    }
                    if let Advance::Invalid = status {
                        assert(impossible(b));
                        return (Self { cursor: Some(c), tail: Vec::new(), retry: BATCH,
                            invalid: true, _bytes: Ghost(b) }, batch, None);
                    }
                    // A partial wide operation may need several blocks.
                    // Retry at geometric intervals to avoid quadratic work.
                    let retry = tail.len().saturating_add(if tail.len() > BATCH { tail.len() } else { BATCH });
                    let rest = if at == 0 { buf } else { slice_to_vec(tail) };
                    assert(b == c.consumed() + rest@);
                    return (Self { cursor: Some(c), tail: rest, retry,
                        invalid: false, _bytes: Ghost(b) }, batch, None);
                },
            }
        }
    }
}

impl Default for RecordBuffer {
    fn default() -> Self {
        Self::new()
    }
}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{decode_record, encode_record};

    fn check(mut b: RecordBuffer, bytes: &[u8], width: usize, empty_last: bool) -> RecordBuffer {
        let mut staged = Vec::new();
        let body = if empty_last { bytes.len() } else { bytes.len().saturating_sub(width) };
        for part in bytes[..body].chunks(width) {
            let (next, mut ops, epoch) = b.push(part, false);
            assert!(epoch.is_none());
            staged.append(&mut ops);
            b = next;
        }
        let (next, mut ops, epoch) = b.push(&bytes[body..], true);
        let whole = decode_record(bytes);
        assert_eq!(epoch, whole.as_ref().map(|r| r.epoch));
        if let Some(epoch) = epoch {
            staged.append(&mut ops);
            let mut out = vec![];
            encode_record(&EpochRecord { epoch, ops: staged }, &mut out);
            assert_eq!(out, bytes);
        }
        assert!(next.tail.is_empty() && next.cursor.is_none() && !next.invalid);
        next
    }

    #[test]
    fn buffered_matches_record_decoder_across_batches_and_resets() {
        let mut ops: Vec<_> = (0..20_000).map(|i| LogOp::Del { table: 1, key: Key::W(i) }).collect();
        ops.insert(9000, LogOp::Del { table: 1, key: Key::B(vec![42; 4 * BATCH]) });
        let mut bytes = vec![];
        encode_record(&EpochRecord { epoch: 42, ops }, &mut bytes);
        let mut b = RecordBuffer::new();
        for width in [4056, BATCH, BATCH + 1] {
            for empty_last in [true, false] {
                for cut in [0, 15, 16, BATCH - 1, BATCH, 3 * BATCH, bytes.len() - 1, bytes.len()] {
                    b = check(b, &bytes[..cut], width, empty_last);
                }
            }
        }
        bytes.push(255);
        b = check(b, &bytes, 4056, true);
        bytes[16 + 14 * 8000] = 255;
        b = check(b, &bytes, 4056, true);
        check(b, &[0; 16], 1, false);
    }

    #[test]
    fn small_operations_release_consumed_input_and_bad_tags_stop_accumulation() {
        let mut bytes = vec![];
        let ops = (0..100_000).map(|i| LogOp::Del { table: 1, key: Key::W(i) }).collect();
        encode_record(&EpochRecord { epoch: 1, ops }, &mut bytes);
        let mut b = RecordBuffer::new();
        let mut total = 0;
        for chunk in bytes.chunks(4056) {
            let (next, ops, done) = b.push(chunk, false);
            total += ops.len();
            assert!(done.is_none() && next.tail.len() < BATCH + 14);
            b = next;
        }
        let (b, ops, done) = b.push(&[], true);
        assert_eq!(done, Some(1));
        assert_eq!(total + ops.len(), 100_000);
        bytes[16] = 255;
        let (b, _, _) = b.push(&bytes[..BATCH], false);
        assert!(b.invalid && b.tail.is_empty());
        let (b, _, _) = b.push(&bytes[BATCH..], false);
        assert!(b.invalid && b.tail.is_empty());
        assert!(b.push(&[], true).2.is_none());
    }
}
