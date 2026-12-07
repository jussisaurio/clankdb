//! The committer: epoch numbering, the hand-off of each committed epoch to
//! the log writer, and the checkpoint boundary of each log rotation.
//!
//! The commit lane decides each batch (the verified `clank_txn`
//! validation) and submits the batch's record payload under the next epoch
//! number. The committer queues the payloads and hands them to the log
//! writer one at a time, in epoch order. A checkpoint seals the queue at
//! the newest submitted epoch (the boundary): later epochs wait, and the
//! log may rotate to the next generation only once every epoch up to the
//! boundary has gone to the current one. The rotation then opens the
//! queue again.
//!
//! So the state at the boundary epoch, with the new generation as the first
//! log to replay, is a correct checkpoint: every epoch at or below the
//! boundary went to an older generation, every later epoch to the new one
//! or a later one (`lemma_seals`).
use std::collections::VecDeque;
use vstd::prelude::*;

verus! {

/// One entry of the committer's ghost trace.
pub enum CoFact {
    /// The commit lane submitted the payload of this epoch.
    Submit(u64, Seq<u8>),
    /// A checkpoint sealed the queue after this epoch (the boundary).
    Seal(u64),
    /// Epoch, generation, payload: handed to the log writer.
    Sent(u64, u64, Seq<u8>),
    /// The log rotated to this generation; the boundary it sealed.
    Rotate(u64, u64),
}

// ------------------------------------------------------------- trace folds

/// The payloads submitted, in order.
pub open spec fn subs(t: Seq<CoFact>) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        let s = subs(t.drop_last());
        match t.last() {
            CoFact::Submit(_, p) => s.push(p),
            _ => s,
        }
    }
}

/// How many epochs were handed to the log writer.
pub open spec fn nsent(t: Seq<CoFact>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        let n = nsent(t.drop_last());
        match t.last() {
            CoFact::Sent(_, _, _) => n + 1,
            _ => n,
        }
    }
}

/// The current log generation (`g0` until the first rotation).
pub open spec fn co_gen(g0: u64, t: Seq<CoFact>) -> u64
    decreases t.len(),
{
    if t.len() == 0 {
        g0
    } else {
        match t.last() {
            CoFact::Rotate(g, _) => g,
            _ => co_gen(g0, t.drop_last()),
        }
    }
}

/// The boundary of the open seal (none after a rotation).
pub open spec fn sealed(t: Seq<CoFact>) -> Option<u64>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else {
        match t.last() {
            CoFact::Seal(b) => Some(b),
            CoFact::Rotate(_, _) => None,
            _ => sealed(t.drop_last()),
        }
    }
}

/// The newest rotation: generation and boundary.
pub open spec fn last_rot(t: Seq<CoFact>) -> Option<(u64, u64)>
    decreases t.len(),
{
    if t.len() == 0 {
        None
    } else {
        match t.last() {
            CoFact::Rotate(g, b) => Some((g, b)),
            _ => last_rot(t.drop_last()),
        }
    }
}

/// The epoch, generation and payload of each epoch sent, in order.
pub open spec fn co_frs(t: Seq<CoFact>) -> Seq<(u64, u64, Seq<u8>)>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        let s = co_frs(t.drop_last());
        match t.last() {
            CoFact::Sent(e, g, p) => s.push((e, g, p)),
            _ => s,
        }
    }
}

/// THE COMMITTER'S SAFETY PROPERTIES. Fact `x` may follow trace `t`, for a
/// committer that started after epoch `e0` on log generation `g0`.
///
/// * `Submit`: epochs are numbered contiguously from `e0 + 1`.
/// * `Sent`: the next epoch not yet sent, with its submitted payload, to
///   the current generation, and never past an open seal's boundary.
/// * `Seal`: at the newest submitted epoch, only when no seal is open.
/// * `Rotate`: to the next generation, only when a seal is open and every
///   epoch up to its boundary has been sent.
pub open spec fn co_ok(e0: u64, g0: u64, t: Seq<CoFact>, x: CoFact) -> bool {
    let n = subs(t).len();
    let ns = nsent(t);
    match x {
        CoFact::Submit(e, _) => e == e0 + n + 1,
        CoFact::Seal(b) => sealed(t) is None && b == e0 + n,
        CoFact::Sent(e, g, p) => {
            &&& ns < n
            &&& e == e0 + ns + 1
            &&& p == subs(t)[ns as int]
            &&& g == co_gen(g0, t)
            &&& match sealed(t) {
                Some(b) => e <= b,
                None => true,
            }
        },
        CoFact::Rotate(g, b) => {
            &&& sealed(t) == Some(b)
            &&& b == e0 + ns
            &&& g == co_gen(g0, t) + 1
        },
    }
}

/// `co_ok` held at every point of `t`.
pub open spec fn co_all(e0: u64, g0: u64, t: Seq<CoFact>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> #[trigger] co_ok(e0, g0, t.take(i), t[i])
}

/// Epoch `e` was sent.
pub open spec fn was_sent(t: Seq<CoFact>, e: int) -> bool {
    exists|j: int| 0 <= j < t.len() && #[trigger] t[j] is Sent && t[j]->Sent_0 == e
}

/// What `co_all` implies for the whole trace.
///
/// * Sealing: a `Rotate(g, b)` comes after every epoch up to `b` was sent,
///   each to a generation below `g`, and before every later epoch is sent,
///   each to `g` or a later generation.
/// * Order: epochs are sent in increasing order (so at most once) and to
///   non-decreasing generations.
/// * Completeness: every epoch up to the newest sent one was sent (so
///   exactly once), with the payload submitted for it.
pub open spec fn co_props(e0: u64, g0: u64, t: Seq<CoFact>) -> bool {
    &&& forall|i: int, j: int|
        #![trigger t[i], t[j]]
        0 <= i < t.len() && 0 <= j < t.len() && t[i] is Rotate && t[j] is Sent ==> {
            &&& j < i ==> t[j]->Sent_0 <= t[i]->Rotate_1 && t[j]->Sent_1 < t[i]->Rotate_0
            &&& i < j ==> t[i]->Rotate_1 < t[j]->Sent_0 && t[i]->Rotate_0 <= t[j]->Sent_1
        }
    &&& forall|j: int, k: int|
        #![trigger t[j], t[k]]
        0 <= j < k < t.len() && t[j] is Sent && t[k] is Sent ==> t[j]->Sent_0 < t[k]->Sent_0 && t[j]->Sent_1
            <= t[k]->Sent_1
    &&& forall|e: int| e0 < e <= e0 + nsent(t) ==> #[trigger] was_sent(t, e)
    &&& forall|j: int|
        0 <= j < t.len() && #[trigger] t[j] is Sent ==> {
            &&& e0 < t[j]->Sent_0 <= e0 + subs(t).len()
            &&& t[j]->Sent_2 == subs(t)[t[j]->Sent_0 - e0 - 1]
        }
}

// ------------------------------------------------------------- lemmas

/// The folds after one more fact.
pub proof fn lemma_co_push(g0: u64, t: Seq<CoFact>, x: CoFact)
    ensures
        subs(t.push(x)) == (match x {
            CoFact::Submit(_, p) => subs(t).push(p),
            _ => subs(t),
        }),
        nsent(t.push(x)) == (match x {
            CoFact::Sent(_, _, _) => nsent(t) + 1,
            _ => nsent(t),
        }),
        co_gen(g0, t.push(x)) == (match x {
            CoFact::Rotate(g, _) => g,
            _ => co_gen(g0, t),
        }),
        sealed(t.push(x)) == (match x {
            CoFact::Seal(b) => Some(b),
            CoFact::Rotate(_, _) => None,
            _ => sealed(t),
        }),
        last_rot(t.push(x)) == (match x {
            CoFact::Rotate(g, b) => Some((g, b)),
            _ => last_rot(t),
        }),
        co_frs(t.push(x)) == (match x {
            CoFact::Sent(e, g, p) => co_frs(t).push((e, g, p)),
            _ => co_frs(t),
        }),
{
    assert(t.push(x).drop_last() =~= t);
}

proof fn lemma_co_all_push(e0: u64, g0: u64, t: Seq<CoFact>, x: CoFact)
    requires
        co_all(e0, g0, t),
        co_ok(e0, g0, t, x),
    ensures
        co_all(e0, g0, t.push(x)),
{
    let t2 = t.push(x);
    assert forall|i: int| 0 <= i < t2.len() implies #[trigger] co_ok(e0, g0, t2.take(i), t2[i]) by {
        if i < t.len() {
            assert(t2.take(i) =~= t.take(i));
            assert(co_ok(e0, g0, t.take(i), t[i]));
        } else {
            assert(t2.take(i) =~= t);
        }
    }
}

/// The prefix of length `k + 1` is the prefix of length `k` and `t[k]`.
proof fn lemma_take_step(t: Seq<CoFact>, k: int)
    requires
        0 <= k < t.len(),
    ensures
        t.take(k + 1) == t.take(k).push(t[k]),
{
    assert(t.take(k + 1) =~= t.take(k).push(t[k]));
}

/// The folds only grow along the trace; earlier submissions stay put.
proof fn lemma_mono(e0: u64, g0: u64, t: Seq<CoFact>, i: int, j: int)
    requires
        co_all(e0, g0, t),
        0 <= i <= j <= t.len(),
    ensures
        nsent(t.take(i)) <= nsent(t.take(j)),
        co_gen(g0, t.take(i)) <= co_gen(g0, t.take(j)),
        subs(t.take(i)).len() <= subs(t.take(j)).len(),
        subs(t.take(j)).take(subs(t.take(i)).len() as int) == subs(t.take(i)),
    decreases j - i,
{
    if i == j {
        assert(subs(t.take(j)).take(subs(t.take(i)).len() as int) =~= subs(t.take(i)));
    } else {
        lemma_mono(e0, g0, t, i, j - 1);
        lemma_take_step(t, j - 1);
        lemma_co_push(g0, t.take(j - 1), t[j - 1]);
        assert(co_ok(e0, g0, t.take(j - 1), t[j - 1]));
        let a = subs(t.take(i));
        let b = subs(t.take(j - 1));
        let c = subs(t.take(j));
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
    }
}

/// A rotation seals every epoch sent before it into an older generation,
/// and every epoch sent after it goes past its boundary into its
/// generation or a later one.
pub proof fn lemma_sealed(e0: u64, g0: u64, t: Seq<CoFact>, i: int, j: int)
    requires
        co_all(e0, g0, t),
        0 <= i < t.len(),
        0 <= j < t.len(),
        t[i] is Rotate,
        t[j] is Sent,
    ensures
        j < i ==> t[j]->Sent_0 <= t[i]->Rotate_1 && t[j]->Sent_1 < t[i]->Rotate_0,
        i < j ==> t[i]->Rotate_1 < t[j]->Sent_0 && t[i]->Rotate_0 <= t[j]->Sent_1,
{
    assert(co_ok(e0, g0, t.take(i), t[i]));
    assert(co_ok(e0, g0, t.take(j), t[j]));
    lemma_take_step(t, i);
    lemma_take_step(t, j);
    lemma_co_push(g0, t.take(i), t[i]);
    lemma_co_push(g0, t.take(j), t[j]);
    if j < i {
        lemma_mono(e0, g0, t, j + 1, i);
    }
    if i < j {
        lemma_mono(e0, g0, t, i + 1, j);
    }
}

/// Epochs are sent in increasing order, to non-decreasing generations.
pub proof fn lemma_sent_order(e0: u64, g0: u64, t: Seq<CoFact>, j: int, k: int)
    requires
        co_all(e0, g0, t),
        0 <= j < k < t.len(),
        t[j] is Sent,
        t[k] is Sent,
    ensures
        t[j]->Sent_0 < t[k]->Sent_0,
        t[j]->Sent_1 <= t[k]->Sent_1,
{
    assert(co_ok(e0, g0, t.take(j), t[j]));
    assert(co_ok(e0, g0, t.take(k), t[k]));
    lemma_take_step(t, j);
    lemma_co_push(g0, t.take(j), t[j]);
    lemma_mono(e0, g0, t, j + 1, k);
}

proof fn lemma_co_all_prefix(e0: u64, g0: u64, t: Seq<CoFact>, k: int)
    requires
        co_all(e0, g0, t),
        0 <= k <= t.len(),
    ensures
        co_all(e0, g0, t.take(k)),
{
    let s = t.take(k);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] co_ok(e0, g0, s.take(i), s[i]) by {
        assert(s.take(i) =~= t.take(i));
        assert(co_ok(e0, g0, t.take(i), t[i]));
    }
}

/// Every epoch up to the newest sent one was sent.
pub proof fn lemma_all_sent(e0: u64, g0: u64, t: Seq<CoFact>, e: int)
    requires
        co_all(e0, g0, t),
        e0 < e <= e0 + nsent(t),
    ensures
        was_sent(t, e),
    decreases t.len(),
{
    let n = t.len() - 1;
    let s = t.drop_last();
    assert(s =~= t.take(n));
    lemma_take_step(t, n);
    assert(t.take(n + 1) =~= t);
    lemma_co_push(g0, s, t[n]);
    assert(co_ok(e0, g0, t.take(n), t[n]));
    lemma_co_all_prefix(e0, g0, t, n);
    if t[n] is Sent && t[n]->Sent_0 == e {
        assert(t[n] is Sent && t[n]->Sent_0 == e);
    } else {
        lemma_all_sent(e0, g0, s, e);
        let j = choose|j: int| 0 <= j < s.len() && #[trigger] s[j] is Sent && s[j]->Sent_0 == e;
        assert(t[j] == s[j]);
    }
}

/// A sent payload is the one submitted for its epoch.
pub proof fn lemma_sent_payload(e0: u64, g0: u64, t: Seq<CoFact>, j: int)
    requires
        co_all(e0, g0, t),
        0 <= j < t.len(),
        t[j] is Sent,
    ensures
        e0 < t[j]->Sent_0 <= e0 + subs(t).len(),
        t[j]->Sent_2 == subs(t)[t[j]->Sent_0 - e0 - 1],
{
    assert(co_ok(e0, g0, t.take(j), t[j]));
    lemma_mono(e0, g0, t, j, t.len() as int);
    assert(t.take(t.len() as int) =~= t);
    let a = subs(t.take(j));
    let ns = nsent(t.take(j));
    assert(subs(t).take(a.len() as int)[ns as int] == subs(t)[ns as int]);
}

/// An epoch is sent to the start generation or a later one.
pub proof fn lemma_sent_gen(e0: u64, g0: u64, t: Seq<CoFact>, j: int)
    requires
        co_all(e0, g0, t),
        0 <= j < t.len(),
        t[j] is Sent,
    ensures
        g0 <= t[j]->Sent_1,
{
    assert(co_ok(e0, g0, t.take(j), t[j]));
    lemma_mono(e0, g0, t, 0, j);
    assert(t.take(0) =~= Seq::<CoFact>::empty());
}

/// A rotation goes past the start generation, at a boundary between `e0`
/// and the newest epoch submitted.
pub proof fn lemma_rot_bounds(e0: u64, g0: u64, t: Seq<CoFact>, i: int)
    requires
        co_all(e0, g0, t),
        0 <= i < t.len(),
        t[i] is Rotate,
    ensures
        g0 < t[i]->Rotate_0,
        e0 <= t[i]->Rotate_1 <= e0 + subs(t).len(),
{
    assert(co_ok(e0, g0, t.take(i), t[i]));
    lemma_mono(e0, g0, t, 0, i);
    assert(t.take(0) =~= Seq::<CoFact>::empty());
    lemma_mono(e0, g0, t, i, t.len() as int);
    assert(t.take(t.len() as int) =~= t);
    lemma_co_all_prefix(e0, g0, t, i);
    lemma_co_frs(e0, g0, t.take(i));
}

/// The `i`-th epoch sent is `e0 + i + 1`, with the `i`-th payload
/// submitted.
pub proof fn lemma_co_frs(e0: u64, g0: u64, t: Seq<CoFact>)
    requires
        co_all(e0, g0, t),
    ensures
        co_frs(t).len() == nsent(t),
        nsent(t) <= subs(t).len(),
        forall|i: int|
            0 <= i < co_frs(t).len() ==> #[trigger] co_frs(t)[i].0 == e0 + i + 1 && co_frs(t)[i].2 == subs(t)[i],
    decreases t.len(),
{
    if t.len() > 0 {
        let n = t.len() - 1;
        let s = t.drop_last();
        assert(s =~= t.take(n));
        assert(s.push(t[n]) =~= t);
        lemma_co_all_prefix(e0, g0, t, n);
        lemma_co_frs(e0, g0, s);
        lemma_co_push(g0, s, t[n]);
        assert(co_ok(e0, g0, t.take(n), t[n]));
        assert forall|i: int| 0 <= i < co_frs(t).len() implies #[trigger] co_frs(t)[i].0 == e0 + i + 1
            && co_frs(t)[i].2 == subs(t)[i] by {
            if i < co_frs(s).len() {
                assert(co_frs(t)[i] == co_frs(s)[i]);
                assert(subs(t)[i] == subs(s)[i]);
            }
        }
    }
}

/// THE COMMITTER THEOREM: the properties of `co_props` follow from
/// `co_all`, which the committer keeps as its invariant.
pub proof fn lemma_seals(e0: u64, g0: u64, t: Seq<CoFact>)
    requires
        co_all(e0, g0, t),
    ensures
        co_props(e0, g0, t),
{
    assert forall|i: int, j: int|
        #![trigger t[i], t[j]]
        0 <= i < t.len() && 0 <= j < t.len() && t[i] is Rotate && t[j] is Sent implies {
        &&& j < i ==> t[j]->Sent_0 <= t[i]->Rotate_1 && t[j]->Sent_1 < t[i]->Rotate_0
        &&& i < j ==> t[i]->Rotate_1 < t[j]->Sent_0 && t[i]->Rotate_0 <= t[j]->Sent_1
    } by {
        lemma_sealed(e0, g0, t, i, j);
    }
    assert forall|j: int, k: int|
        #![trigger t[j], t[k]]
        0 <= j < k < t.len() && t[j] is Sent && t[k] is Sent implies t[j]->Sent_0 < t[k]->Sent_0
        && t[j]->Sent_1 <= t[k]->Sent_1 by {
        lemma_sent_order(e0, g0, t, j, k);
    }
    assert forall|e: int| e0 < e <= e0 + nsent(t) implies #[trigger] was_sent(t, e) by {
        lemma_all_sent(e0, g0, t, e);
    }
    assert forall|j: int| 0 <= j < t.len() && #[trigger] t[j] is Sent implies {
        &&& e0 < t[j]->Sent_0 <= e0 + subs(t).len()
        &&& t[j]->Sent_2 == subs(t)[t[j]->Sent_0 - e0 - 1]
    } by {
        lemma_sent_payload(e0, g0, t, j);
    }
}

// ------------------------------------------------------------- machine

/// The committer: numbers epochs, queues their payloads for the log
/// writer, and holds them back at a checkpoint boundary until the log
/// has rotated.
// The ghost fields are erased (never read) in plain rustc builds.
#[allow(dead_code)]
pub struct Committer {
    /// Newest epoch submitted.
    sub: u64,
    /// Newest epoch sent.
    sent: u64,
    gen: u64,
    /// The open seal's boundary.
    seal: Option<u64>,
    /// Payloads submitted, not yet sent, oldest first.
    queue: VecDeque<Vec<u8>>,
    trace: Ghost<Seq<CoFact>>,
    e0: Ghost<u64>,
    g0: Ghost<u64>,
}

impl Committer {
    pub closed spec fn trace(&self) -> Seq<CoFact> {
        self.trace@
    }

    pub closed spec fn e0(&self) -> u64 {
        self.e0@
    }

    pub closed spec fn g0(&self) -> u64 {
        self.g0@
    }

    pub closed spec fn inv(&self) -> bool {
        let t = self.trace@;
        let s = subs(t);
        let ns = nsent(t);
        &&& co_all(self.e0@, self.g0@, t)
        &&& self.sub == self.e0@ + s.len()
        &&& self.sent == self.e0@ + ns
        &&& ns <= s.len()
        &&& self.gen == co_gen(self.g0@, t)
        &&& self.seal == sealed(t)
        &&& self.queue@.len() == s.len() - ns
        &&& forall|i: int| 0 <= i < self.queue@.len() ==> #[trigger] self.queue@[i]@ == s[ns + i]
        &&& match self.seal {
            Some(b) => self.sent <= b <= self.sub,
            None => true,
        }
    }

    /// The committer's safety properties hold for everything it has done.
    pub proof fn lemma_safe(&self)
        requires
            self.inv(),
        ensures
            co_all(self.e0(), self.g0(), self.trace()),
            co_props(self.e0(), self.g0(), self.trace()),
    {
        lemma_seals(self.e0@, self.g0@, self.trace@);
    }

    /// Start after epoch `epoch`, on log generation `gen`.
    pub fn new(epoch: u64, gen: u64) -> (c: Self)
        ensures
            c.inv(),
            c.trace() == Seq::<CoFact>::empty(),
            c.e0() == epoch,
            c.g0() == gen,
    {
        Committer {
            sub: epoch,
            sent: epoch,
            gen,
            seal: None,
            queue: VecDeque::new(),
            trace: Ghost(Seq::empty()),
            e0: Ghost(epoch),
            g0: Ghost(gen),
        }
    }

    /// Newest epoch submitted.
    pub fn submitted(&self) -> (e: u64)
        ensures
            self.inv() ==> e == self.e0() + subs(self.trace()).len(),
    {
        self.sub
    }

    /// Newest epoch sent.
    pub fn sent(&self) -> (e: u64)
        ensures
            self.inv() ==> e == self.e0() + nsent(self.trace()),
    {
        self.sent
    }

    /// The current log generation.
    pub fn gen(&self) -> (g: u64)
        ensures
            self.inv() ==> g == co_gen(self.g0(), self.trace()),
    {
        self.gen
    }

    /// The open seal's boundary.
    pub fn boundary(&self) -> (b: Option<u64>)
        ensures
            self.inv() ==> b == sealed(self.trace()),
    {
        self.seal
    }

    /// Payloads waiting to be sent.
    pub fn queued(&self) -> (n: usize)
        ensures
            self.inv() ==> n == subs(self.trace()).len() - nsent(self.trace()),
    {
        self.queue.len()
    }

    /// Submit the payload of epoch `e`, which must be the next epoch
    /// (otherwise nothing happens and the result is false).
    pub fn submit(&mut self, e: u64, payload: Vec<u8>) -> (ok: bool)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).e0() == old(self).e0(),
            final(self).g0() == old(self).g0(),
            ok ==> final(self).trace() == old(self).trace().push(CoFact::Submit(e, payload@)),
            ok ==> e == old(self).e0() + subs(old(self).trace()).len() + 1,
            !ok ==> final(self).trace() == old(self).trace(),
    {
        if self.sub == u64::MAX || e != self.sub + 1 {
            return false;
        }
        let ghost t = self.trace@;
        let ghost x = CoFact::Submit(e, payload@);
        let ghost q0 = self.queue@;
        proof {
            lemma_co_push(self.g0@, t, x);
            lemma_co_all_push(self.e0@, self.g0@, t, x);
        }
        self.queue.push_back(payload);
        self.sub = e;
        self.trace = Ghost(t.push(x));
        proof {
            let s = subs(self.trace@);
            let ns = nsent(self.trace@);
            assert forall|i: int| 0 <= i < self.queue@.len() implies #[trigger] self.queue@[i]@ == s[ns + i] by {
                if i < q0.len() {
                    assert(self.queue@[i] == q0[i]);
                }
            }
        }
        true
    }

    /// Seal the queue at the newest submitted epoch, for a checkpoint.
    /// Returns the boundary, or `None` if a seal is already open.
    pub fn seal(&mut self) -> (b: Option<u64>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).e0() == old(self).e0(),
            final(self).g0() == old(self).g0(),
            b is Some ==> final(self).trace() == old(self).trace().push(CoFact::Seal(b->Some_0)),
            b is None ==> final(self).trace() == old(self).trace(),
    {
        if self.seal.is_some() {
            return None;
        }
        let b = self.sub;
        let ghost t = self.trace@;
        let ghost x = CoFact::Seal(b);
        proof {
            lemma_co_push(self.g0@, t, x);
            lemma_co_all_push(self.e0@, self.g0@, t, x);
        }
        self.trace = Ghost(t.push(x));
        self.seal = Some(b);
        Some(b)
    }

    /// The next epoch may be sent: one is queued and no open seal holds it
    /// back.
    pub fn can_send(&self) -> (b: bool)
        ensures
            self.inv() ==> b == (nsent(self.trace()) < subs(self.trace()).len() && match sealed(self.trace()) {
                Some(bd) => self.e0() + nsent(self.trace()) < bd,
                None => true,
            }),
    {
        let room = match self.seal {
            Some(b) => self.sent < b,
            None => true,
        };
        room && self.sent < self.sub
    }

    /// Hand the next epoch and its payload to the log writer, if it may be
    /// sent.
    pub fn send(&mut self) -> (r: Option<(u64, Vec<u8>)>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).e0() == old(self).e0(),
            final(self).g0() == old(self).g0(),
            r is None ==> final(self).trace() == old(self).trace(),
            r is Some ==> {
                let (e, p) = r->Some_0;
                &&& final(self).trace() == old(self).trace().push(
                    CoFact::Sent(e, co_gen(old(self).g0(), old(self).trace()), p@),
                )
                &&& e == old(self).e0() + nsent(old(self).trace()) + 1
            },
    {
        let room = match self.seal {
            Some(b) => self.sent < b,
            None => true,
        };
        if !room || self.sent >= self.sub {
            return None;
        }
        let ghost t = self.trace@;
        let ghost q0 = self.queue@;
        let p = match self.queue.pop_front() {
            Some(p) => p,
            None => {
                return None;
            },
        };
        let e = self.sent + 1;
        let ghost x = CoFact::Sent(e, self.gen, p@);
        proof {
            assert(q0[0]@ == subs(t)[nsent(t) as int]);
            lemma_co_push(self.g0@, t, x);
            lemma_co_all_push(self.e0@, self.g0@, t, x);
        }
        self.sent = e;
        self.trace = Ghost(t.push(x));
        proof {
            let s = subs(self.trace@);
            let ns = nsent(self.trace@);
            assert forall|i: int| 0 <= i < self.queue@.len() implies #[trigger] self.queue@[i]@ == s[ns + i] by {
                assert(self.queue@[i] == q0[i + 1]);
                assert(q0[i + 1]@ == subs(t)[nsent(t) + (i + 1)]);
            }
        }
        Some((e, p))
    }

    /// The log may rotate: a seal is open and every epoch up to its
    /// boundary has been sent.
    pub fn can_rotate(&self) -> (b: bool)
        ensures
            self.inv() ==> b == (sealed(self.trace()) == Some((self.e0() + nsent(self.trace())) as u64)),
    {
        match self.seal {
            Some(b) => b == self.sent,
            None => false,
        }
    }

    /// The log rotated to generation `g`. Returns the sealed boundary, or
    /// `None` (no effect) if the rotation is not allowed (`can_rotate`) or
    /// `g` is not the next generation.
    pub fn rotate(&mut self, g: u64) -> (b: Option<u64>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).e0() == old(self).e0(),
            final(self).g0() == old(self).g0(),
            b is None ==> final(self).trace() == old(self).trace(),
            b is Some ==> final(self).trace() == old(self).trace().push(CoFact::Rotate(g, b->Some_0)),
    {
        let b = match self.seal {
            Some(b) => b,
            None => {
                return None;
            },
        };
        if b != self.sent || self.gen == u64::MAX || g != self.gen + 1 {
            return None;
        }
        let ghost t = self.trace@;
        let ghost x = CoFact::Rotate(g, b);
        proof {
            lemma_co_push(self.g0@, t, x);
            lemma_co_all_push(self.e0@, self.g0@, t, x);
        }
        self.trace = Ghost(t.push(x));
        self.gen = g;
        self.seal = None;
        Some(b)
    }
}

} // verus!
