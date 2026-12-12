//! A delivery cursor over successful filter matches. Evaluation can
//! continue after the final output row to observe a later projection
//! fault. Empty windows advance neither offset nor quota.
use crate::expr::EvalError;
#[cfg(verus_keep_ghost)]
use crate::select::limit_view;
use vstd::prelude::*;

verus! {

pub struct Delivery {
    evaluate: Option<u64>,
    skip: u64,
    emit: Option<u64>,
}

/// A contiguous slice of one successful window. Only successful
/// acknowledgment returns a continuation.
pub struct Window {
    start: usize,
    len: usize,
    next: Delivery,
}

pub type Bounds = (Option<nat>, nat, Option<nat>);

impl View for Delivery {
    type V = Bounds;
    closed spec fn view(&self) -> Bounds {
        (limit_view(self.evaluate), self.skip as nat, limit_view(self.emit))
    }
}

pub open spec fn cap(n: nat, limit: Option<nat>) -> nat {
    match limit {
        Some(m) if m < n => m,
        _ => n,
    }
}

pub open spec fn left(limit: Option<nat>, n: nat) -> Option<nat> {
    match limit {
        Some(m) => Some(if m > n { (m - n) as nat } else { 0nat }),
        None => None,
    }
}

/// Membership in the requested slice of the input match stream.
pub open spec fn visible(b: Bounds, i: nat) -> bool {
    &&& b.0 matches Some(stop) ==> i < stop
    &&& i >= b.1
    &&& b.2 matches Some(limit) ==> i < b.1 + limit
}

pub open spec fn skipped(b: Bounds, n: nat) -> nat {
    cap(cap(n, b.0), Some(b.1))
}

pub open spec fn emitted(b: Bounds, n: nat) -> nat {
    cap((cap(n, b.0) - skipped(b, n)) as nat, b.2)
}

pub open spec fn advance(b: Bounds, n: nat) -> Bounds {
    (left(b.0, n), (b.1 - skipped(b, n)) as nat, left(b.2, emitted(b, n)))
}

/// For every split, the second window sees exactly the corresponding
/// suffix and leaves the same state as one combined window.
proof fn split(b: Bounds, n: nat, k: nat)
    ensures
        visible(advance(b, n), k) == visible(b, n + k),
        advance(advance(b, n), k) == advance(b, n + k),
        emitted(b, n) + emitted(advance(b, n), k) == emitted(b, n + k),
{
    match b.0 { Some(_) => {}, None => {} }
    match b.2 { Some(_) => {}, None => {} }
}

#[inline]
fn consume(n: usize, limit: Option<u64>) -> (r: (usize, Option<u64>))
    ensures
        r.0 <= n,
        r.0 == cap(n as nat, limit_view(limit)),
        limit_view(r.1) == left(limit_view(limit), n as nat),
{
    match limit {
        Some(m) if m < n as u64 => (m as usize, Some(0)),
        Some(m) => (n, Some(m - n as u64)),
        None => (n, None),
    }
}

impl View for Window {
    type V = (usize, usize, Bounds);
    closed spec fn view(&self) -> Self::V {
        (self.start, self.len, self.next@)
    }
}

pub open spec fn window_ok(b: Bounds, n: nat, w: Window) -> bool {
    &&& w@.0 + w@.1 <= n
    &&& w@.0 == skipped(b, n)
    &&& w@.1 == emitted(b, n)
    &&& w@.2 == advance(b, n)
    &&& forall|i: nat| i < n ==> (#[trigger] visible(b, i) <==> w@.0 <= i < w@.0 + w@.1)
    &&& forall|k: nat| #[trigger] visible(w@.2, k) == visible(b, n + k)
    &&& forall|k: nat| #[trigger] advance(w@.2, k) == advance(b, n + k)
    &&& forall|k: nat| w@.1 + #[trigger] emitted(w@.2, k) == emitted(b, n + k)
}

impl Delivery {
    #[inline]
    pub fn new(evaluate: Option<u64>, skip: u64, emit: Option<u64>) -> (d: Self)
        ensures d@ == (limit_view(evaluate), skip as nat, limit_view(emit)),
    {
        Delivery { evaluate, skip, emit }
    }

    #[inline]
    pub fn stop(&self) -> (r: Option<u64>)
        ensures limit_view(r) == self@.0,
    {
        self.evaluate
    }

    #[inline]
    pub fn window(self, n: usize) -> (w: Window)
        ensures window_ok(self@, n as nat, w),
    {
        let (evaluated, evaluate) = consume(n, self.evaluate);
        let (start, _) = consume(evaluated, Some(self.skip));
        let skip = self.skip - start as u64;
        let (len, emit) = consume(evaluated - start, self.emit);
        let next = Delivery { evaluate, skip, emit };
        proof {
            let b = self@;
            assert(next@ == advance(b, n as nat));
            assert forall|i: nat| i < n implies (#[trigger] visible(b, i) <==> start <= i < start + len) by {}
            assert forall|k: nat| #[trigger] visible(next@, k) == visible(b, n as nat + k) by {
                split(b, n as nat, k);
            }
            assert forall|k: nat| #[trigger] advance(next@, k) == advance(b, n as nat + k) by {
                split(b, n as nat, k);
            }
            assert forall|k: nat| len + #[trigger] emitted(next@, k) == emitted(b, n as nat + k) by {
                split(b, n as nat, k);
            }
        }
        Window { start, len, next }
    }

    /// The borrowed path finishes evaluating one whole row before
    /// deciding whether an output callback is due.
    #[inline]
    pub fn projected(self, result: Result<(), EvalError>) -> (r: Result<Window, EvalError>)
        ensures
            result is Ok ==> (r matches Ok(w) && window_ok(self@, 1, w)),
            result matches Err(e) ==> r == Err::<Window, EvalError>(e),
    {
        match result {
            Ok(()) => Ok(self.window(1)),
            Err(e) => Err(e),
        }
    }
}

impl Window {
    #[inline]
    pub fn slice(&self) -> (r: (usize, usize))
        ensures r == (self@.0, self@.1),
    {
        (self.start, self.len)
    }

    #[inline]
    pub fn finish<E>(self, result: Result<(), E>) -> (r: Result<Delivery, E>)
        ensures
            result is Ok ==> (r matches Ok(d) && d@ == self@.2),
            result matches Err(e) ==> r == Err::<Delivery, E>(e),
    {
        match result {
            Ok(()) => Ok(self.next),
            Err(e) => Err(e),
        }
    }
}

}

#[cfg(test)]
mod tests;
