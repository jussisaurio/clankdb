//! Memory budgets: fallible growth for the collections a query fills.
//!
//! Verified kernels are generic over the allocator `A` of the vectors they
//! fill. They grow a vector only through [`try_push`] (and [`try_filled`],
//! which uses it), so an allocation that the allocator refuses becomes an
//! `Err` instead of a process abort. `Vec::push` on its own aborts when its
//! allocation fails; after a successful `try_reserve(1)` it has spare
//! capacity and does not allocate (documented `Vec` behavior).
//!
//! [`Metered`] is the allocator the engine passes: it charges every block to
//! a [`Meter`] (the engine's nested query / transaction / database budgets)
//! before it asks the global allocator, and refunds it on free.
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::ptr::NonNull;
use vstd::prelude::*;

verus! {

/// An allocation was refused: the memory budget is exhausted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfMemory;

/// Append `x`, reserving space first. On `Err` the vector is unchanged.
pub fn try_push<T, A: Allocator>(v: &mut Vec<T, A>, x: T) -> (r: Result<(), OutOfMemory>)
    ensures
        r is Ok ==> final(v)@ == old(v)@.push(x),
        r is Err ==> final(v)@ == old(v)@,
{
    match v.try_reserve(1) {
        Ok(()) => {
            v.push(x);
            Ok(())
        },
        Err(_) => Err(OutOfMemory),
    }
}

/// `n` copies of `x`, allocated exactly.
pub fn try_filled<T: Copy, A: Allocator>(n: usize, x: T, alloc: A) -> (r: Result<
    Vec<T, A>,
    OutOfMemory,
>)
    ensures
        r matches Ok(v) ==> v@ == Seq::new(n as nat, |_i: int| x),
{
    let mut v: Vec<T, A> = Vec::new_in(alloc);
    if v.try_reserve_exact(n).is_err() {
        return Err(OutOfMemory);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            v@ == Seq::new(i as nat, |_i: int| x),
        decreases n - i,
    {
        if try_push(&mut v, x).is_err() {
            return Err(OutOfMemory);
        }
        i += 1;
        assert(v@ =~= Seq::new(i as nat, |_i: int| x));
    }
    Ok(v)
}

/// Counts bytes against a limit. The engine's budgets implement it.
pub trait Meter: Sync {
    /// Take `bytes` from the budget; `false` (and nothing taken) if that
    /// would exceed a limit.
    fn try_charge(&self, bytes: usize) -> bool;

    /// Return `bytes` taken earlier.
    fn release(&self, bytes: usize);
}

} // verus!

/// An allocator that draws every block from a [`Meter`] and fails when the
/// meter refuses. Blocks come from the global allocator.
#[derive(Clone, Copy)]
pub struct Metered<'a>(pub &'a dyn Meter);

// SAFETY: every block is allocated and freed by `Global` with the caller's
// layout, so the guarantees are `Global`'s. The meter only counts bytes.
unsafe impl Allocator for Metered<'_> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if !self.0.try_charge(layout.size()) {
            return Err(AllocError);
        }
        let r = Global.allocate(layout);
        if r.is_err() {
            self.0.release(layout.size());
        }
        r
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller guarantees `ptr` is a block of this allocator
        // with `layout`; this allocator's blocks are `Global`'s.
        Global.deallocate(ptr, layout);
        self.0.release(layout.size());
    }
}
