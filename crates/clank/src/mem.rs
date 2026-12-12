//! Memory budgets: nested byte limits for queries, transactions and the
//! database.
//!
//! A [`Budget`] counts bytes against its own limit and, through its parent,
//! against every enclosing limit (a level without a limit is not counted). A statement's budget is a child of its
//! transaction's, which is a child of the database's. A charge succeeds only
//! if it fits under every limit on the path to the root; otherwise nothing
//! stays charged anywhere and the allocation fails.
//!
//! The verified kernels fill their output vectors through a
//! [`Metered`] allocator (`clank_spec::mem`) that charges a budget. A
//! statement over its limit therefore stops with `Error::OutOfMemory`; its
//! vectors are dropped, the charges go back, and the database stays usable.
use crate::error::{Error, Result};
use clank_spec::{Meter, Metered};
use std::alloc::Allocator;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

/// Byte limits. `usize::MAX` (the default) means no limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemLimits {
    /// All statements of all connections together.
    pub database: usize,
    /// All statements of one transaction together.
    pub transaction: usize,
    /// One statement.
    pub query: usize,
}

impl Default for MemLimits {
    fn default() -> Self {
        MemLimits { database: usize::MAX, transaction: usize::MAX, query: usize::MAX }
    }
}

/// A byte counter with a limit, inside an optional parent budget.
#[derive(Debug)]
pub struct Budget {
    limit: usize,
    used: AtomicUsize,
    parent: Option<Arc<Budget>>,
}

impl Budget {
    /// A budget with `limit` inside `parent`, the nearest enclosing budget
    /// that is counted (none: no enclosing limit).
    pub fn new(limit: usize, parent: Option<Arc<Budget>>) -> Budget {
        Budget { limit, used: AtomicUsize::new(0), parent }
    }

    /// The budget to count a level with `limit` inside `parent` against: a
    /// new budget if `limit` is finite, else `parent` itself. A level
    /// without a limit is not counted, so without limits (the default)
    /// statements share no counter and nothing is allocated per
    /// transaction.
    pub fn nest(parent: Option<&Arc<Budget>>, limit: usize) -> Option<Arc<Budget>> {
        if limit < usize::MAX {
            Some(Arc::new(Budget::new(limit, parent.cloned())))
        } else {
            parent.cloned()
        }
    }

    /// A final result can use the caller's allocator directly only when
    /// no statement, transaction or database limit applies.
    pub(crate) fn unlimited(&self) -> bool {
        self.limit == usize::MAX && self.parent.is_none()
    }

    /// A deterministic upper bound for planning, independent of concurrent
    /// activity. The allocator still checks actual usage at every level.
    pub(crate) fn ceiling(&self) -> usize {
        self.parent.as_ref().map_or(self.limit, |p| self.limit.min(p.ceiling()))
    }

    /// Bytes charged now.
    pub fn used(&self) -> usize {
        self.used.load(Ordering::Relaxed)
    }

    /// The allocator that charges this budget.
    pub fn alloc(&self) -> Metered<'_> {
        Metered(self)
    }

    /// Charge `bytes` until the returned guard drops. For memory that a
    /// library allocates on its own (sort scratch space).
    pub fn hold(&self, bytes: usize) -> Result<Hold<'_>> {
        if self.try_charge(bytes) {
            Ok(Hold { budget: self, bytes })
        } else {
            Err(Error::OutOfMemory)
        }
    }
}

impl Meter for Budget {
    fn try_charge(&self, bytes: usize) -> bool {
        let fits = self
            .used
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |u| u.checked_add(bytes).filter(|&n| n <= self.limit))
            .is_ok();
        if !fits {
            return false;
        }
        match &self.parent {
            Some(p) if !p.try_charge(bytes) => {
                self.used.fetch_sub(bytes, Ordering::Relaxed);
                false
            },
            _ => true,
        }
    }

    fn release(&self, bytes: usize) {
        self.used.fetch_sub(bytes, Ordering::Relaxed);
        if let Some(p) = &self.parent {
            p.release(bytes);
        }
    }
}

impl Drop for Budget {
    fn drop(&mut self) {
        // A block that was never freed (a leaked vector) is still charged
        // here: return it to the parents so their counts stay exact.
        let rest = *self.used.get_mut();
        if let (Some(p), true) = (&self.parent, rest > 0) {
            p.release(rest);
        }
    }
}

/// Bytes held from a budget until this guard drops.
pub struct Hold<'a> {
    budget: &'a Budget,
    bytes: usize,
}

impl Drop for Hold<'_> {
    fn drop(&mut self) {
        self.budget.release(self.bytes);
    }
}

/// Append `x`; `Error::OutOfMemory` (and `v` unchanged) if `v` cannot grow.
pub fn push<T, A: Allocator>(v: &mut Vec<T, A>, x: T) -> Result<()> {
    clank_spec::try_push(v, x).map_err(|_| Error::OutOfMemory)
}

/// Reserve room for `n` more elements of `v`.
pub fn reserve<T, A: Allocator>(v: &mut Vec<T, A>, n: usize) -> Result<()> {
    v.try_reserve_exact(n).map_err(|_| Error::OutOfMemory)
}
