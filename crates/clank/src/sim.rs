//! Counters of the deterministic simulator ([`crate::Options::sim`]).
//!
//! In the simulator, the commit pipeline counts each branch that the
//! simulation test must reach: each failure branch of `commit.rs`, the
//! failure exit of each blocking call in `checks/waits.txt`, each lane
//! panic, and batches of two or more transactions. The page cache and
//! recovery count each corrupt read they detect, by the kind of file
//! (`FileKind::corrupt_counter`). The test reads the counts to show that its
//! seeds reach every one of them. A database opened without
//! [`crate::Options::sim`] counts nothing.
//!
//! A simulated database runs on the thread that uses it, so the counts are
//! per thread.
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

thread_local! {
    static COUNTS: RefCell<BTreeMap<&'static str, u64>> = const { RefCell::new(BTreeMap::new()) };
    static LANE: Cell<Option<&'static str>> = const { Cell::new(None) };
}

/// Count one occurrence of `name` on this thread.
pub(crate) fn count(name: &'static str) {
    COUNTS.with_borrow_mut(|m| {
        let n = m.entry(name).or_insert(0);
        *n = n.saturating_add(1);
    });
}

/// The counts on this thread since the last call. Resets them.
pub fn take_counts() -> BTreeMap<&'static str, u64> {
    COUNTS.with_borrow_mut(std::mem::take)
}

/// The count of `name` on this thread since the last [`take_counts`].
pub fn counted(name: &str) -> u64 {
    COUNTS.with_borrow(|m| m.get(name).copied().unwrap_or(0))
}

/// The lane that the simulator steps on this thread now, by the name its
/// thread has in the threaded driver (`clank-commit`, `clank-log` or
/// `clank-ckpt`). A test's `Vfs` uses it to fail inside one lane.
pub fn lane() -> Option<&'static str> {
    LANE.get()
}

pub(crate) fn set_lane(lane: Option<&'static str>) {
    LANE.set(lane);
}
