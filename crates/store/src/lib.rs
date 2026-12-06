//! Storage: immutable columnar (PAX) leaf blocks and a persistent
//! copy-on-write B+tree over them.
//!
//! Contract summary (everything else in the engine relies on exactly this):
//! * `Leaf::entries()` — the rows of a leaf, strictly key-sorted;
//!   `Leaf::column(c)` exposes the raw column vector whose `val(i)` is row
//!   `i`, column `c`.
//! * `Tree::entries()` — the table, strictly key-sorted;
//!   `Tree::apply(ops)` has meaning `apply_ops` (see `clank_spec::entries`);
//!   `Tree::scan(lo, hi)` returns leaf slices whose concatenation is exactly
//!   `entries_in_range`.
// Imports used only by ghost code look unused to plain rustc.
#![allow(unused_imports)]
pub mod leaf;
pub mod tree;
mod lemmas;

pub use leaf::*;
pub use tree::*;
