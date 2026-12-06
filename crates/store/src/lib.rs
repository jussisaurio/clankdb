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
// Verified code is written in the Rust subset Verus accepts, in the shape its
// proofs follow. Clippy's style rewrites (`matches!`, `if let` chains,
// `RangeInclusive::contains`, `is_multiple_of`, slices for `&Vec` in
// spec-facing signatures, ...) are often unsupported there, so they are off.
#![allow(
    clippy::single_match,
    clippy::collapsible_match,
    clippy::ptr_arg,
    clippy::len_zero,
    clippy::len_without_is_empty,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::manual_is_multiple_of,
    clippy::implicit_saturating_sub,
    clippy::vec_init_then_push,
    clippy::explicit_auto_deref,
    clippy::match_like_matches_macro,
    clippy::needless_range_loop
)]
// Imports used only by ghost code look unused to plain rustc.
#![allow(unused_imports)]
pub mod leaf;
mod lemmas;
pub mod tree;

pub use leaf::*;
pub use tree::*;
