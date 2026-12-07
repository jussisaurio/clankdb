//! Storage: the verified `Storage` interface, immutable columnar (PAX) leaf
//! blocks, and the paged tree (a persistent copy-on-write B+tree whose leaves
//! live in a page store).
//!
//! Contract summary (everything else in the engine relies on exactly this):
//! * `Leaf::entries()` — the rows of a leaf, strictly key-sorted;
//!   `Leaf::column(c)` exposes the raw column vector whose `val(i)` is row
//!   `i`, column `c`.
//! * `Storage::entries()` — the table, strictly key-sorted;
//!   `Storage::apply(ops)` has meaning `apply_ops` (see
//!   `clank_spec::entries`); `Storage::scan(lo, hi, alloc)` returns leaf slices
//!   whose concatenation is exactly `entries_in_range`, the rows with keys
//!   in the half-open byte range `[lo, hi)`. The engine reaches tables only
//!   through this trait.
//! * `Tree<P>` implements `Storage` over a page store `P: Pages`. It trusts
//!   only that `Pages::load` returns the leaf that `Pages::store` was given.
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
pub mod keyed;
pub mod leaf;
mod lemmas;
pub mod pages;
pub mod pool;
pub mod storage;
pub mod tree;

pub use keyed::*;
pub use leaf::*;
pub use pages::*;
pub use pool::*;
pub use storage::*;
pub use tree::*;
