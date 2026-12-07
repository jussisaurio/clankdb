//! Deterministic epoch-batched optimistic concurrency control.
//!
//! * `validate`: the commit decision procedure (exact spec `decisions`).
//! * `coalesce`: merging write batches (right wins), and its agreement with
//!   sequential application under `apply_ops`.
//! * `runs`: a transaction's pending writes as a log of sorted runs, folded
//!   into one batch at commit (`lemma_apply_runs`).
//! * `theory`: the serializability theorem — committing a validated batch
//!   whose transactions each computed their writes from their own snapshot
//!   yields exactly the state of running the committed transactions serially,
//!   in batch order, on the latest state.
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
pub mod coalesce;
pub mod runs;
pub mod theory;
pub mod validate;

pub use coalesce::*;
pub use runs::*;
pub use theory::*;
pub use validate::*;
