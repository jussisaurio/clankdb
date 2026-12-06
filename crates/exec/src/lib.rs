//! Verified query kernels.
//!
//! * `expr`: SQL scalar expressions — the spec `eval` IS the semantics
//!   (three-valued logic, short-circuit AND/OR, checked arithmetic, strict
//!   typing), and `eval_row` is proven to compute it.
//! * `select`: filter + project + limit over leaf slices, proven equal to a
//!   left-to-right fold over the scanned rows.
//! * `keyrange`: sound key-range extraction from predicates, and the theorem
//!   that restricting a scan to the extracted range preserves the result.
//! * `agg`: COUNT/SUM/MIN/MAX accumulators, proven to compute a left fold
//!   over the argument values, and the merge theorem behind morsel-parallel
//!   aggregation.
//! * `join`: hash equi-join, DISTINCT and the static totality check used for
//!   predicate pushdown (contracts stated; verification in progress).
// Verus-friendly idioms that clippy flags: an explicit `match` instead of
// `matches!`/`Option::map`, `x = x + 1`, `&Vec` parameters (their view is
// what the specs talk about).
#![allow(
    clippy::match_like_matches_macro,
    clippy::manual_map,
    clippy::assign_op_pattern,
    clippy::ptr_arg,
    clippy::collapsible_match
)]
pub mod agg;
pub mod expr;
pub mod join;
pub mod keyrange;
pub mod select;

pub use agg::*;
pub use expr::*;
pub use join::*;
pub use keyrange::*;
pub use select::*;

#[cfg(test)]
mod tests;
