//! Verified query kernels.
//!
//! * `expr`: SQL scalar expressions — the spec `eval` IS the semantics
//!   (three-valued logic, short-circuit AND/OR, checked arithmetic, strict
//!   typing), and `eval_row` is proven to compute it.
//! * `select`: filter + project + limit over leaf slices, proven equal to a
//!   left-to-right fold over the scanned rows.
//! * `keyrange`: sound key-range extraction from predicates, and the theorem
//!   that restricting a scan to the extracted range preserves the result.
//! * `join`: hash equi-join, DISTINCT and the static totality check used for
//!   predicate pushdown (contracts stated; verification in progress).
pub mod expr;
pub mod join;
pub mod keyrange;
pub mod select;

pub use expr::*;
pub use join::*;
pub use keyrange::*;
pub use select::*;

#[cfg(test)]
mod tests;
