//! Verified query kernels.
//!
//! * `expr`: SQL scalar expressions — the spec `eval` IS the semantics
//!   (three-valued logic, AND/OR that absorb an error when the other side
//!   decides, checked arithmetic, strict typing), and `eval_row` is proven
//!   to compute it.
//! * `refine`: the proof that `eval`, and the WHERE test `ptest`, refine
//!   the spec's `ev` and `test` on the lowered expression: a value is the
//!   spec's value, an error is one the spec allows.
//! * `select`: filter + project + limit over leaf slices, proven equal to a
//!   left-to-right fold over the scanned rows.
//! * `keyrange`: sound key-range extraction from predicates, the theorem
//!   that restricting a scan to the extracted range preserves the result,
//!   and `scan_where`, the restricted scan of a table, which needs no
//!   precondition because the table's type invariant gives `pk_consistent`.
//! * `agg`: COUNT/SUM/MIN/MAX accumulators, proven to compute a left fold
//!   over the argument values, and the merge theorem behind morsel-parallel
//!   aggregation.
//! * `scalar`: aggregation without GROUP BY: the row-level semantics, the
//!   theorem that each output is the aggregate of its argument column, and
//!   the rows and morsel bounds of a scan.
//! * `group`: aggregation with GROUP BY and DISTINCT aggregates (no GROUP BY
//!   is one group, proven equal to `scalar`), and the morsel-parallel
//!   driver, proven equal to the sequential fold, errors included.
//! * `order`: the one value order (`val_lt`), proven a strict total order,
//!   and the comparators that MIN/MAX, group output and ORDER BY use, each
//!   proven to match its order.
//! * `par`: `par_map`, the one trusted scheduling primitive (functional
//!   contract: result `i` is `f(items[i])`).
//! * `lplan`: the plan the executor runs, whose view is a spec plan, and
//!   `Planned`, a plan that only the proven rewrites of
//!   `clank_spec::rewrite` change, so it keeps the meaning of the plan as
//!   bound.
//! * `lrun`: the executor over a plan, proven to refine its meaning, and
//!   Theorem 3 (`theorem_query_results`): each outcome of a query is
//!   allowed on its snapshot.
//! * `lhash`: the hash join of a plan's hash node, on the build side the
//!   node names, proven to give the rows of the mark of the key equality
//!   over the cross product as a bag. A pair a key fails on, or whose keys
//!   are of different types, is checked one by one; the build counts them,
//!   so they cost nothing when there are none.
//! * `ljoin`: the LEFT, semi and anti join of a plan's join node, proven
//!   to give the rows of its meaning: each left row's `join_rows`, and an
//!   error when ON fails on a pair. When ON is the equality of a left key
//!   and a right key, a left row's candidates are the pairs that the hash
//!   build of the right rows finds; otherwise they are all the pairs.
//! * `lsort`: the sort of ORDER BY, a merge sort by `sort_order` proven to
//!   give a permutation of its rows sorted as the spec says.
//! * `join`: hash equi-join (proven equal to a nested-loop spec, and key
//!   extraction proven to refine the whole-ON reference join), DISTINCT, and
//!   the static totality check used for predicate pushdown (proven sound).
//! * `morsel`: morsel-parallel SELECT (the scan, WHERE and projection over
//!   materialized rows, the join probe), each proven equal to its
//!   sequential spec, errors included.
//! * `vector`: expressions over a batch of up to `BATCH` leaf rows at a
//!   time (typed lane arrays, columns read in place), proven equal to `eval`
//!   on each active lane. A batch with a failing lane or an unsupported
//!   operand returns `None` and runs per row. `select` uses it for WHERE and
//!   `group` for WHERE, the arguments, and a direct-indexed small key.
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
pub mod affine;
pub mod agg;
pub mod delivery;
pub mod expr;
pub mod group;
pub mod join;
pub mod keyrange;
pub mod lagg;
pub mod lhash;
pub mod ljoin;
pub mod lplan;
pub mod lrun;
pub mod lsort;
pub mod morsel;
pub mod order;
pub mod par;
pub mod refine;
pub mod remap;
pub mod scalar;
pub mod select;
pub mod vector;

pub use agg::*;
pub use expr::*;
pub use group::*;
pub use join::*;
pub use keyrange::*;
pub use morsel::*;
pub use order::*;
pub use par::*;
pub use scalar::*;
pub use select::*;

#[cfg(test)]
mod tests;
