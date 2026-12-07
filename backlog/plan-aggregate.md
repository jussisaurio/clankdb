# Aggregation under the logical plan

`LPlan` (`crates/exec/src/lplan.rs`) has no aggregate node, so
`run_plan` cannot run a GROUP BY and the glue cannot run any aggregation
through the plan. The fold that the glue uses, `group_agg_rows` =
`group_agg_spec` (`crates/exec/src/group.rs`), is proven against its own
semantics, not against the spec `aggregate` (`clank_spec::plan`).

The two do not agree on errors. `aggregate` takes the errors of the
groups only when no row has an error, and SUM over a value that is not
an integer is an error of the group (`sum_ints` gives `None`). The fold
reports the first error in row order, and SUM over text fails at its
row. So `SUM(x) GROUP BY y / z`, with x = 'a' on row 3 and z = 0 on
row 5, fails in the fold with a type mismatch, but the spec allows only
the division by zero. Also, the fold's COUNT fails with an overflow at
2^63 rows, which the spec does not have while a row has an error.

To do:

* In the spec, make the type error of SUM an error of the row: in
  `arg_errs`, a SUM whose argument is a value that is not NULL and not an
  integer adds `TypeMismatch`. This follows the rule of the logical-plan
  item (the error of a query is some error of a row that has one).
  `lemma_aggregate_congr` uses `arg_errs` only through `errs_over`.
* `LPlan::Aggregate(keys, aggs, q)`, with the view
  `sp::Plan::Aggregate`. Build the `GroupAgg` from it: no WHERE, the
  arguments are the keys and then one argument per aggregate (a NULL
  literal for COUNT(*), which `arg_errs` does not evaluate), and COUNT(*)
  is never DISTINCT.
* In `run_plan`, run the child, then `group_agg_rows` (morsel-parallel).
  Return `OutOfMemory` for more than `i64::MAX` rows (an unreachable
  bound, so that `call_inv`'s `n <= m` excludes the overflow of COUNT).
* The proof, by induction over the rows (`tbl_rows_from`):
  `lemma_eval_list_refines` (in `lrun.rs`) gives each row's key and
  argument values or one of its errors; a failed `grp_step` is a SUM type
  error of the row (for DISTINCT, a value already taken was accepted, by
  `call_inv`); a fold without errors has the keys `group_keys` and, for
  each key, each aggregate's fold over `group_of` (`lemma_grp_step_shape`);
  `agg_fold` over a sequence counts and sums its non-NULL values and
  takes their `extreme` (`val_lt` is `val_asc_lt`, as `lemma_val_lt_asc`
  in `lsort.rs` shows); DISTINCT folds `dedup` of the non-NULL values;
  and `agg_finish` refines `agg_ev`. `lemma_aggregate_congr` moves the
  result from the child's rows to its meaning.

Area: query
Done when: `LPlan` has an aggregate node; `run_plan` runs it with
`group_agg_rows` and refines its meaning (`rel_ok`); a test compares it
with the fold.
