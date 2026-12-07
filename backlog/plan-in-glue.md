# The glue runs the logical plan

The glue does not use the plan. `execute` in
`crates/clank/src/sql/query.rs` is a fixed pipeline: it scans with
`scan_where`, runs `select_morsels`, `group_agg_leaves` or
`group_agg_rows`, joins in FROM order with `join_morsels` (the right
table builds), pushes down only the conjuncts that cannot fail
(`pred_total`), and sorts with std's `sort_by` or rayon's `par_sort_by`.
So `theorem_query_results` covers no query that the database runs, and
the planner obligations of `theorem_planner_join_refines` and
`lemma_sty_prefix` stay hypotheses.

`run_plan` (`crates/exec/src/lrun.rs`) is a reference executor, not the
fast path: it copies each scanned table into rows, runs on one thread,
and `sort_rows` (`crates/exec/src/lsort.rs`) is a sequential merge sort.
To run the plan without a loss of speed:

* scans of the snapshot's leaves (`LeafSlice`), restricted to the key
  range of the predicate above them (with the storage port of
  `scan_where`), and filters, projections and aggregation over them as
  morsels (`select_morsels`, `filter_morsels`, `group_agg_leaves`), each
  with a lemma that it gives what `run_plan` gives;
* a hash node that probes in morsels (as `join_morsels` does) and
  refines the mark, as `hash_rows` does;
* a parallel sort: sort the morsels with `sort_rows` and merge them
  (`merge` in `lsort.rs` is the step);
* in the glue, bind SQL to `Planned::new`; choose with `Planned::apply`
  the join order and the build side by cardinality (the smaller input
  builds) and push down each conjunct that reads one side; run `plan()`
  through `run_query`.

Area: query
After: plan-aggregate
Done when: every SELECT runs through `run_query`; the planner chooses the
join order and build side and pushes any conjunct down; the lines of
`theorem_planner_join_refines` and `lemma_sty_prefix` in
`checks/hypotheses.txt` are gone; `cargo xtask perf` shows no rise.
