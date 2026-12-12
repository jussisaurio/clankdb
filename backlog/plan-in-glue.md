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

`run_plan` (`crates/exec/src/lrun.rs`) is not yet the fast path: it
copies a scanned table into rows (except under a projection), runs marks
on one thread, and has no bounded scan input yet.
To run the plan without a loss of speed:

* scans of the snapshot's leaves (`LeafSlice`), restricted to the key
  range of the predicate above them (with the storage port of
  `scan_where`), and filters, projections and aggregation over them as
  morsels (`select_morsels`, `filter_morsels`, `group_agg_leaves`), each
  with a lemma that it gives what `run_plan` gives;
* in the glue, bind SQL to `Planned::new`; choose with `Planned::apply`
  the join order and the build side by cardinality (the smaller input
  builds) and push down each conjunct that reads one side; run `plan()`
  through `run_query`.

Done so far (commits `exec: run_plan filters, projects and probes in
morsels` and `exec: inline hash_ref`): `run_plan` runs a filter node with
`filter_morsels` and a projection node with `project_morsels`.
`lemma_filter_spec_refines` and `lemma_sel_refines` prove that
`filter_spec` and `sel_rows` refine the spec's `filter` and `project`
(`rel_ok`), so the kernels' proofs carry over. The hash node builds once
and probes in morsels of 4096 rows through `par_map` (`probe_rows`,
`concat_rows`), with the contract of `hash_rows` unchanged. The aggregate
node already ran the morsel-parallel fold (`agg_rows`).
`plan_nodes_in_morsels` runs each over 10,000 rows. `cargo xtask perf`
is unchanged: the glue does not call `run_plan` yet.

Open: bind the logical plan to the same snapshot windows as the live
SQL path. Start with scans of the leaves
restricted to the key range (`lemma_select_rows` relates `select_spec`
over leaves to `sel_rows`, so `lemma_sel_refines` covers a fused scan,
filter and projection); binding, `Planned::apply` and `run_query` in the
glue; and removal of the hypotheses lines. A projection of a filter runs
as one select over rows (`sel_morsels`), and a projection reads a scanned
table's rows in place; without ORDER BY it stops after OFFSET + LIMIT
rows (`sel_limit`). A mark runs on one
thread (`filter_rows`). The verified plan now runs the parallel sort
`par_sort_rows`. It sorts indices per morsel, merges index runs and moves
each row once. The live SQL path still sorts with std and rayon.

The join node (`LPlan::Join`, meaning `sp::Plan::Join`) runs LEFT, semi
and anti joins: `join_exec` in `crates/exec/src/ljoin.rs` gives each left
row's `join_rows`, from the pairs the hash build of the right rows finds
when ON is a key equality, else from all pairs. No step applies at its
root (no Commute, no reassociation), and a step below it keeps the
width (`step_at` keeps `arity`). It runs on one thread; the glue's
`join_morsels` probes in morsels.

Area: query
Done when: every SELECT runs through `run_query`; the planner chooses the
join order and build side and pushes any conjunct down; the lines of
`theorem_planner_join_refines` and `lemma_sty_prefix` in
`checks/hypotheses.txt` are gone; `cargo xtask perf` shows no rise.
