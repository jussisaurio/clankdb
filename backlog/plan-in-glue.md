# The glue runs the logical plan

The glue does not use the plan. `execute` in
`crates/clank/src/sql/query.rs` is a fixed pipeline: it scans with
`scan_where`, runs `select_morsels`, `group_agg_leaves` or
`group_agg_rows`, executes left-deep joins with hash builds or
index probes, pushes down only the conjuncts that cannot fail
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
* bind SQL to `Planned::new`, enumerate legal alternatives with
  `Planned::apply`, and run the chosen plan through `run_query`.

## One cost model for competing plans

Correctness checks decide which alternatives are legal. A shared cost
model ranks them. A poor estimate must never authorize a rewrite,
omit required transaction dependencies, or bypass a resource limit.
Record the alternatives, input statistics and score components in an
explainable plan. Keep physical limits such as buffer capacity and
statement budgets explicit. A bound on pinned pages is a limit on
execution, not a reason to prefer one join algorithm at every scale.

The live search in `txn::pick_access` compares the primary scan against
secondary equality ranges by estimated primary span and observed fanout.
Filtered build pricing inspects at most one extra primary leaf to
refine its candidate estimate. It prices the remaining range using
cached subtree counts. A partial final page can still dominate a small
tenant. Measure skew, variable-width payloads and available memory,
including output growth and live allocations, before choosing a build.
A finite-budget initial build can still run out of memory. Before any
output escapes, discard the failed build and retry with narrowed probes
on the same snapshot. Keep any recorded read dependencies, which can
cause extra conflicts. Stop if a probe misses the chosen path, needs
another window or delivers multiple candidates. Even single matches
can accumulate unmetered read ranges or require extra index exploration.
The fixed-width and hash estimate still misses some overlapping joins.
For example, with 5,000 one-column integer keys starting at zero and a
24 KiB query budget, join the first 160 keys to the first 150 on equality.
Compare the default build to forced probes, including results, errors,
read dependencies and peak charged bytes.
Allow a narrowed probe spanning windows to stream without forcing
a whole hash build. Before memoizing correlated alternatives, make
outer bindings, order and observable errors explicit in equivalence
checks. Test nullable and duplicate bindings with projected NOT IN
and correlated COUNT(*) over empty groups. Extend costed ordering beyond scalar counts on connected unique keys.
Migrate the fixed hash build side and the
parallelism cutoff in
`sql/query.rs`. Compare whole plans, including interesting orders,
startup cost for LIMIT, required sorts, materialization, hash build,
spill and parallel scheduling. Use snapshot row counts, key statistics,
estimates of distinct values and skew, projected widths and page I/O.
Estimates cannot supply SQL results. Exact immutable tree counts can.

Measure forced alternatives against each other and the chosen plan
over different table sizes, fanout, cache budgets and parameter values.
Check results, errors and transaction dependencies for each. The batch
probe experiment crossed over at different points for primary and
secondary indexes. Keep a single place for calibrated costs and expose
estimation errors alongside actual operator work. Include cached queries
whose best plan changes after writes or rebinding.

## Join pricing experiment

Run `cargo run --release -p clank-bench --example join_prices -- 8 shuffled`.
Repeat with `ordered` and `repeated`, then with 0 and 65536 frames. Each
case checks every result and compares median end-to-end times against
forced hash and probe execution on the same simulated storage. Stdout
has the per-plan CSV. Stderr reports the median and worst ratio to the
faster alternative. Check absolute times for outliers. Scheduling noise
dominates some microsecond queries.

At `7bf52a9`, a uniform miss estimate picked a scan for 256 ordered or
repeated secondary lookups into 50,000 rows with eight frames. On a
local release build the repeated case took 3.92 ms against 0.25 ms for
forced probes. Feedback reduced it to 0.27 ms. The regression test
`join_feedback_distinguishes_local_and_scattered_probes` measures file
reads independently of the optimizer. Test changing locality mid-query
and skewed fanout next. One early miss can still overprice the suffix.
Track the worst missed opportunities alongside the aggregate ratio.

## Design basis and integration order

Keep possible PostgreSQL dialect compatibility at the grammar, binding
and semantics boundaries. Evaluate the separation of canonicalization
and cost-based physical mapping in the
[Umbra optimizer](https://db.in.tum.de/people/sites/fent/papers/Umbra%20Optimizer%20Deep%20Dive.pdf#page=13).
For adaptive join ordering compare
[POLAR](https://hpi.de/oldsite/fileadmin/user_upload/fachgebiete/rabl/publications/2024/polar_vldb24.pdf)
against static choices on the same data. The live feedback loop only
chooses between probes and a build at one join in fixed SQL order.


1. Keep the existing binder and `Planned::apply` as the checked entry for
   transformations. A proposer may name a step, never assert equivalence.
   The spec compares bags and sets of errors. The live join path promises
   a particular output and first-error order. Reconcile those contracts
   before reordering any observable execution, including LIMIT, tied
   sort keys, and nullable outer joins.
2. Use [ORCA's memo and required properties](https://15799.courses.cs.cmu.edu/spring2025/papers/21-orca/p337-soliman.pdf).
   Group equivalent logical alternatives and key each winner by required
   order, row goal, memory constraints and available outer bindings.
   Preserve alternatives useful to parents. A locally cheaper unordered
   scan can lose after sorting. Today's `Search` is one contest among
   alternatives with identical properties. It cannot merge those groups.
3. Keep join enumeration replaceable. Start with connected inner joins
   and check small graphs against exhaustive enumeration. For outer and
   semi joins evaluate [Birler and Neumann 2025](https://doi.org/10.1145/3735106.3736536)
   and the legal transformations behind their completeness result.
   [Neumann's unnesting proof](https://arxiv.org/abs/2412.04294) motivates
   explicit dependent joins and correlated bindings. Preserve a legal
   incumbent when the search exhausts its time or memory budget.
4. Isolate cardinality estimation from physical pricing. The
   [Join Order Benchmark retrospective](https://ir.cwi.nl/pub/35880/)
   makes correlated estimation errors a first-class benchmark target.
   Compare estimates to actual intermediate cardinalities and measure
   planning time plus execution time, with cold and warm pages and plan
   reuse. Do not retain sampled rows or transaction handles in cached plans.
5. [DataFusion's rule APIs](https://datafusion.apache.org/library-user-guide/query-optimizer.html)
   could propose alternatives. Importing its plan types alone would
   leave the ClankDB proof boundary, costs and execution adapters to build.
   Keep the dependency out until an adapter demonstrates better coverage
   or end-to-end performance on the same SQL and semantics.

## Current implementation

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
join order, build side and access paths by cost and moves only legal predicates; the lines of
`theorem_planner_join_refines` and `lemma_sty_prefix` in
`checks/hypotheses.txt` are gone; `cargo xtask perf` shows no rise.
