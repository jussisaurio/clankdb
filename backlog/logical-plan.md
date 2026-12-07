# A verified logical plan

The query spec fixes the physical plan. A join is "a left-to-right
nested loop … the first error in (l, r) order is the result"
(`crates/exec/src/join.rs`), and results are ordered lists. So the glue
joins in FROM order with the right table always the build side, always
sorts the groups, and pushes down only the predicates that cannot fail
(`pred_total`). TPC-H Q3 runs at 0.04 times the speed of DuckDB. And
there is no plan: `run` in `crates/clank/src/sql/query.rs` is one fixed
pipeline in the glue, so the query-results theorem cannot be stated.

Give queries bag semantics (only ORDER BY orders a result), and let the
error of a query be some error of a row that has one. Add a logical plan
of relational operators, each with a spec meaning, in a verified crate;
rewrites (join order, build side, predicate pushdown, projection
pruning), each proven to keep the meaning; and a proof that the executor
refines it. This takes in the planner obligations of
`theorem_planner_join_refines`.

Done so far: the rewrites, each proven (`clank_spec::rewrite`,
`clank_spec::congr`), and `Planned` in `crates/exec/src/lplan.rs`, which
only `Planned::apply` changes. The evaluator absorbs as the spec does
(`eval_in` calls `absorb_in` only after a failure; WHERE and ON take
AND, OR and NOT apart as `test` does), and it refines the spec:
`lemma_eval_refines` and `lemma_pred_refines` in
`crates/exec/src/refine.rs`. `LPlan` has DISTINCT. `run_plan` in
`crates/exec/src/lrun.rs` runs a plan (scans, filters, marks,
projection, cross products, hash nodes, DISTINCT) and refines its
meaning (`rel_ok`); `run_query` adds OFFSET, LIMIT and the output width
and is `allowed` on its snapshot; Theorem 3 is stated in Verus from the
plan to the result (`theorem_query_results`, with
`witness_query_results`). `run_plan` runs a hash node by a hash join on
the side it builds (`hash_rows` in `crates/exec/src/lhash.rs`, proven
equal to the mark over the cross product: equal keys of one type hash,
and a pair whose key fails or whose keys differ in type is checked one
by one). `run_query` sorts by the ORDER BY keys with `sort_rows`
(`crates/exec/src/lsort.rs`), a verified merge sort, so the theorem no
longer takes sorted rows as a hypothesis. `LPlan` has an aggregate
node, which `run_plan` runs with the glue's morsel-parallel fold
(`group_agg_rows`, through `agg_rows` in `crates/exec/src/lagg.rs`);
`lemma_group_agg` proves that the fold refines the spec's `aggregate`,
with SUM over a value that is not an integer an error of its row. No
glue calls the plan yet, and `execute` does not go through one.

Open, in its own item: the glue running the plan at the speed of the
fixed pipeline (`backlog/plan-in-glue.md`), which finishes this item.

Builds: DESIGN.md, The storage and query cores, Q1 (values and errors) and Q2 (plans and rewrites).
Area: query
Done when: the planner chooses the join order and build side and pushes
any predicate down; each rewrite is proven; Theorem 3 is stated in Verus
from the plan to the result; the lines in `checks/hypotheses.txt` for
the planner obligations of `theorem_planner_join_refines` are gone.
