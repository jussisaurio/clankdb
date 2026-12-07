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
`witness_query_results`). No glue calls the plan yet, and `run` does not
go through one.

Open: the executor runs a hash node as a cross product and a mark, so
it is a reference, not the fast path. The glue needs a hash join for it
that refines the mark: equal keys of one type hash, and a pair whose key
fails or whose keys have different types is checked one by one (the
existing `hash_join` drops such pairs, so it refines only a join whose
keys are proven total and of one type). Also open: aggregate and the
ORDER BY sort under `LPlan` (the theorem takes sorted rows as a
hypothesis), and the glue: bind SQL to `Planned::new`, choose the join
order, build side and pushdown with `Planned::apply`, and run `plan()`,
so that the planner lines of `theorem_planner_join_refines` and
`lemma_sty_prefix` can go.

Builds: DESIGN.md, The storage and query cores, Q1 (values and errors) and Q2 (plans and rewrites).
Area: query
Done when: the planner chooses the join order and build side and pushes
any predicate down; each rewrite is proven; Theorem 3 is stated in Verus
from the plan to the result; the lines in `checks/hypotheses.txt` for
the planner obligations of `theorem_planner_join_refines` are gone.
