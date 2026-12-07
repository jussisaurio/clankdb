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

Builds: DESIGN.md, The storage and query cores, Q1 (values and errors) and Q2 (plans and rewrites).
Area: query
Done when: the planner chooses the join order and build side and pushes
any predicate down; each rewrite is proven; Theorem 3 is stated in Verus
from the plan to the result; the lines in `checks/hypotheses.txt` for
the planner obligations of `theorem_planner_join_refines` are gone.
