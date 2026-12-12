# Subqueries, WITH, set operations and views

`query::body` rejects WITH, UNION, INTERSECT and EXCEPT;
`join::parse_from` rejects a subquery in FROM, and `Binder::bind`
rejects one in WHERE or in the select list (IN, EXISTS and scalar
subqueries); `sql::exec_stmt` has no CREATE VIEW. 14 of the 22 TPC-H
queries have a subquery (Q2, Q4, Q7, Q8, Q9, Q11, Q13, Q15, Q16, Q17,
Q18, Q20, Q21, Q22), and so does ClickBench Q29. The bench runs three
TPC-H-style queries, none of them with a subquery.

## Planning boundary

Keep the sqlparser AST. ClankDB binds it locally to QueryPlan. The
separate LPlan and its spec currently lack correlated references.
Represent a bound column by its relation instance and column identity
across scopes. Assign physical offsets after rewriting. Two aliases of
one table must have distinct identities. Bind a correlated subplan as a
dependent join with explicit free columns and a typed output contract.

The [DataFusion optimizer](https://datafusion.apache.org/library-user-guide/query-optimizer.html)
is a candidate for an optional adapter. Its [decorrelation rules](https://docs.rs/datafusion/latest/datafusion/optimizer/index.html)
are useful comparison points. Try an adapter outside verified crates that
proposes steps on a bound plan. Replay supported steps via Planned.apply,
which retains the original meaning. Decline a proposal when its binding,
coercions, NULL behavior, error behavior or result ordering cannot be
preserved. Compare planning latency, binary size, allocations and
execution time before making a dependency part of the default path.

## Decorrelation and acceptance tests

Start with the dependent-join semantics of
[Neumann and Kemper](https://db.in.tum.de/teaching/ws2021/foundationsde/unnesting.pdf)
and [Neumann's top-down formalization](https://arxiv.org/abs/2412.04294).
The paper establishes algebraic rules. Check the additional ClankDB
semantics separately, including expression faults and resource limits.

* Evaluate a slow reference plan per outer binding in tests. For the
  optimized path form a duplicate-free domain of correlated values,
  carry it through the inner operators, then reattach results to every
  original outer occurrence. Use NULL-safe equality to identify bindings.
  Keep SQL equality for user predicates.
* Test EXISTS and NOT EXISTS in both filtering and value contexts.
  Projected IN and NOT IN need TRUE, FALSE and UNKNOWN, including a NULL
  probe against an empty input. LPlan.Mark currently filters rows. It
  cannot represent a nullable result column.
* Group per binding. On an empty inner input preserve the scalar
  aggregate row, with COUNT zero and SUM NULL. For scalar subqueries,
  specify zero rows, one row and a multiple-row error explicitly. SQLite
  alone cannot serve as the oracle for a cardinality error.
* Partition ORDER BY and LIMIT by binding. Exercise two correlation
  levels, shadowed names, duplicates, nullable keys and empty groups.
  Check result bags and errors against the reference interpreter. Count
  scans and peak memory so that a correct nested loop or full in-memory
  materialization cannot silently become the default execution strategy.

Area: query
After: plan-in-glue
Done when: subqueries in FROM, IN, EXISTS and scalar subqueries
(correlated or not), WITH (not recursive), UNION [ALL], INTERSECT,
EXCEPT and CREATE VIEW work; the differential test generates them; the
bench runs the TPC-H queries with a subquery.
