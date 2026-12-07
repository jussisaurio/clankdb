# EXPLAIN

There is no EXPLAIN: a user cannot see which plan a query gets, which
index it uses, or why it is slow. SQLite has EXPLAIN QUERY PLAN, and
DuckDB has EXPLAIN and EXPLAIN ANALYZE. Today the plan is one fixed
pipeline (`query::run_query`), so there is little to show; the logical
plan gives EXPLAIN its content.

Area: query
After: logical-plan
Done when: EXPLAIN shows the plan of a query (its operators, join order,
build sides and pushed-down predicates), and EXPLAIN ANALYZE adds the
row count and time of each operator; a test checks the output for a
join query.
