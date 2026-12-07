# Faster joins

TPC-H-style Q3, a join of three tables, takes 2.1 times as long on
ClankDB as on SQLite and 23 times as long as on DuckDB (the scoreboard,
2026-12-07). Find where the time goes (Callgrind on the perf gate's
`tpch_q3`) before choosing a fix.

Area: query
After: plan-in-glue, column-batches
Done when: Q3 is within 2× of DuckDB at the scoreboard's size.
