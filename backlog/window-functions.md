# Window functions

`Binder::aggregate` rejects an aggregate with OVER,
`query::reject_select_extras` rejects a WINDOW clause, and there are no
ranking functions. Window functions are basic analytics in DuckDB, and
SQLite has them since version 3.25.

Area: query
After: logical-plan
Done when: ROW_NUMBER, RANK, DENSE_RANK, LAG, LEAD and the aggregates
over a window with PARTITION BY, ORDER BY and a frame work; the kernel
is proven against its spec; the differential test generates them.
