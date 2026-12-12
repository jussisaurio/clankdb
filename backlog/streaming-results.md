# Stream query results

`Connection::query` returns a `QueryResult` that holds every row of the
result in memory. A query that returns more rows than fit in memory
fails, but SQLite steps through a result one row at a time and DuckDB
returns it in chunks. The rows come from a snapshot, so a cursor must
keep its snapshot alive, and it must not block checkpoints and commits.

The callback API `Connection::query_each` now streams single-table
projections, keeping one leaf of output. Generalize to a pull iterator
and to other operators without first collecting their full results.

Area: memory
After: pages-are-the-truth
Done when: a query result is an iterator of row batches; a test reads a
result ten times larger than the statement budget; a test shows that an
open cursor does not block commits.
