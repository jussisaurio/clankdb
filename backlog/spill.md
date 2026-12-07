# Spill to storage

When a query's hash tables or sorts exceed its budget, spill them
instead of failing, as DuckDB does (Kuiper et al., "Robust External Hash
Aggregation in the Solid State Age", ICDE 2024; "Saving Private Hash
Join", VLDB 2025). One pool, sized in bytes, holds table pages and query
pages. Query intermediates live in fixed-size pages that go to a
temporary file as they are: they address their variable-size data by
offset, not by pointer, so a spill needs no serialization. The pool
evicts clean table pages first, then the query pages of the partitions
needed last. Joins and aggregations partition by hash radix and keep as
many partitions in memory as fit, so only the excess goes to storage and
the cost grows with it, with no cliff.

Area: memory
After: pages-are-the-truth, pool-budget-in-bytes, query-state-budget
Done when: a hash join, an aggregation and a sort whose state is ten
times the statement budget finish (tests), and their time grows smoothly
with the size over the budget (a bench row).
