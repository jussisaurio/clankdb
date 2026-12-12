# Index scans, and DROP INDEX

A predicate is looked up through an index (`pick_access` in
`crates/clank/src/txn.rs`) only when it fixes every column of the index
to a value that is not NULL. A predicate that fixes only the leading
columns of an index, or that fixes them and bounds the next column with
a range, scans the whole table. An ORDER BY on the columns of an index
sorts. There is no DROP INDEX, and an index column cannot be DESC.
`Database::tables` lists no indexes. (UNIQUE in CREATE TABLE is in
`backlog/constraints.md`.)

Look up through the index whose leading columns the predicate fixes,
with a range on the next column (`lemma_prefix_restricts` gives the byte
range), and choose among indexes by the number of columns fixed. Add
DROP INDEX and DESC index columns (the encoding has a direction for
each column).

Area: query
After: plan-in-glue
Done when: a predicate on a prefix of an index's columns, or on a prefix
and a range of the next column, is looked up through the index; DROP
INDEX and DESC index columns work; and the odd seeds of
`agrees_with_sqlite` generate all of them.
