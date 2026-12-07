# Column batches between operators

After the leaf scan, every intermediate result is `Rows =
Vec<Vec<Value>>` (`crates/clank/src/sql/query.rs`). `materialize` turns
every column of a join input into rows, and joins, DISTINCT, sorts and
aggregates over joins work on `Value` enums, with one allocation for
each text cell. The vector path covers only a scan of one table, a
filter and an aggregate.

Make column batches the one format between all operators, with a spec
function from a batch to its rows, so the spec can stay over rows. Join
output keeps the column layout, so the vector kernels run WHERE and
aggregation over join output too.

Builds: DESIGN.md, The storage and query cores, Q3 (column batches) and the batches of S4.
Area: query
After: logical-plan
Done when: no operator takes or returns `Vec<Vec<Value>>`, an
aggregation over a join runs the vector kernels (a test), and the
contracts of the exec kernels are over batches.
