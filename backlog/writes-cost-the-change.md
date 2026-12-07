# A write costs the size of its change

A write of one row copies its whole leaf, twice: once into the
transaction's private tree (`apply_checked` in
`crates/clank/src/txn.rs`) and once at commit into the head state
(`EpochBuilder::build`). `LEAF_MAX` limits a leaf to 1024 rows, with no
limit on bytes. Measured by REVIEW2 without fsync: a 1-row UPDATE on a
200K-row table with ten 100-byte text columns takes 933 µs in autocommit
and 141 µs in a transaction of 4000. The perf gate shows about 1.5M
instructions for each YCSB update against 14K for each read. Snapshots
share leaves as `Arc<Leaf>`, so a leaf never changes in place, and
smaller leaves would make scans slower.

Separate the unit that writes change from the unit that scans read: each
leaf gets a small delta of changed rows with the epoch of each change,
merged in the background (DuckDB's update segments, SAP HANA's main and
delta). A transaction keeps its writes in an overlay (the `Ops` map in
`txn.rs`) and does not build a private tree for each statement. A leaf
gets a limit in bytes.

Builds: DESIGN.md, The storage and query cores, S3 (leaves and deltas) and S7 (the transaction overlay).
Area: storage
After: pages-are-the-truth
Done when: the perf gate's YCSB update costs at most four times its read
in instructions; a perf workload shows that the cost of a 1-row UPDATE
does not grow with the width of the other rows of its leaf; the store
proofs cover the delta and its merge.
