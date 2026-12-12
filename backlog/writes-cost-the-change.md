# A write costs the size of its change

Index-free autocommit now builds the leaf once, at commit. A single-row
write in an explicit transaction or indexed table still copies the leaf twice, once into the
transaction's private tree (`apply_checked` in
`crates/clank/src/txn.rs`) and once at commit into the head state
(`EpochBuilder::build`). The 256 KiB payload target limits copying on
wide tables. A page may still hold one oversized row or a run containing a key above 4 KiB. On sparse replacements of an already shared leaf the verified builder
can reuse aligned unchanged columns. Fresh or reloaded leaves first need
a conversion. Keys, changed columns, displaced rows and encoded page
writes still incur copying. The bulk builder can hold
a candidate of up to 1024 rows before splitting. Measure peak memory
during construction separately from the page cache. Keep the tests for
edits with one load and one store, byte keys, and retained snapshots.

Separate the unit that writes change from the unit that scans read: each
leaf gets a small delta of changed rows with the epoch of each change,
merged in the background (DuckDB's update segments, SAP HANA's main and
delta). A transaction keeps its writes in an overlay (the `Ops` map in
`txn.rs`) and does not build a private tree for each statement. Enforce the byte budget during construction.

Builds: DESIGN.md, The storage and query cores, S3 (leaves and deltas) and S7 (the transaction overlay).
Area: storage
After: pages-are-the-truth
Done when: the perf gate's YCSB update costs at most four times its read
in instructions; a perf workload shows that the cost of a 1-row UPDATE
does not grow with the width of the other rows of its leaf; the store
proofs cover the delta and its merge.
