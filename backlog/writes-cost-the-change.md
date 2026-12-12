# A write costs the size of its change

Index-free autocommit builds the leaf once, at commit. Explicit SQL
transactions can also defer puts on an existing unindexed table. An
overlapping scan, delete, exact count, join estimate or index creation
can still force the private tree to be built. Indexed mutations still
apply twice, privately and into the committed head. The 256 KiB payload target limits copying on
wide tables. A page may still hold one oversized row or a run containing a key above 4 KiB. On sparse replacements of an already shared leaf the verified builder
can reuse aligned unchanged columns. Fresh or reloaded leaves first need
a conversion. Keys, changed columns, displaced rows and encoded page
writes still incur copying. Fresh short-key puts split early when their packed text
would exceed 256 KiB. For 1,024 new rows and 64 text columns of 256
bytes each, zero-frame incremental peak heap fell from 18.0 MB to
605 KB, excluding the input. Keys, integer columns, offsets, existing
runs and a giant routing key can still cause large temporaries. Measure
peak memory during construction separately from the page cache. Keep the tests for
edits with one load and one store, byte keys, and retained snapshots.

Separate the unit that writes change from the unit that scans read: each
leaf gets a small delta of changed rows with the epoch of each change,
merged in the background (DuckDB's update segments, SAP HANA's main and
delta). Extend the verified `OpRuns` overlay to support ordered scans
over pending puts and deletes without rebuilding the private tree.
Account for secondary index changes, reads of gaps, and the byte
budget during construction.

Builds: DESIGN.md, The storage and query cores, S3 (leaves and deltas) and S7 (the transaction overlay).
Area: storage
After: pages-are-the-truth
Done when: the perf gate's YCSB update costs at most four times its read
in instructions; a perf workload shows that the cost of a 1-row UPDATE
does not grow with the width of the other rows of its leaf; the store
proofs cover the delta and its merge.

Disjoint word-key appends can now leave a half-full or denser tail
untouched when the combined payload would exceed the byte target.
On WAL replay of 131,072 rows with 512-byte values and zero frames
against 9fb3483, page traffic fell from 139.5 to 71.7 MB read and
211.2 to 143.4 MB written. Peak additional Rust heap fell from 1.32
to 0.76 MB, with retained heap rising from 52 to 59 KB. These are
page interface bytes, independent of physical I/O. With eight frames
and 2,048 rows, page writes rose from 524 to 605 KB.

Checking only incoming keys let alternating giant keys and short
suffixes pin 6 MB of endpoints in 32 batches. The verified guard
covers the entire old leaf and incoming range. Byte keys retain the
old policy. Row-count splits can still retain giant endpoints.
