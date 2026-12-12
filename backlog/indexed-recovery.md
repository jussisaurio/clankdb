# Avoid rebuilding secondary trees at open

The production checkpoint stores definitions and base rows. Open rebuilds
each index. Even with one source leaf pinned and small pending batches,
scattered secondary keys can rewrite most of the destination per batch.
This grows quadratically with table size at fixed batch size. A larger
batch only delays the problem.

Measure with `cargo test --release -p clank --test pages indexed_reopen_page_traffic -- --ignored --nocapture`.
It reopens the same rows with and without an index, with zero cache frames.
Compare ordered and scattered keys. Count all page-file requests, including
repeated writes at reused offsets. The numbers exclude WAL and checkpoint
traffic. Also measure live heap separately from RSS and cumulative allocation.

Local release probe versus 91865b3, zero frames, decimal MB. With three
integer indexes and 90,000 random 512-byte text keys in a composite primary
key, the 6 MiB batch target reduced peak live heap from 20.7 to 16.9 MB
and page writes from 1,126 to 815 MB. A 4 MiB target increased cumulative
allocation. At 8 MiB peak live heap exceeded the baseline. With one
permuted secondary index and 30,000 common-prefix 4096-byte text keys,
batching alone reduced peak live heap from 273 to 31 MB but increased
page writes from 1,931 to 3,065 MB. Reusing full leaves on disjoint
appends brought the peak to 23 MB and writes to 1,789 MB. These
measurements include base recovery. On the same data without an index
the append change reduced writes from 1,740 to 740 MB. That isolates
the remaining increase in scattered index work even though total writes
are down. With an ordered index total writes fell from 1,868 to 863 MB. The encoded primary
keys exceed the splitter's routing threshold. A single such source leaf
can overshoot the batch target by many MiB.

Persist base and secondary roots at the same cut. Verify their relationship
through recovery, publication, crash and reclamation before relying on
stored indexes. For CREATE INDEX and old checkpoints, merge spilled sorted
runs into a bottom-up builder. Budget run buffers, input pins and destination
pages together. Preserve the current private publication boundary and
`index_holds` contract. Exercise short reads, interrupted writes, retained
snapshots, mixed-width keys and the high-water mark with a zero-frame pool.

Area: storage
After: pages-checkpoint
Done when: opening an unchanged indexed checkpoint needs no base scan or
index rebuild, and a shuffled bulk build has bounded workspace and measured
page traffic proportional to the size of its merge passes.
