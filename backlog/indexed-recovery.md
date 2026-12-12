# Avoid rebuilding secondary trees at open

The production checkpoint stores definitions and base rows. Open rebuilds
each surviving index once after replaying the complete log suffix.
Building at the end avoids rewriting scattered secondary pages for
every 64 KiB decoder batch. The indexed WAL cases in `reopen_heap`
guard live heap and page traffic for fixed data sizes. Each UNIQUE
index also requires a final ordered check. The former single-tree builder could rewrite most of the
destination per batch on scattered input. The builder now stacks private
trees and merges in key order. All runs use the configured page store.
Routing data for every live tree remains resident, and a merge can hold
the newer tree until its last page is consumed. Measure peak temporary
space as well as cumulative page writes.

The normal test suite exercises interleaved batches of 1024 keys. At
16, 32 and 64 batches it wrote 4.5, 5.5 and 6.5 times the final row count
(`interleaved_batches_rewrite_by_level`). Sorted runs of decreasing length
in descending ranges can leave a long chain if the scheduler collapses
only equal sizes. `descending_runs_keep_geometric_spacing` tests that
case. These are workload measurements, not general I/O bounds.

Measure with `cargo test --release -p clank --test integration pages::indexed_reopen_page_traffic -- --ignored --nocapture`.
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

With the private merge stack versus 0ec8b00, the same shuffled 4096-byte
case reduced page writes from 1,789 to 1,342 MB. Ordered writes stayed
at 863 MB. For 240,000 rows with three integer indexes and a 512-byte text
component of the primary key, reads fell from 3,712 to 2,424 MB and
writes from 3,578 to 2,290 MB. Peak live heap was 20.1 and 20.2 MB
respectively. These totals include base replay.

Persist base and secondary roots at the same cut. Verify their relationship
through recovery, publication, crash and reclamation before relying on
stored indexes. For CREATE INDEX and old checkpoints, compare the current merge path with
a bottom-up builder that emits each destination page once per pass. Budget run buffers, input pins and destination
pages together. Preserve the current private publication boundary and
`index_holds` contract. Exercise short reads, interrupted writes, retained
snapshots, mixed-width keys and the high-water mark with a zero-frame pool.

Area: storage
After: pages-checkpoint
Done when: opening an unchanged indexed checkpoint needs no base scan or
index rebuild, and a shuffled bulk build has bounded workspace and measured
page traffic proportional to the size of its merge passes.
