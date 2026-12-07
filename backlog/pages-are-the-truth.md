# Pages are the source of truth

Storage works only while the database fits in memory. `Storage::scan`
returns every leaf of the range, loaded (`crates/store/src/storage.rs`).
Every 64 MiB of log, `checkpoint_image` serializes every table into one
buffer, so for a 10 GB database each 64 MB of writes costs a 10 GB
rewrite. Open truncates the page file, inner nodes live only in memory,
and open replays everything. Theorem 1 and the checkpointer machine are
proofs of this replay design.

Make pages the truth: a copy-on-write tree whose inner nodes and leaves
are pages, and a checkpoint that writes the changed pages, then a
superblock that names the root. The log keeps only the epochs after the
last checkpoint. Open reads the superblock and replays only that log
suffix. A page is reused only after a newer superblock is durable and no
open snapshot reads it, and never while a valid superblock in either
manifest slot reaches it (the `unnamed` rule of recovery today; the
checkpointer does not follow it yet). Scans are cursors over pages.

What carries over from `clank-durable`: the disk model, the log writer
(group commit, rotation, marks), the committer, the engine's lanes and
composition, recovery's manifest pick, log replay and `unnamed` rule,
the log half of `theorem_restart`, and `Tables::replay`. What goes:
`CkptImage`, the checkpoint file per run, `Replay(Ckpt)`. What is new:
page checksums and torn-page detection, copy-on-write (never write a
page that a durable superblock reaches), and the reuse rule.

Builds: DESIGN.md, The storage and query cores, S2 (pages), S4 (the cursor) and S5 (checkpoint and restart).
Area: storage
After: keys-and-indexes
Done when: reopen time does not grow with the data (a test); a scan of a
table four times the buffer pool holds a bounded number of leaves (a
test counts them); a checkpoint writes only the pages changed since the
last one (a test); the crash tests pass with a buffer pool smaller than
the data; Theorem 1 is proven over page images plus a log suffix;
`checkpoint_image` and `CkptImage` are gone.
