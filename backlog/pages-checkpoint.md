# Checkpoints write pages

Every 64 MiB of log, `checkpoint_records` streams every table to a new
file. Even with bounded batches, for a 10 GB database each 64 MB of writes costs a 10 GB
rewrite. Open truncates the page file, inner nodes live only in memory,
and open replays everything. Theorem 1 and the checkpointer machine are
proofs of this replay design. This is the durability half of
`backlog/pages-are-the-truth.md`.

The page frame codec and the Pager state machine now exist. The machine
test checks changed-page writes and the crash invariant covers its page
images. The database driver still runs the file checkpointer. Keep the
two formats separate until a root can be read back and interpreted as
the committed tables, including indexes, under fault injection.

The experimental `Database::write_snapshot` appends changed base leaves,
a flat ordered directory per table and a catalog under one checksummed
root. `TreeFile::restore_snapshot` uses verified `TableLoader` installation
and rebuilds secondary indexes through replay. The disk round trip
restores two cuts with a zero-frame cache. The power-cut test interrupts
each image write and sync, with the old token already safe. A separate
test applies a later epoch to a restored indexed table.

The two experimental interfaces cannot be connected directly. A Pager
root of zero at epoch 42 was accepted as an empty database at epoch zero
by logical recovery. Nonzero roots alias logical checkpoint file ids.
Changing the magic alone could let an old reader select the older slot
after log retirement. Test mixed-version opens on both slot parities
with missing and colliding checkpoint files before publishing page roots.
Ensure the data file has a durable directory entry before switching
slots. A page root must identify a validated snapshot descriptor and
bind the database identity, cut and log generation. Contiguous epochs
alone cannot detect a suffix from another database or a missing final
generation. Exercise those cases alongside empty rotations and torn tails.

Automatic checkpoints still need pager-owned publication and recovery
of the token, safe log retirement and end-to-end WAL suffix replay under
fault injection. Replace resident directories with paged routing nodes,
stream dirty frames to the pager and reclaim unreachable blocks. Open
currently reads every base leaf into scratch. Persisted secondary roots
will need validation against base rows before replacing index rebuilds.

Give each node of the copy-on-write tree a page. A checkpoint writes the
pages changed since the last one, syncs, then writes a superblock that
names the roots into the older manifest slot. The log keeps only the
epochs after the last checkpoint. Open reads the superblock and the
pages it reaches, and replays only that log suffix. A page is reused only
after a newer superblock is durable and no open snapshot reads it, and
never while a valid superblock in either manifest slot reaches it (the
`unnamed` rule of recovery today; the checkpointer does not follow it
yet). Each page has a checksum, its page number and its epoch, so a torn
or misplaced page fails to decode. Open may still load every page it
reaches; loading on demand is the store half.

What carries over from `clank-durable`: the disk model, the log writer
(group commit, rotation, marks), the committer, the engine's lanes and
composition, recovery's manifest pick, log replay and `unnamed` rule,
the log half of `theorem_restart`, and `Tables::replay`. What goes:
`CkptImage`, the checkpoint file per run, `Replay(Ckpt)`. The store
gives the checkpointer a node's page number, whether it changed, and its
image as bytes; the codec of a node stays behind that interface, so that
the store can change the leaf (`backlog/pages-are-the-truth.md`).

Builds: DESIGN.md, The storage and query cores, S2 (pages) and S5 (checkpoint and restart).
Area: durability
Done when: a checkpoint writes only the pages changed since the last one
(a test); open replays only the log after the last checkpoint (a test);
Theorem 1 is proven over page images plus a log suffix;
`checkpoint_records` and `CkptImage` are gone.
