# A failed sync leaves the file unknown

The disk model says a failed operation has no effect (`model.rs`, and
the environment assumptions in DESIGN.md). On Linux a failed fsync can
drop dirty pages or mark them clean while the page cache still holds
them (PostgreSQL's fsyncgate, 2018): a reopen in the same boot reads
bytes that never reached the device, and recovery's `Sync` of a file it
has only read returns success without writing them. Model a failed write
or sync as leaving the file's unsynced range unknown, both what later
reads return and what a power loss keeps, and make recovery write again,
then sync, every block it relies on that it did not write itself since
the open. Today recovery's manifest, checkpoint and log syncs each sync
bytes that recovery only read, and the checkpointer's retry after a
failure relies on the same rule. Do this over the page checkpointer
(`backlog/pages-checkpoint.md`), so that it is proven once and not also
for the `CkptImage` checkpointer that item removes.

Area: durability
After: pages-checkpoint
Done when: `DiskM` models it, `theorem_durable` holds with the
assumption gone from the trust ledger, and the simulator injects a
failed sync that keeps the page-cache bytes and then reopens in the same
boot.
