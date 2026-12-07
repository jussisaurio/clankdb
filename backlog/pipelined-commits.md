# Pipelined commits

A connection waits for one sync per transaction, so 8 writers reach 965
durable commits per second (4.9K with barrier syncs).
`Connection::commit_pending` lets a writer keep many commits in flight,
so one group commit covers them all; the bench does not use it yet. Try
io_uring and a preallocated log on Linux.

Area: durability
Done when: 8 writers reach at least 20K durable commits per second with
full syncs, and the crash tests cover handles that are in flight at the
crash.
