# Point lookups at scale

SQLite, with 1000 lookups to a read transaction, makes 2.2M point
lookups a second on one thread at 1M rows; ClankDB makes 1.24M, and 639K
at 20M rows (single runs on a loaded machine). Callgrind on the perf
gate's `lookup`: 5.7K instructions and 11 allocations a lookup, 28% of
the instructions in malloc and free, because each execution binds and
plans the statement again (`bind::lower`, catalog lookups by name,
SipHash maps). Keep a statement's plan in the connection (a plan from
the logical plan item); then no allocation per lookup, a cheaper page
lookup in the verified `Pool` (each `Pages::load` hashes with SipHash
and takes a shard mutex), wider inner nodes, a faster search in a leaf,
and prefetching for batched lookups. The perf gate cannot see the
20M-row case: its workloads fit in the cache. Add a workload larger than
the last-level cache and count its misses (Callgrind's cache
simulation), so a change to the memory layout that costs misses fails
the gate.

Area: storage
After: keys-and-indexes, plan-in-glue
Done when: in the scoreboard, ClankDB is ahead of the faster engine (`vs
best` above 1) on both 1-thread point-lookup rows, at 1M rows and at
20M, the perf gate's `lookup` makes no allocation per lookup, and the
gate counts cache misses.
