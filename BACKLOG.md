# Backlog

Open work, in three sections. `cargo xtask lint` enforces the shape:

* **Now**: work in progress, at most 3 items, running agents included. Each
  item has an `Owner:` and a `Done when:` condition.
* **Next**: at most 7 items, in rank order. Each has a `Done when:`.
* **Later**: an unranked pool of at most 20 items.

Rules: a new idea goes to Later, unless it blocks an item in Now. Re-rank
Next when an item finishes. A Next item that needs unfinished work names it
in an `After:` line; start the highest-ranked item without an open
`After:`. If an item grows past its `Done when:`, split it. The commit
that finishes an item deletes it here; git log is the history. The trust ledger in DESIGN.md and `checks/trust.txt` list what is
unverified; this file lists what to do about it.

## Now

- **End-to-end durability theorem (P6).** Over `DiskM`: in every crash
  image of every trace of `engine::Engine`, recovery returns a prefix of
  the commit history that holds every acknowledged epoch. Open: recovery
  run on a crash image (the proven parts are in the trust ledger).
  Owner: durability agent.
  Done when: Theorem 1 in DESIGN.md has no open part except the stated
  environment assumptions.
- **Read sets by construction.** A read is recorded by two calls that the
  author must pair: `Txn::note_read`, then a read of the table that
  `Txn::tree` returns. Keyless INSERT's `max_key` read was not recorded.
  Remove `Txn::tree`: every read goes through a `Txn` method that records
  it, and key allocation is one `Txn` method that takes the allocated key
  as an input of the transaction. Then test the hypothesis on the running
  code: the differential fuzzer re-runs each transaction on a snapshot
  that differs only outside the ranges it recorded, with the same
  allocated keys, and asserts the same writes.
  Owner: read-sets agent.
  Done when: the SQL code cannot reach a table except through a `Txn`
  method that records the read, the fuzzer check runs on the default
  seeds, and the read-set line of Serializability in
  `checks/hypotheses.txt` names that test.

## Next

- **Detect a corrupt record in the synced log.** Recovery takes a bad
  block in the synced part of the last log generation with records for
  the torn tail of a crash. It cuts the log there and opens without an
  error, so the acknowledged commits after the block are lost (DESIGN.md,
  Corrupt reads). Recovery needs a durable mark of how far the log was
  synced that is not in the bad block. A block header field with the
  synced log length when the block was written catches a bad block before
  the last synced batch at no cost. The last batch needs a mark written
  after its sync, or a trust line.
  After: End-to-end durability theorem (P6), which changes recovery.
  Done when: `corrupt_synced_log_record_is_not_cut` runs by default, the
  simulator corrupts reads of every log, and Corrupt reads in DESIGN.md
  lists no silent loss that a trust line does not state.
- **Keep a manifest rollback from deleting the newer checkpoint.** A bad
  read of the newer manifest slot makes recovery take the older
  superblock. If its checkpoint and logs are still there, the open
  succeeds, but recovery removes the newer checkpoint, and every later
  open fails with "checkpoint missing". One fix: recovery writes the
  superblock it took, with the next sequence number, before it removes a
  file, so that the bad slot is overwritten.
  After: End-to-end durability theorem (P6), which changes recovery.
  Done when: `manifest_rollback_keeps_the_newer_checkpoint` runs by
  default, and the simulator no longer accepts a database that cannot be
  opened after a rollback.
- **Shadow-paging checkpoints.** A checkpoint writes the paged tree's
  dirty pages, then a superblock that names the root. Open reads the root
  and does not load or replay the data. A page is reused only after a newer
  checkpoint is durable and no open snapshot reads it. Inner nodes move
  into pages too; the page file stops being only a cache.
  After: End-to-end durability theorem (P6), which proves the checkpoint
  and recovery machines that this item changes.
  Done when: reopen time does not grow with the data (a test), a scan of
  a table larger than the buffer pool keeps a bounded number of leaves in
  memory (a test counts them), and the crash tests pass with a buffer pool
  smaller than the data.
- **Vectorized execution.** Scans, filters, expressions and aggregation
  work on typed column batches taken from the PAX leaves, with selection
  vectors, instead of a `Value` per row: today each expression tree is
  interpreted per row and `to_value` copies text. Kernels are plain loops
  that the compiler vectorizes. They keep today's contracts (`select`
  equals `select_spec`, aggregation equals the group spec), so no caller's
  proof changes. A batch in which any lane fails re-runs on the verified
  per-row path, so the vector proof covers only the case without errors,
  and the first error in row order, LIMIT and short-circuit stay exact.
  AND and OR evaluate their right side only on the lanes the left side
  leaves open, so guards like `x <> 0 AND y / x > 1` do not fall back. A small group domain
  uses direct indexing instead of hashing. Join output keeps the column
  layout, so `Source::Leaves` and `Source::Rows` become one shape. One
  candidate trusted line: a slice read without a bounds check whose
  `requires` (index in range) Verus proves at every call.
  Done when: at 20M rows on the scoreboard, scan + filter + aggregate and
  GROUP BY over 1000 groups are within 2× of DuckDB (17× and 55× behind
  on 2026-12-07), with every new kernel verified.
- **Liveness of the engine.** Move the protocol bookkeeping of `commit.rs`
  (pending epoch states and replies, the published head, which checkpoint
  run serves a request) into `engine::Engine` as tickets. Prove that every
  open ticket has an owner (a lane whose queue holds it, or the list of
  answers a failed engine hands out), and that while a ticket is open, its
  owner's next call is not `Idle` and a ranking measure decreases with
  each call. With fair lanes, every caller is answered. The glue only
  delivers the answers the engine returns.
  After: End-to-end durability theorem (P6), which changes `engine.rs`.
  Done when: the two lemmas are proven, each line of `checks/waits.txt`
  names the ticket and lemma that answer it, and the trust ledger's
  liveness entry lists only scheduling fairness, I/O calls that return,
  and the wait loops in `commit.rs`.
- **Point lookups at scale.** A prepared point lookup on one thread falls
  from 1.23M per second at 1M rows to 639K at 20M rows (one run on a
  loaded machine): cache misses probably dominate. Wider inner nodes, a faster search in a leaf, prefetching for
  batched lookups, and no allocation per lookup.
  Done when: at least 2M lookups per second on one thread at 20M rows,
  with zero allocations per lookup (the ratchet gates both).
- **Pipelined commits.** A connection waits for one sync per
  transaction, so 8 writers reach 965 durable commits per second (4.9K
  with barrier syncs). `Connection::commit_pending` lets a writer keep
  many commits in flight, so one group commit covers them all; the bench
  does not use it yet. Try io_uring and a preallocated log on Linux.
  Done when: 8 writers reach at least 20K durable commits per second with
  full syncs, and the crash tests cover handles that are in flight at the
  crash.

## Later

- **Join planner obligations.** Prove that the planner's conjunct split, key
  selection and column types meet `theorem_planner_join_refines`'
  hypotheses, and that pushdown of total conjuncts into scans and between
  join steps is sound (prose today).
- **Glue invariants in the types.** Replace the `expect`/`unreachable!`
  invariants left in the glue (`"catalog and trees agree"` and
  `"table exists"` in `txn.rs`, `"scan_source yields leaves"` in
  `sql/dml.rs`, `"two or more tables"` in `sql/join.rs`) with
  constructions that cannot fail.
- **Lower the glue ratchet.** Drive the counts in `checks/ratchet.txt`
  (`unwrap`, indexing, unchecked arithmetic, `as` casts) toward zero, mostly
  by moving logic into verified kernels.
- **Morsel parallelism.** Any LIMIT makes the scan sequential: run
  ordered morsels in parallel and stop early. Tune the morsel constants
  (`MORSEL_SLICES`, `MORSEL_ROWS`, `PAR_MIN_ROWS`) on more than one
  machine.
- **Spill to storage.** When a query's hash tables or sorts exceed its
  budget, spill them instead of failing, as DuckDB does (Kuiper et al.,
  "Robust External Hash Aggregation in the Solid State Age", ICDE 2024;
  "Saving Private Hash Join", VLDB 2025). One pool, sized in bytes, holds
  table pages and query pages. Query intermediates live in fixed-size
  pages that go to a temporary file as they are: they address their
  variable-size data by offset, not by pointer, so a spill needs no
  serialization. The pool evicts clean table pages first, then the query
  pages of the partitions needed last. Joins and aggregations partition by
  hash radix and keep as many partitions in memory as fit, so only the
  excess goes to storage and the cost grows with it, with no cliff. Needs
  Pool budget in bytes and Query state under the budget first.
- **Two conventions as checks.** `checks/` rules that (a) the engine names
  `clank_store::Tree` only in the alias `state::Table` (the type system
  already keeps every table operation on the `Storage` trait), and (b)
  verified crates grow vectors on query paths only through
  `try_push`/`try_reserve`, so a new kernel cannot bring back an aborting
  `push`. The group path still calls the aborting `morsel_bounds`
  (`group.rs`); switch it to `morsel_bounds_in` first.
- **Byte compare as fast as memcmp.** With the verified `bytes_cmp_exec`,
  `sort_unstable_by` on 100k distinct text keys takes 1.6 to 2.1 times as
  long as with `memcmp`. Inlined, the last compare is a branch that
  mispredicts; the result of the opaque `memcmp` call stays data. ORDER BY
  on 1M rows is within noise, because memory traffic bounds that sort.
- **Query state and writes under the budget.** Rows (`Vec<Value>`), text
  payloads, the aggregation driver's tables and `par_map`'s result list
  come from the global allocator (the driver also grows them infallibly),
  so the budget counts collection spines, not row contents. Give rows, the
  aggregation driver and `par_map` the statement's allocator, and make
  `Column::get` and `concat_bytes` fallible. Charge the UPDATE change list
  and the transaction write buffer to the transaction budget. `Arc`
  control blocks stay global until `Arc::new_in` is stable. Then let a
  transaction take database budget in chunks and keep the rest locally,
  so a database limit does not make concurrent statements contend on one
  counter (see Memory limits, Cost, in DESIGN.md).
- **Contracts that say which errors occur.** Most exec contracts hold
  only on success (`r matches Ok(..) ==> ..`), so a backend that fails
  every call meets them. Give `Storage`, `Pages` and the durability
  machines error contracts: an error names its source (the allocator, a
  page read, an I/O call), and a call whose sources all succeed succeeds.
  `checks/partial.txt` lists these functions with the errors each can
  return; each one fixed is a line removed.
  Done when: every exec method of `Storage` and `Pages` ensures which
  errors it can return, `Tree` proves it, and their lines are gone from
  `checks/partial.txt`.
- **In-doubt commits.** An epoch whose log write is durable but whose
  acknowledgment fails (a lane dies after the publish) returns an error,
  although the commit survives a restart. A caller that retries it
  commits twice. Return a distinct error for this case, so the caller
  knows the outcome is unknown. Done when: the simulator counts the case
  and checks that each such epoch is either applied once after recovery
  or reported as in doubt, never as failed.
- **Top-k for ORDER BY with LIMIT.** Keep the best `LIMIT + OFFSET` rows in
  a bounded heap instead of sorting all rows. Today such a query sorts every
  row and can exceed a small statement budget.
- **Model-check the thread driver.** The simulator steps the lanes in one
  thread, so the threaded driver's condition variables (lost or missed
  wakeups) are tested only by the threaded tests. Run the commit driver
  under a model checker for Rust concurrency (shuttle or loom).
- **Barrier sync as a lemma.** Prove over `DiskM` the argument in DESIGN.md
  that a power loss under `SyncMode::Barrier` leaves a disk that a crash
  under `Full` could leave.
- **Witnesses for the theorems.** For each top-level theorem, a lemma that
  its hypotheses hold for some nontrivial input, so that no theorem is
  vacuously true.
- **One value order.** Prove that `val_cmp` and `val_lt` define the same
  order (today they are linked only for equality).
- **Machine size bounds.** The engine machine buffers at most a configured
  number of bytes (the writer applies backpressure to commits), and
  recovery replays a log of any size in bounded memory (a chunked
  `recover`). Needs the End-to-end durability theorem (P6) first.
  Done when: both bounds are proven, and a test recovers a log larger than
  the bound.
- **Pool budget in bytes.** The buffer pool counts leaves
  (`Options::pool_pages`), not bytes, and its frames and decoded leaves
  come from the global allocator. Size the pool in bytes and charge its
  frames to the database budget.
- **Compressed leaves.** Lightweight compression of PAX columns, as
  DuckDB does: bit-packing and frame-of-reference for integers,
  dictionaries and FSST for text, ALP for floats. The vector kernels read
  the compressed form, so scans move fewer bytes.
- **Faster joins.** TPC-H-style Q3, a join of three tables, takes 2.1
  times as long on ClankDB as on SQLite and 23 times as long as on DuckDB
  (the scoreboard, 2026-12-07). Find where the time goes (Callgrind on
  the perf gate's `tpch_q3`) before choosing a fix.
- **ClickBench SQL.** The 15 ClickBench queries that ClankDB rejects need
  AVG (Q3, Q4, Q10, Q28, Q31 to Q33), LIKE with a substring kernel (Q21
  to Q24), `length` (Q28), `strftime` (Q19, Q43), CASE (Q40), GROUP BY
  on an output alias (Q19, Q29, Q40) and REGEXP_REPLACE (Q29, which Turso
  also skips). Done when: all queries but Q29 run on the scoreboard, and
  their results equal SQLite's.
