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

- **Detect a corrupt record in the synced log.** Recovery takes a bad
  block in the synced part of the last log generation with records for
  the torn tail of a crash. It cuts the log there and opens without an
  error, so the acknowledged commits after the block are lost (DESIGN.md,
  Corrupt reads). Recovery needs a durable mark of how far the log was
  synced that is not in the bad block. A block header field with the
  synced log length when the block was written catches a bad block before
  the last synced batch at no cost. The last batch needs a mark written
  after its sync, or a trust line.
  Owner: durability agent (then the manifest rollback).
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
  Owner: durability agent (after the corrupt log record).
  Done when: `manifest_rollback_keeps_the_newer_checkpoint` runs by
  default, and the simulator no longer accepts a database that cannot be
  opened after a rollback.
- **Vector scan within 2× of DuckDB.** The vector path (`clank_exec::vector`)
  brought GROUP BY over 1000 groups at 20M rows from 844 ms to 77.3 ms
  (DuckDB 78.7 ms), but scan + filter + aggregate only from 60.2 ms to
  30.7 ms (DuckDB 12.9 ms; medians of three runs on 2026-12-07). The
  batch fold walks every lane and, for each lane the WHERE mask keeps,
  finds the group and updates every aggregate (`tbl_lane_exec`). Fold
  over a selection vector of the kept lanes instead, one aggregate at a
  time, so a scalar SUM is a plain loop. Each
  kernel also zero-fills and returns a new 2.5 KB lane array: write into
  lane arrays that the scan reuses from batch to batch.
  Owner: vector-scan agent.
  Done when: at 20M rows on the scoreboard, scan + filter + aggregate is
  within 2× of DuckDB, with every new kernel verified.

## Next

- **A failed sync leaves the file unknown.** The disk model says a failed
  operation has no effect (`model.rs`, and the environment assumptions in
  DESIGN.md). On Linux a failed fsync can drop dirty pages or mark them
  clean while the page cache still holds them (PostgreSQL's fsyncgate,
  2018): a reopen in the same boot reads bytes that never reached the
  device, and recovery's `Sync` of a file it has only read returns
  success without writing them. Model a failed write or sync as leaving
  the file's unsynced range unknown, both what later reads return and what
  a power loss keeps, and make recovery write again, then sync, every
  block it relies on that it did not write itself since the open.
  After: the two durability items in Now.
  Done when: `DiskM` models it, `theorem_durable` holds with the
  assumption gone from the trust ledger, and the simulator injects a
  failed sync that keeps the page-cache bytes and then reopens in the same
  boot.
- **Recovery's replay rebuilds the committed state.** Theorem 1 stops at
  the records recovery hands out; `apply_parts`, which replays them into
  the tables, is glue. Move replay into a verified crate, with an
  `ensures` that the tables after replay are the state the committed
  writes give, epoch by epoch, and connect it to `theorem_durable`'s
  records. The checkpoint side (`checkpoint_image`) goes with
  Shadow-paging checkpoints, which replaces it.
  Done when: the glue replays only through the verified function, and the
  Theorem 1 row in DESIGN.md reaches the table state for the log.
- **Covers that check what they claim.** The lint accepts a cover in
  `checks/hypotheses.txt` when its name exists (`hyp::cover_errors`): a
  `test` cover needs only a test of that name, a `check` cover only a
  function of that name, a `design` cover only a heading. Run each `test`
  cover's test under coverage and fail unless it executes the line of the
  guarded call. Fail a `check` cover unless the check is called in the
  same function, on every path, before the guarded call (or make it a
  checked type). Count the `design` covers in a ratchet that only goes
  down.
  Done when: the three rules run in `cargo xtask lint` or CI, and every
  current cover passes them or is replaced.
- **Shadow-paging checkpoints.** A checkpoint writes the paged tree's
  dirty pages, then a superblock that names the root. Open reads the root
  and does not load or replay the data. A page is reused only after a newer
  checkpoint is durable and no open snapshot reads it. Inner nodes move
  into pages too; the page file stops being only a cache.
  Done when: reopen time does not grow with the data (a test), a scan of
  a table larger than the buffer pool keeps a bounded number of leaves in
  memory (a test counts them), the crash tests pass with a buffer pool
  smaller than the data, and it is proven that the tree an open reads is
  the committed state at the checkpoint's epoch (no `checkpoint_image`
  glue left).
- **Liveness of the engine.** Move the protocol bookkeeping of `commit.rs`
  (pending epoch states and replies, the published head, which checkpoint
  run serves a request) into `engine::Engine` as tickets. Prove that every
  open ticket has an owner (a lane whose queue holds it, or the list of
  answers a failed engine hands out), and that while a ticket is open, its
  owner's next call is not `Idle` and a ranking measure decreases with
  each call. With fair lanes, every caller is answered. The glue only
  delivers the answers the engine returns. Also prove that a recovery run
  ends (a ranking measure on the recovery machine).
  Done when: the two lemmas and the recovery measure are proven, each
  line of `checks/waits.txt` names the ticket and lemma that answer it,
  and the trust ledger's liveness entry lists only scheduling fairness,
  I/O calls that return, and the wait loops in `commit.rs`.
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
  constructions that cannot fail. Make `LeafSlice::leaf` private, with
  accessors bounded by `start..end`: the glue reads rows through the
  public `Arc<Leaf>` (`durability.rs`, `sql/dml.rs`), and nothing stops a
  read outside the slice, which the read set does not record.
- **Lower the glue ratchet.** Drive the counts in `checks/ratchet.txt`
  (`unwrap`, indexing, unchecked arithmetic, `as` casts) toward zero, mostly
  by moving logic into verified kernels.
- **Morsel parallelism.** Any LIMIT makes the scan sequential: run
  ordered morsels in parallel and stop early. Tune the morsel constants
  (`MORSEL_SLICES`, `MORSEL_ROWS`, `PAR_MIN_ROWS`,
  `AGG_MORSELS_PER_THREAD`) on more than one machine. The morsel tables of
  an aggregation merge one after another on one thread, which bounds
  GROUP BY over many groups: merge them in parallel, one hash partition of
  the keys per thread (`lemma_group_merge` per partition).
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
  return; each one fixed is a line removed. The lint finds these
  contracts by their text, so a failure clause that says only that the
  state is unchanged (`r is None ==> out unchanged`, about eight today,
  such as `pool.rs` and `committer.rs`) passes it, yet a body that always
  fails meets it. Check by mutation instead: replace each body that
  returns a `Result` or `Option` with one that always fails, and list
  each function whose contract still verifies.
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
- **One value order.** Prove that `val_cmp` and `val_lt` define the same
  order (today they are linked only for equality).
- **Machine size bounds.** The engine machine buffers at most a configured
  number of bytes (the writer applies backpressure to commits), and
  recovery replays a log of any size in bounded memory (a chunked
  `recover`).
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
  the perf gate's `tpch_q3`) before choosing a fix. Split from Vectorized
  execution: join output keeps the column layout, so `Source::Leaves` and
  `Source::Rows` become one shape and the vector path (`clank_exec::vector`)
  runs WHERE and aggregation over join output too.
  Done when: Q3 is within 2× of DuckDB at the scoreboard's size, and an
  aggregation over a join runs the vector kernels (a test).
- **ClickBench SQL.** The 15 ClickBench queries that ClankDB rejects need
  AVG (Q3, Q4, Q10, Q28, Q31 to Q33), LIKE with a substring kernel (Q21
  to Q24), `length` (Q28), `strftime` (Q19, Q43), CASE (Q40), GROUP BY
  on an output alias (Q19, Q29, Q40) and REGEXP_REPLACE (Q29, which Turso
  also skips). Done when: all queries but Q29 run on the scoreboard, and
  their results equal SQLite's.
- **Proof headroom.** In the gate image, `filter_morsels` uses 85% of
  Z3's default resource limit, `lemma_apply_split` 57% and `lemma_logs`
  52% (`target/verify/rlimit.txt`). A new definition in a module moved one
  count there 2.2x, so an unrelated change to these modules can push them
  over the limit. Split them into lemmas, as `lemma_tinv` was split
  (21.2M to at most 6.5M). Done when: no function uses more than a third
  of the limit.
