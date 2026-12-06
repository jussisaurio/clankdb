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
  the commit history that holds every acknowledged epoch. The lift is
  proven (`Engine::lemma_lift`: over every interleaving of the two lanes'
  IO, the real disk simulates each machine's ghost disk, given
  `fresh_start`). Open: that recovery leaves `fresh_start` (no log
  generation above the writer's, no checkpoint above the superblock's;
  needs `DiskM` to tie a listing to the directory, and recovery to remove
  every listed checkpoint above the superblock's and sync the directory
  before `Recovered`), log GC through checkpoint plus recovery,
  crash images of the real disk from `lifted`, and that frames carry the
  committer's payloads.
  Owner: durability agent.
  Done when: Theorem 1 in DESIGN.md has no open part except the stated
  environment assumptions.

## Next

- **Shadow-paging checkpoints.** A checkpoint writes the paged tree's
  dirty pages, then a superblock that names the root. Open reads the root
  and does not load or replay the data. A page is reused only after a newer
  checkpoint is durable and no open snapshot reads it. Inner nodes move
  into pages too; the page file stops being only a cache.
  After: End-to-end durability theorem (P6), which proves the checkpoint
  and recovery machines that this item changes.
  Done when: reopen time does not grow with the data (a test), and the
  crash tests pass with a buffer pool smaller than the data.
- **Machine size bounds.** The engine machine buffers at most a configured
  number of bytes (the writer applies backpressure to commits), and
  recovery replays a log of any size in bounded memory (a chunked
  `recover`).
  After: End-to-end durability theorem (P6).
  Done when: both bounds are proven, and a test recovers a log larger than
  the bound.
- **Prepared plans.** Cache the bound plan per SQL text and substitute
  parameters. About 45% of range-sum time is allocation in bind and plan.
  Done when: a repeated parameterized query does not bind or plan again.

## Later

- **Parallel SELECT proof.** Prove `project`'s morsel split and the join's
  morsel-parallel probe with `par_map`, as `group` does (`concat_ordered`
  is prose today; `lemma_join_split` is the spec side for joins).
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
- **Vectorized expressions.** Evaluate column batches over the PAX leaf
  layout, with a verified refinement to the per-row `eval`. Today each
  expression tree is interpreted per row, and `to_value` copies text.
- **One source shape.** `Source::Leaves` and `Source::Rows` need separate
  code in every operator, and join output loses the columnar layout.
- **LIMIT with parallelism.** Any LIMIT makes the scan sequential. Run
  ordered morsels in parallel and stop early.
- **Tune the morsel constants** (`MORSEL_SLICES`, `MORSEL_ROWS`,
  `PAR_MIN_ROWS`) on more than one machine.
- **Bulk load.** A fast path for append-only sorted runs in the transaction
  buffer: encode log records directly from the operations and build leaves
  in bulk. Bulk load runs at about half of SQLite's speed.
- **Spill to storage.** When a query exceeds its memory budget, spill hash
  tables and sorts to the paged backend instead of failing.
- **Two conventions as checks.** `checks/` rules that (a) the engine names
  `clank_store::Tree` only in the alias `state::Table` (the type system
  already keeps every table operation on the `Storage` trait), and (b)
  verified crates grow vectors on query paths only through
  `try_push`/`try_reserve`, so a new kernel cannot bring back an aborting
  `push`.
- **Byte compare as fast as memcmp.** With the verified `bytes_cmp_exec`,
  `sort_unstable_by` on 100k distinct text keys takes 1.6 to 2.1 times as
  long as with `memcmp`. Inlined, the last compare is a branch that
  mispredicts; the result of the opaque `memcmp` call stays data. ORDER BY
  on 1M rows is within noise, because memory traffic bounds that sort.
- **Query state under the budget.** Rows (`Vec<Value>`), text payloads
  and the aggregation driver's tables come from the global allocator (the
  driver also grows them infallibly), so the budget counts collection
  spines, not row contents. Give rows and the
  aggregation driver the statement's allocator, and make `Column::get` and
  `concat_bytes` fallible. `Arc` control blocks stay global until
  `Arc::new_in` is stable.
- **Chunked database charges.** A transaction takes database budget in
  chunks and keeps the rest locally, so a database limit does not make
  concurrent statements contend on one counter (see Memory limits, Cost,
  in DESIGN.md).
- **Writes under the budget.** Charge the UPDATE change list and the
  transaction write buffer to the transaction budget.
- **Top-k for ORDER BY with LIMIT.** Keep the best `LIMIT + OFFSET` rows in
  a bounded heap instead of sorting all rows. Today such a query sorts every
  row and can exceed a small statement budget.
- **Concurrent clients in the simulator.** Each simulated connection
  waits for its own commit, so an epoch holds one transaction. Let a
  commit return a pending handle, so the simulator also covers batches of
  several transactions and conflicts within one batch.
- **I/O errors without a crash in the simulator.** Inject single failed
  writes, syncs and creates on a live database (not only power cuts), and
  check that the database stops cleanly and recovers.
- **Pool budget in bytes.** The buffer pool counts leaves
  (`Options::pool_pages`), not bytes, and its frames and decoded leaves
  come from the global allocator. Size the pool in bytes and charge its
  frames to the database budget.
- **Engine bookkeeping in the proof.** Move the pending epoch states and
  replies, and which checkpoint run serves an explicit request, into
  `engine::Engine` with ensures, so `commit.rs` keeps no protocol state.
