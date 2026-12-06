# Backlog

Work that is known but not done, in rough priority order. The trust ledger
in DESIGN.md lists what is unverified. This file lists what to do about it,
and other open work. Remove an item when it is done; the commit that does
the work also deletes it here.

## Verification: shrink the glue

- **One verified grouped aggregation driver.** Aggregation runs on three
  paths today: the glue paths for plain aggregates and for DISTINCT, and the
  verified `scalar` driver for aggregation without GROUP BY. Generalize
  `scalar` to grouping, so that a query without GROUP BY is one group. Also
  bring DISTINCT aggregates into it. The `contains_key`/`insert`/`get_mut`
  sequence (two or three hashes per row) then becomes one entry lookup.
- **One value order.** ORDER BY and the group-output order use `total_cmp`
  and `rows_cmp` in `query.rs`, which are unverified. MIN/MAX use the
  verified `val_lt`. Derive the sort comparator from `val_lt_exec`, with a
  proven `Ordering`.
- **Parallel SELECT.** Prove `project`'s morsel split with `par_map`, as
  `scalar` does (`concat_ordered` is prose today).
- **Glue invariants in the types.** Replace
  `unreachable!("states of one plan have the same shape")` and
  `expect("inserted above")` with constructions that cannot fail.
- **Durability state machines** (agent running): sans-I/O log writer,
  checkpointer and recovery machines, so that `durability.rs` and the
  `clank-log` thread become thin drivers. Then fix the doc-list indentation
  warnings in `durability.rs`.
- **Committer machine** (after the durability merge). `Committer` in
  `commit.rs` still mixes its decisions with channel I/O: where a batch
  ends, sealing pending jobs before a rotation or shutdown, poison checks,
  the epoch record, the head state and history pruning. Make it a sans-I/O
  machine with a proven rule: a rotation seals every earlier commit into the
  old generation.
- **Engine composition.** No single machine owns the rule "checkpoint `g`
  holds the state at the rotation boundary, and logs `>= g` hold everything
  after it". Today `Core::checkpoint` holds a mutex across a rotation round
  trip to the committer. The `log_bytes` threshold and the nudge channel in
  `lib.rs` decide when to checkpoint. Compose committer, writer and
  checkpointer into one machine that owns this sequence and the trigger
  policy. Then each thread only pumps events, and a deterministic simulator
  can run the whole engine from one seed on one thread, crash points
  included.
- **Time as an input.** `EpochSignal::wait_published` (Condvar and
  `Instant` deadline) is the only clock in the engine. Only liveness uses it
  (a retry after a conflict waits until it can see the winning write). Give
  it to the driver as a timer event.
- **Join and DISTINCT kernels** (agent running): verify
  `clank-exec::join`, `distinct_rows` and `pred_total`.

## Execution

- **Vectorized expressions.** The executor interprets each expression tree
  once per row, and `to_value` copies text for every row. Evaluate column
  batches over the PAX leaf layout, and keep a verified refinement to the
  per-row `eval`.
- **One source shape.** `Source::Leaves` and `Source::Rows` need separate
  code in every operator, and join output loses the columnar layout.
  Materialize join output into columnar batches, or abstract the scan behind
  one verified row-source interface.
- **Prepared plans.** Parameters bind as literals, so every execution plans
  again; only parsing is cached. Cache the bound plan per SQL text and
  substitute parameters. Profile: about 45% of range-sum time is per-query
  allocation in bind and plan.
- **LIMIT with parallelism.** Any LIMIT makes the whole scan sequential. Run
  ordered morsels in parallel and stop early.
- **Tune the morsel constants** (`MORSEL_SLICES`, `MORSEL_ROWS`,
  `PAR_MIN_ROWS`) on more than one machine.

## Storage and write path

- **Bulk load** (after the durability merge): add a fast path for
  append-only sorted runs in the transaction buffer, encode log records
  directly from the operations, and build leaves in bulk. Bulk load runs at
  about half of SQLite's speed today.

## Housekeeping

- `cargo fmt --check` fails in the `clank` crate.
- Update the benchmark table in DESIGN.md after the agent merges.
