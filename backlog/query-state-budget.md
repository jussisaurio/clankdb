# Query state and writes under the budget

Rows (`Vec<Value>`), text payloads, the aggregation driver's tables and
`par_map`'s result list come from the global allocator (the driver also
grows them infallibly), so the budget counts collection spines, not row
contents. Give rows, the aggregation driver and `par_map` the
statement's allocator, and make `Column::get` and `concat_bytes`
fallible. Charge the UPDATE change list and the transaction write buffer
to the transaction budget. `Arc` control blocks stay global until
the allocator API of `Arc` is stable. Then let a transaction take database budget in
chunks and keep the rest locally, so a database limit does not make
concurrent statements contend on one counter (see Memory limits, Cost,
in DESIGN.md).

Parallel aggregation can hold a prefix table plus one partial table per
worker during a multi-window scan. Each can hold the same wide keys.
SQL uses one table under finite budgets and for multi-window DISTINCT.
Meter the outer group array, then key and hash arrays including both
generations during rehash. Inject refusal at each allocation and check
full refunds on errors. Track payloads and nested DISTINCT sets separately.
Before enabling partials under finite limits, charge them together. A stress case for the budget is
614,400 rows grouped by 2,048 repeating 128-byte keys with
`count(DISTINCT id % 127)`. Measure peak resident bytes and elapsed time
with 16 and 512 pages per window and one and eight workers. Also cover
single-window and materialized inputs, each capped at one partial per worker.

A smaller reproducer on 59fe137 groups 20,000 distinct 35-byte text
names, replacing every 61st with NULL and every remaining 53rd with
empty text. Filter with `name <> ''`, group by name, order by count
descending and take ten. At 64 KiB the query reached 4,775,132 extra
live Rust heap bytes before refusal. At 1 MiB it succeeded with the
same peak. A metered offset arena prototype refused at 79,365 bytes
with the smaller budget and also refused at 1 MiB. Track peak live
allocation separately from metered bytes. Correct accounting will
need a spill path to keep serving large groups under small budgets.

Batched join aggregation removes the previous left-vector refusal.
Include a large probe with `count(DISTINCT l.id)` against one matching
build row. The set can now grow to the whole probe cardinality, even
when only one leaf of the probe is projected at a time.

Area: memory
After: column-batches
Done when: a test shows that rows, text payloads, the aggregation tables
and a transaction's write buffer count against the budget, and that a
statement over its budget fails with `OutOfMemory` instead of aborting.
