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

Area: memory
After: column-batches
Done when: a test shows that rows, text payloads, the aggregation tables
and a transaction's write buffer count against the budget, and that a
statement over its budget fails with `OutOfMemory` instead of aborting.
