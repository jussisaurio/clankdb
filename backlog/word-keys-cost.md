# Word keys at the cost of integer keys

Byte keys (`Key`: a word or a byte string) replaced the `i64` row key in
every layer. A table keyed by one INTEGER keeps word keys, searched in
place (`Keys::lower_bound`) and built without encoding (`KeyDef::key_of`),
but the perf gate still counts more instructions than with `i64` keys
(the commit that brought byte keys raised these lines by hand): load
+5.6%, reopen +7.2%, range +4.5%, ycsb_a +1.7%, ycsb_b +1.6%, tpcc +1.0%.
Callgrind against the commit before:

* Each compare of two keys matches two tags (`key_less`, `key_same`): in
  `validate_batch`, `merge_union`, `ops_valid`, `merge_plan`,
  `OpRuns::push` and `Tables::apply_parts`, about 0.3M instructions a
  workload each in load.
* `KeyOp` and `KeyRange` grew (a `Key` is 24 bytes, an `i64` 8):
  `into_parts` (the log codec) moves the larger ops (+0.3M in reopen),
  and a range of the read set is 56 bytes (was 24).
* In range, the whole rise is glibc's: with the new sizes of leaves and
  keys, `bind::lower` and `grp_new` get their allocations from the slow
  path (`_int_malloc`, `malloc_consolidate`: +0.5M).
* `ops_pk_ok` builds the key of each row and compares it (30
  instructions a row; the check in `Keyed::apply_checked` it replaced
  was 18).
* The log codec parses a key tag per op (`parse_key`, +0.5M in reopen).
* Recording a read of a word key clones it and computes its successor
  (`note_key`, `point_hi`): about 30 instructions a row in load.

What to do: a word path in `ops_pk_ok` and in the read set (`note_read`
on two words), a batch whose keys are all words carried as words
(`KeyOp` over `u64` behind the same view), a smaller `KeyRange`, and
compares that test the shapes once per batch rather than per key.

Area: storage
Done when: the perf gate's `load`, `reopen`, `range`, `ycsb_a` and
`ycsb_b` count at most the instructions of their `checks/perf.txt` lines
before byte keys (on main at 4997694: 101,348,718, 43,771,478,
10,018,771, 346,051,406 and 52,025,921).
