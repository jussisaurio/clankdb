# Byte keys at the cost of word keys

Byte keys (`Key`: a word or a byte string) replaced the `i64` row key in
every layer. A leaf keeps its byte keys in one buffer and an array of
ends (`BKeys`), a key leaves it as a borrowed `KeyRef`, and `bytes_less`
compares eight bytes at a time. The perf gate still counts more than
with word keys:

* `tpcc` (composite primary keys): 99,055,306 instructions and 163,941
  allocations. The same transactions on keys packed in one integer took
  68,906,034 and 113,334. Of the 30.1M instructions over, 14.1M are
  malloc and free, 3.2M memcpy, 2.8M `push_be` and 2.4M `BKeys::lower`.
  Of the 50,607 allocations over, about 10K are in the store: the first
  and last key of each flushed leaf and the `Arc` that holds them (5,943;
  the page header decides these, `backlog/pages-are-the-truth.md`),
  `plan_bkeys` (3,966), `row_has_key` (1,618) and the inner nodes'
  `mins` (1,318). About 40K are outside it, one or more a statement:
  the binder (about 12K), the key ranges of `keyrange` (about 7.6K),
  `build_int` (7,202), `TableDef::key_def` (2,536), `validate` (2,536),
  `Indexed::apply` (about 1.9K), `coalesce` (1,502) and `note_key`
  (1,218). An allocation and its free cost about 280 instructions here.
* Tables keyed by one INTEGER keep word keys, searched in place and
  built without encoding, but `load` (106,966,091), `reopen` (47,155,852)
  and `range` (10,210,796) count more than before byte keys. Measured
  before the leaf buffer, against the commit before byte keys: each
  compare of two keys matches two tags (`key_less`, `key_same`, about
  0.3M a workload in each of `validate_batch`, `merge_union`,
  `ops_valid`, `merge_plan`, `OpRuns::push` and `Tables::apply_parts`);
  `KeyOp` and `KeyRange` grew (a `Key` is 24 bytes, an `i64` 8), so
  `into_parts` moves larger ops (+0.3M in reopen) and a read-set range is
  56 bytes (was 24); the log codec parses a key tag per op (`parse_key`,
  +0.5M in reopen); `ops_pk_ok` builds and compares each row's key;
  recording a read of a word key clones it and computes its successor
  (`note_key`, `point_hi`, about 30 instructions a row in load).

What to do: keys borrowed (`KeyRef`) wherever a key is not kept, in the
binder, `keyrange`, `validate` and `Indexed::apply`; one reused buffer
for the keys a statement builds; a word path in `ops_pk_ok` and the read
set (`note_read` on two words); a batch whose keys are all words carried
as words (`KeyOp` over `u64` behind the same view); a smaller
`KeyRange`; and compares that test the key shapes once a batch, not once
a key. The binder and `keyrange` are on the query path that
`backlog/plan-in-glue.md` changes: change them after it lands, or only
on the paths it does not change (the DML statements).

Area: storage
Done when: the perf gate's `tpcc` counts at most 1.25 times the
instructions with word keys (at most 86,132,542) and at most 10% more
allocations (at most 124,667); and `load`, `reopen` and `range` count at
most the instructions of their lines before byte keys (on main at
4997694: 101,348,718, 43,771,478 and 10,018,771).
