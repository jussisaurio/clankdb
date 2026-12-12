# ClankDB design

ClankDB is an in-process SQL database built proof-first: the semantics of
every core component is a Verus specification, the code is proven to compute
it, and everything that is *not* proven is listed in the trust ledger at the
end of this document. Performance comes from the same structure: immutable
columnar snapshots, deterministic batch commit, morsel parallelism, and
optimizations that are admitted only with a theorem (or, in the glue, a
stated argument) that they preserve results.

The bar is both halves at once: proof-first, and the fastest in-process
database in the world. On each workload ClankDB is measured against the
fastest in-process engine for it (DuckDB for analytics, SQLite for
transactions; see Benchmarks), and a workload where it is behind is a
backlog item.

## Principles

1. **The spec is the semantics.** SQL scalar semantics is the spec function
   `eval` (three-valued logic, AND/OR that a decisive operand decides even
   when the other fails, checked arithmetic, strict typing), which refines
   the spec's `ev` (Q1). Table semantics is `apply_ops` over strictly sorted
   `(key, row)` sequences. Commit semantics is `decisions`. Exec code is
   proven to compute these; there is no second, informal definition.
2. **Small verified kernels, thin glue.** The engine crate (`clank`) is
   unverified glue that only calls verified kernels. Where a kernel has a
   precondition the glue cannot prove, a verified *certifying check*
   establishes it at run time, inside verified code where it is cheap
   (`Keyed::apply_checked`: `ops_pk_ok` and `ops_valid`, then
   `Storage::apply`). Every precondition the glue still meets is listed,
   with what covers it, in `checks/hypotheses.txt`.
3. **One meaning for the tables.** Commit, log replay and checkpoint load
   use `Tables::apply_parts`, `ReplayTables::replay` and `ReplayTables::finish`
   in `clank-state`. They are verified against one spec in
   `clank_wal::tables`: `apply_log`, the tables that logged operations
   give, and `replay`, the tables that records give, epoch by epoch. The
   commit lane applies the parts of the record it logs, and
   `Payload::encode` proves that the record holds the parts' operations.
   Recovery hands the checkpoint and log operations in order to
   `ReplayTables::replay` and finalizes surviving indexes with `finish`. So the in-memory tables are the replay of
   the log, given that the glue applies each record once, in epoch order
   (trust ledger).
4. **Determinism.** Commit order is a pure function of arrival order
   (epoch-batched OCC). Parallel scans, filters, projections and join probes
   concatenate morsel results in input order, and each is proven equal to
   its sequential evaluation. Aggregates are order-independent (exact SUM
   that errors only if the final value is out of range; merging per-morsel
   group tables, DISTINCT included, is proven equal to the sequential fold).
   So results, including which error is reported, do not depend on
   scheduling.
5. **Optimizations carry theorems.** Restricting a scan to the extracted key
   range, and dropping the conjuncts that the range already decides, are
   proven not to change a successful result (`lemma_word_restricts` and
   `lemma_prefix_restricts`, then `lemma_restricts_select` and
   `lemma_restricts_group`). These need `pk_consistent`: each row's tree
   key is the encoding of its primary-key columns. That is the type
   invariant of a table version (`Keyed::inv`, Storage), which a run-time
   check per written row (one compare for an INTEGER key) keeps where
   write batches apply. So the
   range extraction that the glue calls, `scan_bounds`, has no precondition:
   it proves `restricts`, the premise of both refinement lemmas. Join
   keys and predicate pushdown follow one refinement rule (below). An
   optimized plan may succeed where the reference evaluation fails, never
   the reverse, and never with a different result. The rule applies to
   UPDATE and DELETE as well: their scans use the same key range.
6. **The environment is a stated predicate.** The crash model is the spec
   predicate `crash_ok`; recovery is proven correct for every disk image that
   satisfies it.

## Top-level theorems

The end state is four theorems about the whole engine. Each one composes
kernel theorems that exist today with proofs of the state machines that
drive them. The status is in brackets; BACKLOG.md has the plan, and
`backlog/` the items of work.

None of the four is one Verus statement about the running engine yet:

| Theorem | Stated in Verus | Connected to the running code |
|---|---|---|
| 1. Durability | yes, to the tables that the records recovery hands out give: `theorem_durable_tables`, over `DiskM`, every run of the engine machine and every crash image; they are the first recovery's tables with the submitted records applied, given that each checkpoint image gives the tables at its epoch (`images_hold`); one run meets all its hypotheses (`witness::witness_durable`) | the drivers that run the machines are glue; so are the loops that call the verified replay (recovery passes every accepted batch to `ReplayTables::replay` in order and finalizes indexes once; the commit lane applies each epoch with `Tables::apply_parts`, in order), `checkpoint_records`, and the catalog |
| 2. Serializability | yes, for the kernel: `theorem_serializable` over `decisions` | its hypothesis (read-set recording) is an argument in the trust ledger |
| 3. Query results | yes, from the plan to the result: `theorem_query_results`; a run of a plan that means the same as the query's body (`Planned::plan`), whose result refines the plan's meaning (`run_plan`), gives through OFFSET, LIMIT and the width an outcome `allowed` on the snapshot, for each permutation of the rows sorted by the ORDER BY keys; `run_query` meets the hypotheses, sorting with `sort_rows`, and one run meets them all (`witness_query_results`) | the glue does not run plans yet: binding, planning and the composition of kernels are glue, and so is its ORDER BY sort (std's `sort_by`, or rayon's `par_sort_by` from `PAR_MIN_ROWS` rows, with verified comparators) |
| 4. Resources | no: per kernel: the spec result or `OutOfMemory` | partial (Memory limits) |

Most contracts are partial: they say what holds if the call succeeds.
`Storage` methods may return any error, so a backend that fails every
call meets them. Recovery's contracts are partial too, but on a crash
image `theorem_durable` allows only the failures the disk does not cause
(`env_fail`: an I/O error or a missing file the driver reports, an epoch
past `u64::MAX`, a driver protocol error). The exec kernels return the
spec result or `OutOfMemory` and nothing else. That the engine makes
progress (a recovery run ends, a waiting caller is answered) is not
proven (liveness, in the trust ledger).

1. **Durability.** After any crash that `crash_ok` allows, recovery yields
   a prefix of the commit history that contains every acknowledged commit.
   [Proven for the kernels (`recover`, the superblock codec, framing), for
   each durability machine on its own (P1–P5 below), for the committer
   (P7) and for the engine machine that composes committer, writer and
   checkpointer (P8). Proven for the composition (P6,
   `Engine::lemma_lift`): in every order the two lanes' IO takes effect
   in, the real disk simulates each machine's ghost disk on the files it
   depends on, from a start disk with no newer log generation or
   checkpoint; recovery leaves such a disk, given a listing of the whole
   directory (`Recovery::finish`). Log garbage collection through
   checkpoint plus recovery is proven: every superblock the checkpointer
   requests, and the current one, cuts the sent epochs at its log
   generation and epoch, so the logs it drops hold only epochs it
   contains and replay from it starts at the right epoch
   (`Engine::lemma_gc`, with `Recovery::finish` for the start
   superblock). Crash images of the logs are proven: in every crash image
   of the real disk (`crash_disk`), each log generation from the current
   superblock's on survives, and wal's crash model admits it with at least
   its acknowledged payloads durable (`Engine::lemma_crash`). The frames
   carry the committed payloads: the writer's `i`-th frame is epoch
   `e0 + i + 1` with the `i`-th payload submitted (`Engine::lemma_safe`).
   Crash images of the manifest and the checkpoints are proven: in every
   crash image the manifest survives and names a superblock; each one it
   names is the start superblock or a requested one, with log generations
   from the current superblock's on, and its checkpoint survives as a
   crash image of a file that durably held exactly its image
   (`Engine::lemma_crash_ck`). Proven as one statement, to the records
   recovery hands out for replay (`theorem_durable`): take a recovery run
   on any disk, the engine machine started from what it left, any run of
   the engine and any interleaving of its two lanes' IO, and a crash image
   of the real disk after it; then a recovery run on that image fails only
   with `env_fail`, and if it recovers, to epoch `e`, every epoch the
   engine published or acknowledged is at most `e`, and the records it
   handed out are those of the first recovery followed by the submitted
   records through `e`, or the image of a checkpoint the engine requested
   followed by the submitted records from its epoch through `e`.
   `theorem_durable_tables` carries this to the tables, in the terms of
   `clank_wal::tables` (`tables_of`: the tables that records give, epoch
   by epoch, from no tables). The tables that the second recovery's
   records give are the tables of the first recovery's records with the
   submitted records through `e` applied (`replay`); or the tables of the
   checkpoint image with the submitted records from its epoch through `e`
   applied. If each checkpoint image the engine requested gives the
   tables at its epoch (`images_hold`), the first holds in both cases.
   What the glue hands the engine is a verified type: a `Payload` is the
   encoding of its record (`Payload::encode`), and each `ImagePart` is
   appended in order to form the requested image (`lemma_imgs_ok`). Its hypotheses are the
   environment assumptions and the driver obligations in the trust ledger
   (the results are `truthful`). They hold together:
   `witness::witness_durable` runs recovery on an empty in-memory
   directory, commits one epoch through the engine until it is
   acknowledged, takes a crash image, recovers from it, and applies
   `theorem_durable_tables` to that run. The replay itself is verified:
   `ReplayTables::replay` gives `apply_log` of its batch on success,
   and `Tables::apply_parts` makes the commit lane's tables `apply_log` of
   the parts' operations, the operations of the record that
   `Payload::encode` logs. The proven chain starts at a first recovery on
   any disk, the engine run after it and a crash image, and stops at three
   places, which are glue. First, the loops that call the verified replay:
   recovery hands the streamed checkpoint records and each log replay to
   `ReplayTables::replay` from `ReplayTables::empty()` and finishes the indexes, and the commit lane
   applies each epoch's parts to its tables with `Tables::apply_parts`, in
   epoch order, from the tables recovery left. Second, `images_hold`: that
   `checkpoint_records` writes records that give the tables at its epoch.
   Given these two, the tables after a recovery to epoch `e` are the tables
   the commit lane held at `e`. Third, the catalog (table names), which the
   same loops replay beside the tables.]
2. **Serializability.** The committed history equals `decisions` over the
   arrival order, and `theorem_serializable` holds for it. [Proven for the
   kernel. The read-set hypothesis is established by the glue. Its
   hypotheses hold together: `witness_serializable` meets them on a batch
   that reaches each outcome of `decisions`.]
3. **Query results.** A result equals the spec evaluation of its plan over
   the snapshot that the query reads. [Proven for scans, filters,
   projection and aggregation, GROUP BY and DISTINCT aggregates included.
   Stated from the plan to the result as `theorem_query_results`: a run
   of a plan that means the same as the query's body, whose result
   refines the plan's meaning (`run_plan`, over scans, filters, marks,
   projection, cross products, hash nodes, LEFT, semi and anti joins,
   aggregation and DISTINCT), sorted by the
   ORDER BY keys as a permutation of its rows, gives an outcome `allowed`
   on the snapshot. `run_query` sorts with `sort_rows`, a verified merge
   sort. Without ORDER BY, a projection at the top stops after OFFSET +
   LIMIT rows, which are then good rows of the meaning (`lim_ok`,
   `lemma_query_limited`). The glue does not run plans yet: binding and planning are glue.
   Its ORDER BY uses std's `sort_by`, or rayon's `par_sort_by` from
   `PAR_MIN_ROWS` rows, and the sort of groups into key order uses std's
   `sort_unstable_by`. Grouped LIMIT can also use `select_nth_unstable_by`.
   These algorithms are trusted; their comparators are
   verified, each proven to match a total order.]
4. **Resources.** The engine stays within its memory limit and never aborts
   on allocation failure: an over-budget query fails with an error.
   [Partial. The verified scan, filter, projection, join and DISTINCT
   kernels grow their collections only fallibly and are proven to return
   the spec result or `OutOfMemory`; the glue charges them to nested
   statement, transaction and database budgets (tested). Open: rows, text
   and aggregation state under the budget, the write path, and the bound
   itself (see Memory limits).]

## The storage and query cores

An outside review found six choices that fix the types the proofs are
written against: storage that works only
while the database fits in memory, a write that copies its whole leaf,
an `i64` as the only key, a query spec that fixes the physical plan, no
plan, and rows of boxed values between operators. This section is the
design that replaces them. It is the target: the code has the old
shapes, except where a part says it is built, and the sections after
this one describe the code as it is.
Principles 1, 4 and 5 change with the query core (Q1, Q2).

The spec types are in `clank_spec::keyenc` (keys) and `clank_spec::plan`
(the meaning of queries). They are definitions; the proofs are the work
of the items each part names.

### S1. Keys

Every tree, a table or an index, maps a byte-string key to a row, and
compares keys only as bytes (`bytes_lt`). The key of a tuple is the
concatenation of the encodings of its values (`enc_key`):

* INTEGER: the 8 big-endian bytes of x + 2^63.
* TEXT: each 0x00 byte as 0x00 0xFF, then 0x00 0x00. No encoding of a
  text is a proper prefix of another, so the next component cannot change
  the order that a text decides.
* REAL (Q4): the bits of the double, with the sign bit flipped for a
  positive value and all bits flipped for a negative one.
* A column that can hold NULL: the tag 0x00 for NULL, or 0x01 before the
  value. A NOT NULL column has no tag.
* DESC: every byte complemented, so NULL is first in ASC and last in DESC.

The obligations are `enc_keeps_order` (byte order is the order of the
tuples, `key_lt`) and `enc_injective`. The tree proofs know only bytes.

A table is keyed by the encoding of its primary key; a table without one
gets a hidden INTEGER row id. An index on the columns c is a tree keyed
by the encoding of c followed by the primary key, with an empty row: the
key finds the table row, and equal values of c need no special case. A
UNIQUE index is checked by the statement that writes: the range of the
encoding of c in the index holds no other key, and the range joins the
read set (S6).

In the spec, an entry becomes (bytes, row), a global key becomes (tree,
bytes), and a key range becomes a range of bytes.

Built: every layer keys by bytes (`Key`, `KeyDef`, `row_key`),
composite and TEXT primary keys work, and a table without one has a
hidden row id. Both obligations are proven (`proof_enc_keeps_order`,
`proof_enc_injective`). A `Key` is a word (`Key::W`, a `u64` whose 8
big-endian bytes are the key) or bytes (`Key::B`). A tree keyed by one
INTEGER NOT NULL ASC column holds only words (`word_key`), so its keys
compare, and a leaf stores them, as one integer each, as before; the
paths around them still cost more than with `i64` keys
(`backlog/byte-keys-cost.md`). Any other leaf holds its keys in one byte
buffer and an array of ends (`BKeys`, viewed as the sequence of key
strings), so a copy of the keys of a leaf is two allocations however
many they are. A key leaves a leaf as a borrowed slice (`KeyRef`), and a
search compares slices eight bytes at a time as big-endian words
(`bytes_less`). A predicate on one INTEGER key gives a range with
`split_key_range`, as before
(`lemma_word_restricts`); equality on the leading columns of any other
key gives a byte prefix (`lemma_prefix_restricts`). Secondary indexes
are built (S6).

### S2. Pages

The database file is pages, and the pages are the truth. A tree is
copy-on-write: inner nodes and leaves are pages, and a change writes new
pages up to a new root. No page that a durable superblock or an open
snapshot reaches is written. Space is allocated in 4 KiB units, in
extents of a power-of-two size, so a 64 KiB columnar leaf needs no second
page size. Each page has a checksum, its page number and its epoch, so a
torn or misplaced page fails to decode (`Corrupt`).

The meaning of a tree is a function of the pages, interp(pages, root),
the sorted sequence of entries it reaches. No ghost copy of the rows
exists beside the pages (VeriBetrKV does the same). The codec proves
decode(encode(p)) = p. The buffer pool is a cache of pages, and a scan
reads through it, so no operation needs a whole table in memory. Builds:
`backlog/pages-checkpoint.md` (pages and their codec) and
`backlog/pages-are-the-truth.md` (the buffer pool).

### S3. Leaves and deltas

A main leaf is columnar (PAX, as today), with at most 2048 rows and
64 KiB. Each leaf has a delta page: for each key changed since the last
merge, the latest operation (put a row or delete) and the epoch of the
change. A write in epoch e:

1. The commit lane finds the leaf of the key, in one descent.
2. The first write to a delta in an epoch copies the delta page and its
   path to the root. Later writes in the same epoch change that copy in
   place, because no snapshot reaches it before the epoch publishes.
3. At the end of the epoch, the lane publishes the new root.

So a write costs one delta entry, plus a copy of the delta page and its
path once in each epoch. A 1-row UPDATE does not copy the main leaf, and
its cost does not depend on the width of the other rows.

A background merge, at an epoch e0 that the lane has published, builds
main' = apply(main, the delta entries of epoch at most e0), and the delta
keeps the entries after e0. The obligation: main' with the trimmed delta
has the meaning of main with the whole delta. Leaves split and join only
in a merge. A merge's result enters through the commit lane, as a write
does, so it is serial with commits. If the copy of the delta page costs
too much, buffers in inner nodes (a Bε-tree) are the next step, with the
same interface. Builds: `backlog/writes-cost-the-change.md`.

### S4. Cursors

**Current implementation.** `Storage::split_scan` chooses an interior
separator using metadata. `Keyed::scan_window` proves that the returned
slices followed by the remaining range give the original range in order.
It checks the slice count on success. The test
`windows_cross_parents_without_skips_or_duplicate_pins` compares the
actual leaf identities and offsets with a full scan. Temporary storage
inside a backend and termination of the glue loop remain test obligations.

The driver drops a window before reading the next from the same
snapshot. A primary window holds between one and 1024 leaf slots, capped
by the pool with one slot for read-through. A pushed LIMIT or
`Connection::query_each` uses one. A secondary equality lookup may hold
an index window and a base window. A wider match falls back to a
primary scan. Index construction reads one source leaf at a time.
`GroupFold::feed` carries a verified fold across windows. Large windows
can run in parallel. Multi-window scans use at most one partial per
worker and continue DISTINCT directly on the prefix table. The first
window can adopt its first worker's table. Subsequent windows check
worker results in scan order before merging them directly into the
prefix. A late worker error therefore cannot trigger a resize of the
prefix for a window that will be discarded.
A group with just one non-DISTINCT COUNT(*) keeps a counter inline.
All other groups keep the general accumulator vector. The representation
invariant links both forms to the same fold. Finishing appends the
results to each key in place, retaining the key vector's spare slots.
Rank selection charges the full handle capacity, so a tight budget may
refuse a result whose occupied handles alone would fit.
The merge theorem covers up to i64::MAX input rows in total. Beyond
that bound the fold continues directly in scan order. Only the final
step narrows sums to SQL integers. Verus proves the result equals
aggregation over the concatenated input. Prior rows exist only in
ghost state. Group and DISTINCT tables can grow with cardinality,
and parallel workers can hold duplicate keys for the current window.
SQL limits partials to one per worker, including for materialized inputs.
With any finite memory limit, GROUP BY and DISTINCT aggregates use
one table. Its allocations remain unmetered. In an eight-worker fold
with a 32,768-group prefix, 4,096 new integer keys followed by seven
equally sized parts repeating earlier keys, direct merge grew peak
live allocation above the prefix from 7.21 to 9.96 MB. Continuing
serially needed 3.64 MB. These are allocator requests, not RSS.

The checkpoint uses `Keyed::fold_pages` to walk immutable leaf handles
in key order without loading pages during navigation. For any consumer
whose state appends the entries of each accepted leaf (`appends_pages`),
Verus proves that success appends the whole table. The live consumer
fetches one leaf at a time. Its conversion to log records and the full
output buffer remain in the driver. A test consumer reuses unchanged
handles after a one-row update to 100,000 rows and loads one new leaf.

**Target with delta pages.**

A scan is a cursor over a key range. Each call gives one leaf: the main
leaf's columns as a batch (Q3), with a selection that masks the rows
that the delta deletes or replaces, then the delta's rows as a second
batch. An unordered scan (the default, Q2) takes the batches as they
come; an ordered scan (ORDER BY on a key prefix, a merge join) merges
main and delta by key. Morsels for a parallel scan are key ranges from
the separators of inner nodes. A cursor holds one leaf, so a scan of any
size holds a bounded number of pages. The obligation: the rows of the
batches are the entries of the range, as a bag (unordered) or in key
order (ordered). Builds: `backlog/pages-are-the-truth.md` (the cursor)
and `backlog/column-batches.md` (the batches).

### What the live engine must demonstrate

Check each capability through the database API before marking it supported
in [the capability list](checks/capabilities.txt). A kernel can refine its
specification and still be unusable if every call can return an error, a
scan retains its entire input, or SQL takes another path. The following
boundaries keep those questions separate.

| Boundary | Replaceable today | Evidence and limits |
|---|---|---|
| Files and scheduling | Vfs and VFile implementations, real threads or seeded simulation | Real files test process exclusion and replay after killing a writer with a composite key and UNIQUE index, with and without a checkpoint or an open transaction. Simulation tests torn writes, crashes and failures. Both need the same exclusive-open contract. |
| Tables and pages | Storage and Pages at compile time, with the concrete engine wired in state.rs | Entries are ordered byte keys. A backend supplies range partitions without exposing tree nodes. It must handle nonresident data, including gaps and parent boundaries. The production tree still keeps inner nodes in RAM. |
| Access paths | Options.scan_policy at open | Policies can decline eligible indexes or shrink a window. The transaction retains control of bounds, snapshot identity, residuals and read tracking. Compare policies on identical reads and writes. |
| Query planning | sqlparser AST, local binding and SQL execution, separate verified logical plan | A rewrite proposal is distinct from its correctness check. The logical plan theorem does not cover the whole SQL driver. The [subquery design](backlog/subqueries.md) describes the adapter boundary. |
| Durability | Command-driven machines and interchangeable VFS drivers | The page checkpointer is tested separately. Checkpoint reads, checkpoint writes and WAL recovery stream by record. A model of changed pages alone cannot establish bounded recovery. |

For a claim of larger-than-memory operation, exercise loading, index
creation, reads, writes, checkpoint, crash and reopen with a database
larger than a measured process memory limit. Record peak resident bytes,
page reads, checkpoint bytes and the log suffix replayed. A small buffer
pool or statement budget alone does not establish this property. Include
a long-lived reader and writes that change indexed columns. For a speed
claim compare equivalent queries, results, durability and memory limits.
The instruction gate measures regressions within ClankDB.

### S5. Checkpoint and restart

A checkpoint writes the pages made since the last checkpoint, syncs,
then writes a superblock (the root, the free list and the log position)
into the older manifest slot, and syncs. A page freed at epoch f is used
again only when no superblock in a manifest slot reaches it and no open
snapshot is older than f (the `unnamed` rule of recovery today). Open
reads the newer valid superblock and replays the log from its position,
so restart time does not grow with the data. The catalog is a tree too.

Theorem 1 becomes: after a crash, the tables are apply_log(the log
epochs c+1 to e, interp(pages_c, root_c)), where c is the epoch of the
superblock recovery picks. `images_hold`, `CkptImage` and
`checkpoint_records` go. The disk model, the log writer, the committer, the
engine's lanes and their composition, recovery's manifest pick, log
replay and `Tables::replay` carry over. Builds:
`backlog/pages-checkpoint.md`.

### S6. Secondary indexes

Built. A table version is an `Indexed`: the rows and, for each index,
its id, its key columns and its tree, keyed by the encoding of the index
columns followed by the primary key, with an empty row. Its type
invariant, `Indexed::ok` (`ix_ok`), is that each index holds exactly the
index keys of the rows. `Indexed::add_index` (CREATE INDEX) builds an
index from the rows in one pass. CREATE INDEX and recovery feed each
source leaf into pending sorted runs and release it before the next
scan. They apply the merged batch to a private tree after the leaf that
reaches 6 MiB of encoded keys (including primary suffixes) or 16,384
rows. The row target limits metadata for small keys. Either target can
overshoot by one leaf, which can itself be large. The runs use global
allocations. These targets exclude spare capacity, sorting scratch,
destination pages and resident routing data.

A private stack of index trees keeps batches in arrival order. A batch
above the current maximum can append directly. For overlapping input
the builder starts another tree once the current one holds two batches,
unless this is the final batch. It merges neighboring trees until each
older tree represents at least twice as many batches as its successor.
Each merge scans the newer tree in key order and applies consecutive
batches to the older tree, reusing untouched pages. The projected batch
has already been released. Only the final tree reaches the catalog.

Verus checks the pending changes against the consumed rows after the last
applied batch. `only_puts` shows why a new tree can start empty. The
merge preserves the right-biased union of both input maps, even when keys
interleave. `lemma_index_concat` and `lemma_extend` connect that union to
the index of the base table. The schedule, I/O cost and pin lifetime are
tested separately (see [indexed recovery](backlog/indexed-recovery.md)).
A late read or write failure discards the private trees
(`failed_later_index_window_is_never_published`,
`each_merge_io_failure_keeps_both_inputs`). `Indexed::apply` writes a batch to the
rows and its index changes to each index in the same version, so the
commit lane writes a table and its indexes in the same epoch. For each
write, the changes are the delete of the old row's index key and the put
of the new one, from the old version's row (`index_ops_of`), and none
when the two keys are equal. `lemma_index_ops` proves that the changed
index is the index of the changed rows. The index changes join the
transaction's write set.

Explicit SQL transactions compact their recorded ranges before growing
the vector. Sorting and folding via `try_extend_range` preserves exact
membership. Keeping space for as many new ranges as survive amortizes
the sort. The public `Txn::reads` retains recording order. Range storage
still follows the peak number of disjoint ranges and key sizes outside
the statement memory budget.

A read set is a set of ranges over any tree. For a secondary lookup the
predicate must fix all index columns to non-NULL values. `pick_access`
compares eligible ranges in the current snapshot before fetching base
rows. The measured number of hits prices the remaining base-tree seeks.
`optimizer::Search` stops if inspecting another index would cost at
least that much even if the next range were empty. `ScanPolicy::cost_model`
supplies the relative seek prices. The initial candidate is the primary
scan. Its estimated visits are capped by the snapshot row count and by
the span of an integer range or a fully bound unique primary key. Charge
at least the initial seek. Charging a seek per potential row overprices
sequential scans, especially sparse ranges. For a partially bound composite
key the planner can refine the table-count estimate one leaf at a time
when the winning secondary path costs more than a table seek. A complete
prefix can win. Probing stops once the observed cost reaches the incumbent.
If the secondary equality range already fixes every column of the primary
prefix, its hits bound the primary count from below and no probe is needed.
These estimates only rank alternatives. The primary path always gets
its actual bounds and residual predicate from `scan_bounds`.
Incomplete or over-budget ranges cannot win. The search keeps at most
two index windows, then the winning window and its bounded base hits.
Ties favor the incumbent. Column count does not decide eligibility.

`index_lookup` resolves the winning keys in order and the full
predicate is still applied. The lookup records
the index range and the key of each row, so two writers of different
rows found through one index do not conflict
(`writers_through_one_index_do_not_conflict`). A writer of a table with
indexes records each key it writes as read, because the lane derives the
index changes from the row that the write replaces. A statement that
writes a row checks each UNIQUE index of the table: the index range of
the row's index values holds no other key. The range joins the read set,
so two transactions that add the same value do not both commit. NULLs
are distinct.

CREATE UNIQUE INDEX checks the sorted secondary tree one leaf at a time,
carrying the final key across leaves. `lemma_unique_index` relates this
check to the base rows with well-typed projections under `index_holds`.
The caller still owns catalog binding and transaction conflict tracking.
The experimental snapshot loader rejects NULLs in required columns
before rebuilding indexes. Logical recovery separately checks puts
while replaying each batch.

Not built: DROP INDEX, descending index columns, a lookup through a
prefix of an index's columns or a range on them, and UNIQUE in CREATE
TABLE (`backlog/index-scans.md`). The lookup is glue
(`backlog/verified-index-lookup.md`).

### S7. Transaction overlay

A transaction keeps its writes in an overlay (`OpRuns`, by byte key) and
reads the snapshot with the overlay on top. Unindexed puts can stay
in the overlay across statements. Other writes and reads that need
the merged version still build private trees. Every key that a transaction writes is in its
read set (a blind write reads its key), so validation finds a
write-write conflict with the read check. Builds:
`backlog/writes-cost-the-change.md`.

### Q1. Values and errors

An expression gives a value, or fails with a set of errors (`ev`). A
strict operator (arithmetic, comparison, concatenation, NOT, negation)
fails with the errors of all its operands that fail, so the order in
which an executor evaluates them does not change the result. AND is
FALSE if an operand is FALSE, even if the other fails; OR is TRUE if an
operand is TRUE. NULL AND (an error) fails. CASE and COALESCE evaluate
only the branch they take.

A predicate (WHERE, ON, HAVING) keeps a row, drops it, or fails
(`holds`); FALSE and NULL both drop. AND, OR and NOT are taken apart
(`test`), so a conjunct that drops the row hides the errors of the
others at any depth. An executor may evaluate the conjuncts in any order
and stop at the first that drops. This replaces short-circuit evaluation
in a fixed order (principle 1). The executor's evaluation refines the
spec's (`lemma_eval_refines`, `lemma_pred_refines`).

### Q2. Plans and rewrites

A relation (`Rel`) is a bag of good rows and a set of errors. A row is
good if it is in the result whatever the failing evaluations would give.
The meaning of each operator (`meaning`):

* Scan: the rows of the table in the snapshot.
* Filter: the rows `holds` keeps, and the errors of the rows where it
  fails.
* Mark: the rows `holds` does not drop, with no errors. A rewrite pushes
  a predicate that can fail below a join with it: for c over L,
  Filter(p AND c, L × R) = Filter(p AND c, Mark(c, L) × R), exactly,
  because a row that c drops is dropped above too, with its errors.
* Project: the rows where every expression succeeds, and the errors of
  the others.
* Cross: every pair, and the errors of both sides. An inner join is a
  filter over a cross product.
* LEFT, semi and anti join: a padded row or an anti row is good only if
  no ON evaluation for the left row fails and the right side has no
  errors.
* Aggregate: it reads every row, so an error makes it fail, with no good
  rows. With no GROUP BY there is one group, also over no rows. SUM is
  exact; only its result must fit. SUM over a value that is not NULL and
  not an integer is an error of that row (`agg_errs`), as the fold
  reports it, not of its group. COUNT(*) reads no argument.
* Distinct: one of each row.

A rewrite of plan p into q has the obligation equiv(p, q, w): the same
bag of good rows and the same errors on every snapshot whose tables have
the widths w. A rewrite names columns by position, and the positions on
the right of a cross product move with the width of its left side, so
the obligation on every snapshot (the first statement) is false for
commutativity; the proofs found this. Each rewrite is a lemma in
`clank_spec::rewrite`: mark pushdown (`lemma_mark_intro`,
`lemma_mark_cross_left`, `lemma_mark_cross_right`), join order
(`lemma_cross_assoc`, `lemma_cross_comm`), the hash join
(`lemma_hash_join`, `lemma_build_side`), projection pruning
(`lemma_project_cols`, `lemma_filter_cols`, `lemma_cross_cols`) and
congruence (`lemma_equiv_congr`, `lemma_equiv_congr_agg`). An aggregate
is the same on each order of its group because the order of values is a
strict total order (`lemma_extreme_bag`). The executor runs a
planned query, a plan with the ghost original and the invariant that
the two are equivalent, which only the verified rewrites make. So the
optimizer (which rewrites, the join order, the build side) is untrusted,
and binding (SQL to the original plan) is glue. Choices the meaning
leaves open:

* A hash join builds on either side. It is a mark of the key equality
  over the cross product: for each left row, the right rows whose key
  does not drop the pair. A pair whose key fails, or whose keys have
  different types, is checked one by one (`lemma_key_out`), and the
  filter above, which keeps the equality, reports its errors. So the
  join is exact.
* An executor stops early (LIMIT without ORDER BY) only where the query
  allows it (below).
* Each operator's meaning is additive over a split of its input bag (an
  obligation per operator), so morsel results merge in any order.

A `Query` is a body plan with ORDER BY keys, OFFSET, LIMIT and the
number of output columns. `allowed` gives the outcomes: an error of the
meaning, or a resource error; with ORDER BY and no error, the sorted good
rows, from OFFSET, at most LIMIT (ties in any order); without ORDER BY,
any of the good rows, as many as OFFSET and LIMIT give, and with an
error only when LIMIT is reached anyway. Theorem 3 becomes: each
outcome of a query is allowed on its snapshot. Determinism is of bags
(principle 4): the order of rows without ORDER BY, and which error a
query reports, can change with the schedule. Theorem 3 is proven for
`run_query`; that the glue runs every query through it builds
`backlog/plan-in-glue.md`.

### Q3. Column batches

Column batches are the one format between operators. A batch has a
length, a selection and a vector for each column: integers, doubles,
booleans, text (16-byte views of length, prefix and offset into a leaf
buffer, or the text inline up to 12 bytes, as Umbra does), a constant,
or dictionary codes. Each vector has a null mask, and a kernel writes
the errors of a row into an error mask, so one failing row does not stop
the loop. The spec function from a batch to its rows keeps the spec over
rows; a kernel's contract is over those rows. Batches hold 1024 to 2048
rows. Pipelines are push-based over morsels (S4). Aggregation is hash
based, and the groups are sorted only for ORDER BY. Builds:
`backlog/column-batches.md`.

### Q4. Floating point

REAL is a finite IEEE double. An operation whose result is not finite
fails (overflow; x/0 is division by zero), and -0 is stored as +0. The
spec value of a double is an integer times 2^-1074, and an operation
gives the exact result rounded to nearest, ties to even; that the
hardware rounds so is a trust line. A comparison of an INTEGER with a
REAL is exact.

SUM and AVG over REAL accumulate exactly, in an i128 while the values
fit and then in a fixed-point accumulator wide enough for any double,
and round once at the end. So, as for INTEGER, the result does not depend
on the order of the rows or the split into morsels. Builds:
`backlog/real-and-avg.md`.

### Q5. The order of the work

Two tracks run in parallel. Storage: keys and indexes (S1, S6) came
first, because every layer's types change with the key; then pages,
cursors and the checkpoint (S2, S4, S5); then deltas and the overlay
(S3, S7). The index invariant is over the entries a tree means, so it
carries over to pages. Query: the plan and its rewrites (Q1, Q2), then
batches (Q3), then floating point (Q4). The tracks meet at the cursor,
which gives batches.

What goes: `checkpoint_records` and its image; results as ordered lists; the join
spec's first error in (l, r) order; pushdown only of predicates that
cannot fail. What carries over: the checked arithmetic, the comparators
and the vector loops of `clank-exec` (their contracts move to batches);
`validate_batch` and `theorem_serializable` (with byte keys); the record
codec, the framing and the durability machines.

## Architecture

```text
            ┌──────────────────────── clank (unverified glue) ─────────────────────────┐
 SQL ──▶    │ sqlparser ─▶ bind ─▶ plan (query.rs, join.rs) ─▶ kernels                 │
            │ Txn: snapshot reads, buffered writes, read-range recording               │
            │ commit lanes (commit, log, checkpoint) pump the engine machine, publish  │
            │ durability: MANIFEST, log.<g>, ckpt.<i>, recovery, checkpoints, Vfs      │
            │ page cache: buffer pool shards over the page file (a cache only)         │
            └──────────────────────────────────────────────────────────────────────────┘
  verified:   clank-exec     eval, select, scan_where, aggregation, join, DISTINCT, order
              clank-store    Storage interface, Keyed, PAX leaves, leaf codec, COW B+tree, buffer pool
              clank-txn      validate_batch, coalesce, OpRuns, theorem_serializable
              clank-durable  log writer, checkpointers (file, page), recovery, committer, engine
              clank-state    the tables: replay of records (Tables::replay, Tables::apply_parts)
              clank-wal      record codec, block framing, recover, superblock, page frame, apply_log
              clank-spec     Val/Value, entries + apply_ops, catalog, keys, try_push
```

### Storage (`clank-store`)

**Interface.** The engine reaches tables only through the verified `Storage`
trait (`storage.rs`). A value of a backend type is one immutable version of
a table. Its meaning is two spec functions: `entries()`, the strictly
key-sorted `(key, row)` sequence (`lemma_wf`), and `schema()`, the column
types every row fits. The exec methods are proven against that meaning:

* `get(k)` is `lookup(entries, k)`; `max_key()` is the last key;
* `apply(ops)` returns a new version whose entries are
  `apply_ops(entries, ops)`, under `ops_sorted` and `ops_fit` (the engine
  calls it through `Keyed::apply_checked`, below, which establishes both
  with the certifying check `ops_valid`);
* `scan(lo, hi, alloc)` returns well-formed leaf slices (morsels) whose
  concatenation is exactly `entries_in_range(entries, lo, hi)`, in a
  vector from the caller's allocator (Memory limits);
* `new(schema)` is the empty table; `snapshot()` is another handle on the
  same version, in O(1).

Every method takes `&self`, so versions are persistent: `apply` leaves the
old version unchanged. A snapshot is an immutable value (catalog plus one
table version per table), so readers never block and never see partial
state.

`new`, `get`, `max_key`, `apply` and `scan` return
`Result<_, StorageError>` (`OutOfMemory`, `Io`, `Corrupt`), with the
contract on `Ok`. A backend proves what it can. The paged tree proves
`r is Ok` for `new` and `max_key`, which read no leaf. `get`, `apply` and
`scan` load or store leaves, so they can fail with any of the three errors.
The engine converts `StorageError` into its own `Error` (`OutOfMemory`,
`Io`, `Corrupt`).

**Primary key.** The engine holds each table version as a `Keyed<S>`
(`keyed.rs`): a `Storage` version and the table's key definition
(`KeyDef`: the positions of the PRIMARY KEY columns and how each is
encoded), if it has one. Its type invariant (`Keyed::inv`) is
`pk_consistent`: the tree key of every row is the encoding of its key
columns (`row_key`). Only verified code makes a `Keyed`, and each way
keeps the invariant: `new` has no rows, `snapshot` shares them, and
`Keyed::apply_checked` applies a batch only if the key of every upsert
row is the op's key (the certifying check `ops_pk_ok`, which encodes the
row's key and compares; for an INTEGER key, one compare per written row
with no allocation) and `ops_valid` passes; `lemma_apply_pk` gives the
invariant of the result. The check is on the write path only. A read
costs nothing extra: `Keyed::key_def` is a field read whose `ensures`
gives `pk_consistent` to `scan_where` (Query execution).
Both places where batches apply refuse a batch that fails the check and
leave the table as it was: commit and replay (`Tables::apply_parts`,
`ReplayTables::replay`) with `ReplayError::Invalid`, which the glue reports as
`Error::Corrupt`, and a statement (`Txn::apply_batches`) with
`Error::Constraint` (`tests/keyed.rs`). `Keyed` does not implement
`Storage`: its `apply_checked` has a stronger contract than `apply`, and
with no other way to make a version, the glue cannot skip the check.

Autocommit DML consumes the transaction after statement evaluation.
For a single table without indexes, `Keyed::accepts_batch` checks the same
order, schema and primary-key obligations as `Keyed::apply_checked`.
The sealed transaction exposes no read API. It hands the validated batch
and the recorded dependencies to normal commit validation, including a
catalog read protecting against concurrent index creation. Only the commit
lane builds the new tree. An I/O error during application can therefore
fail an epoch even if no private tree was built. Indexed and explicit
transactions still build private trees for index checks and later reads.
An UPDATE that leaves every key column alone emits primary-ordered
operations directly. The batch check rejects any unexpected disorder.

The engine names the backend in one place, the type alias
`state::Backend` (`Tree<PageCache>`); a table version is `state::Table`
(`Keyed<Backend>`).
It does not go generic over `S: Storage`: the alias is a one-line change
per backend, and the type system already keeps the engine on the
interface, because the backend type has no public operations except the
`Storage` impl. If one build must choose the backend per database at run
time, `Table` becomes an enum of backends that implements `Storage`.

The scan morsel is `LeafSlice`, a row range of a shared `Arc<Leaf>`. The
verified exec kernels consume it directly. The buffer pool keeps decoded
leaves as `Arc<Leaf>`. A held `Arc` pins the leaf: the pool does not evict
a frame whose leaf is held anywhere else, so a scan result stays valid
while the pool evicts other frames.

**Backend: the paged tree** (`tree.rs`). `Tree<P: Pages>`, a persistent
copy-on-write B+tree keyed by `Key`. Inner nodes are in memory and are
shared between versions with `Arc`. Leaves are immutable PAX blocks (one
vector per column, up to 1024 rows) in a page store `P`. For each leaf the
tree holds a `LeafRef`: the store's handle, the first and last key, the row
count, a payload estimate and ghost copies of the rows and schema. The tree reads a leaf only
through `Pages::load` and makes a leaf only through `Pages::store`.
`scan` binary-searches the keys of a leaf only on a side where the
`LeafRef`'s first or last key is outside the range, so it reads the keys
of at most the two leaves at the ends of the range. Before, it searched
every leaf, and those cold keys were most of the time of a full scan at
20M rows: the scoreboard's scan + filter + aggregate took 31.5 ms, and
now takes 11.5 ms against DuckDB's 12.4 ms (medians of 11 runs).
`apply` stores only the leaves that it changes and shares all other leaf
pages with the old version. It builds a changed leaf from a plan of pieces
(row ranges of old leaves and new rows), one column at a time, with a
builder per column type (`build_int`, `build_text`) that keeps the
column's vectors in locals.

Sparse updates to one leaf can reuse unchanged columns across snapshots.
Fresh and decoded leaves pack their column descriptors together. The
first eligible replacement allocates one immutable `Arc` per column.
Subsequent replacements can share those allocations. The verified tree
passes a source only when every retained run comes from that leaf.
`unchanged` checks offsets of retained runs, and validity and contents
of each replacement cell. A failed check rebuilds the column. Sharing
retains no predecessor leaf or page handle. Eviction encodes a complete
page in the existing format and a cold reload starts packed again.
This trades extra allocations on the first update for fewer copies when
modifying resident rows repeatedly.

Before publishing a candidate, the tree splits it into consecutive
pages with a 256 KiB payload target. A single oversized row stays intact.
If any key exceeds 4 KiB (the target divided by maximum fanout), the
candidate keeps its row-count layout. Extra cuts would retain more full
endpoint pairs in resident leaf handles, sometimes only after later
deletes. The guard covers the whole candidate, including keys away from
the cuts. Internal nodes pack word keys and up to 4 KiB of byte minima.
Larger directories share the immutable endpoint pairs already held by
their descendant leaves. Rebuilding a path follows resident leftmost
children to find these pairs. It never pins their page bodies. Both
representations route on exact minima. This removes repeated copies
across snapshots but still retains complete leaf endpoints.
The estimate counts key bytes, nine bytes per cell (validity and a word
or offset), and text data. It excludes key offsets, framing, spare
capacity and allocator overhead. Verus checks the range calculation,
the bound or one of these two exceptions at each `store_leaf` call,
and exact row preservation across splits. The randomized wide-edit test
checks actual page payload against a separate row model. A short leaf
merges with a neighbour only when their combined estimate fits. Internal
nodes cache the saturating sum of child leaf counts. The join cost model
uses that count from the transaction snapshot to price a full scan. Restore
recomputes the estimate and accepts existing larger pages. Construction
can still temporarily allocate an entire 1024-row candidate. This policy
bounds the usual copy-on-write unit, while a hard memory budget also
needs incremental construction and a policy for oversized rows.

A sorted batch whose first key is strictly above a leaf's last key
can reuse the handle and build the suffix separately. This path requires
both at least 512 rows and at least 256 KiB of estimated payload. Narrow
pages retain space for small appends. A few giant keys alone cannot force
a split. `lemma_apply_split` shows that applying the suffix to an empty
leaf and keeping the old rows gives the same result, including deletes
of absent keys. Equality at the boundary still loads the old leaf.

When no tree version refers to a page, the store deletes it.
A checkpoint still rewrites every table. The engine
traverses leaf handles in order, loading one page at a time. It groups
up to 4096 rows per record with a 1 MiB target for owned row and key
data. A single wider row stays intact. The target excludes vector spare
capacity, encoding buffers, tree metadata and catalog records.

`Pages::load` has one contract (`pages.rs`): the leaf it returns has the
rows and schema that the `LeafRef` records. The tree's proofs use this
contract. The implementation is driver code outside Verus (trust ledger).

**Leaf codec** (`leaf/codec.rs`). `Leaf::encode` appends `Leaf::bytes()`,
the byte encoding of the leaf. `Leaf::decode` accepts exactly the
encodings of leaves: for the encoding of a leaf it returns a leaf with the
same rows and schema, and for any other bytes it returns `Corrupt`. A leaf
whose keys are all words stores each in 8 bytes; any other leaf stores
each key as its length and its bytes.

**Buffer pool** (`pool.rs`). `Pool` is a sans-I/O cache of decoded leaves
by page number, with clock eviction. Its abstract state, `view()`, is a
map from page number to page bytes: a ghost copy of the page file,
updated by the frames in the pool. Proven:
* the pool holds at most `capacity()` frames;
* `evict` removes only a clean frame whose leaf is not pinned (the caller's
  `pinned` predicate is false for it);
* each operation refines the map: `put` and `wrote` insert the page,
  `remove` removes it, and `get`, `fill`, `victim`, `dirty`, `cleaned`
  and `evict` do not change the map. So `get(p)` returns a leaf whose bytes
  are `view()[p]`, the last write of `p`.

**Page cache** (driver `crates/clank/src/pages.rs`). `PageCache`
implements `Pages` with the pool and the page file `pages` on the `Vfs`.
Each stored leaf gets a new page number. The pool is split by page number
into at most 256 shards, each a `Pool` under a mutex. A thread that finds
a shard locked spins briefly before it blocks. The pool writes a dirty
frame to the file when it evicts the frame. When every frame of a shard is
pinned, `store` writes the page through to the file and `load` returns
the leaf without a frame. File space is in power-of-two extents, and the
extent of a deleted page is used again. `Options::pool_pages` sets the
number of frames (default 65 536 leaves).

The tree refers to a leaf by page number, and each load is a hash lookup
in one shard. The tree keeps no pointer to a loaded leaf (no swizzling).
In a profile of 8-thread point lookups, the first version blocked in the
kernel on shard locks. More shards and the brief spin removed that cost,
and the lookup did not show in the profile after that.

Before creating the page cache or recovering, `Vfs::lock_database`
acquires exclusive access. Standalone caches take the same lock as
database startup. Page handles keep the guard alive through their shared
cache, so dropping the cache wrapper cannot expose a live page to truncation.
Recovery and commit startup are crate-private. The normal open path hands
the recovered state, machines and file handles to the pipeline together.
Verus covers the machines returned by `Recovery::finish`. Pairing them
with the correct files at startup still depends on the Rust caller.
If thread creation fails, startup shuts down and joins every lane
already started before returning the error. A pending commit keeps the
database locked even after the last connection closes.
DiskM starts inside an existing directory. StdVfs must publish the
directory itself before creating LOCK. On first open, including a retry
after partial creation, it syncs every canonical parent through the root.
This requires read and sync access to those directories. Even Barrier
opens use full parent sync because a subsequent Full open skips this
walk when LOCK exists. A preexisting LOCK assumes durable placement,
including after upgrades, copies and moves. The caller keeps the namespace
stable during setup and is responsible for aliases such as symlinks and
directories traversed before `..`. The injected failure test checks the
walk and retry ordering. It cannot certify hardware writeback after EIO.

StdVfs opens the directory once. It uses that same handle for LOCK, file
operations, listing and directory sync, including after a working directory
change or a rename. The Unix driver uses rustix for descriptor-relative
operations and refuses to follow file symlinks. For existing files, it checks
the descriptor for a regular file with a single link before any write
or truncation. Exclusive creation guarantees a fresh file. Independent directories can have different locks and
still share data through hard links. Use independent files for a copy.
The advisory lock assumes cooperating processes that leave LOCK and
the database files in place and do not add links during use.
SimVfs shares ownership across clones. A simulated crash image has an
independent lock. The VFS and filesystem must enforce this exclusion.

The page file is a cache for one process only. `open` truncates it, and
nothing syncs it. Durability stays with the log and the checkpoint: the
checkpoint is built from `Storage::scan`, and recovery rebuilds every
table through `Keyed::apply_checked`. A crash loses only the cache. But a wrong
page that reached a checkpoint would outlive the log that could repair it,
so every page is checked when it is read: it starts with its page number,
the extent map keeps the crc32c of the bytes written, and `load` returns
`StorageError::Corrupt` unless the bytes it reads have that checksum and
page number and the leaf has the row count and first and last keys of the
tree's `LeafRef` (`tests/pages.rs`: a flipped bit, a read of another
page's extent, and a checkpoint over such a read all fail).

**Why there is one backend.** The paged tree replaces the memory backend
(the same tree with leaves held only by `Arc`). With a pool that holds all
data, the paged tree does no file I/O: a stored leaf stays in its frame,
and each load is a pool hit. Under that condition, no clank-bench row was
more than 10% slower than the memory backend (3 interleaved A/B pairs). Two
backends would need two sets of proofs and tests. The `Storage` interface
is the same, so the engine changed only the `state::Table` alias.

**Next: pages as the source of truth** (`backlog/pages-checkpoint.md`,
then `backlog/pages-are-the-truth.md`; the design is S2, S4 and S5 above). A checkpoint writes the
changed pages bottom-up, then switches the root in the manifest. Open
reads the root and replays the log tail through `Tables::replay`; it does
not load the data. A page is used again only after the next checkpoint is
durable and no snapshot can reach the page. This needs inner nodes in
pages and a checkpoint operation in the backend; `Storage` has neither
today.

### Transactions (`clank-txn`)

Optimistic, serializable. A transaction reads one published snapshot plus its
own writes and records every key range it scans. At commit it submits
`(snapshot epoch, read ranges, written keys, writes)`. One commit lane
collects requests into epoch batches and decides them with the verified
`validate_batch`: a transaction commits iff no transaction committed after its
snapshot wrote into a range it read. `theorem_serializable` proves that
applying a validated batch gives exactly the state of running the committed
transactions serially, in batch order, on the latest state. Its hypothesis is
that each transaction's writes depend only on keys inside its read ranges.
The engine meets it by construction: a statement reaches a table only
through `Txn` methods that record what they read, with the keys an INSERT
allocates taken as inputs of the transaction (trust ledger). The
union of the committed writes comes back as a `WriteSet`, whose type
invariant is its key order, and `History::push` takes it with no
precondition beyond the history's own invariant; when the latest epoch is
`u64::MAX`, `push` refuses and the commit lane stops the database.

INSERT borrows the maximum byte key from the immutable rightmost
leaf handle or the pending write set. The borrow lasts through key
allocation and holds no leaf body pinned. Word maxima are copied
inline. Other storage implementations can return an owned maximum
through the default `Storage::max_key_handle` implementation. The
storage contract specifies byte identity. SQL integer allocation also
relies on the backend preserving word representation.

An explicit SQL transaction can leave private puts on an existing
unindexed table in `OpRuns` until a statement needs the updated tree.
The verified range check proves that a disjoint scan sees the same rows
in the base. The driver records the entire range even on a miss.
A put-only map extends base membership by its keys. INSERT also uses
the larger of the base and pending maxima. An overlapping scan, point
read, exact count, join estimate, index creation or eager mutation first
materializes the puts. Further writes to this table are eager. On a
materialization error the folded map survives and the base is unchanged.
The first page error may surface at a later statement or COMMIT. A failed
commit can stop the pipeline. The public low-level transaction API keeps
eager application. Eligibility, canonical SQL key representation, routing
all readers through the private view and recording dependencies remain
trusted. The pending map is outside statement memory limits.

A transaction keeps each table's writes as the strictly sorted batches of
its statements, in a verified `OpRuns`. A batch whose first key is past
the end of the last run extends that run; runs of similar length merge
(the verified `merge_owned`, later wins). Overlapping runs move the winning
key and row buffers into the output vector. A bulk load of ascending keys
stays one run and is never merged again. `into_ops` folds the runs into
one sorted batch for the commit request, proven equal to the right-biased
union of the batches pushed. An INSERT whose VALUES list has only literals
and parameters reads the list once per prepared statement (`ValuesPlan`)
and fills in the parameters on each run. When the values name every column
in order, each input row becomes the stored row in place; when the keys
ascend, the rows are the statement's batch without a sort. A read range
that overlaps or adjoins the previous one of the same table extends it
(the same set of keys), so the keys of a bulk load are one range. A
transaction that writes nothing commits at its snapshot without
validation, so an autocommit SELECT does not record its reads
(`Txn::begin_query`); `Pipeline::send` refuses such a transaction if it
wrote.

### Durability (`clank-wal`, `clank-durable`; drivers `durability.rs`, `commit.rs`)

Files in one directory: `MANIFEST` (two 4 KiB superblock slots, the valid one
with the higher sequence wins: `recovery::pick`), log generations `log.<g>`
(4 KiB blocks, append-only, each epoch record framed with CRC32C, generation,
position and a mark: the number of blocks of the file that were synced when
the record was framed), and checkpoints `ckpt.<i>` (full state, framed like
a log, with mark 0). The block layout is in `crates/wal/src/frame.rs`.

The log lane writes each epoch batch and makes it durable with one fsync
(group commit); only then is the new snapshot published and the
transactions acknowledged, so no reader observes state a crash could lose.
Recovery is a pure function of the directory: `recover` is proven to return a
prefix of the logged records that contains every durable record, under
`crash_ok`. Production recovery feeds each complete log block to
`LogStream`. Its invariant relates the emitted records to the whole-file
scanner for every continuation of the bytes seen so far. A partial
group can still complete. A bad block, misplaced FIRST flag or
undecodable record freezes the prefix. The decoder remembers the first
valid block whose sync mark exceeds the start of the pending group,
even if that block precedes the damage. Completing a record resets
that witness. At EOF, `finish` accounts for the partial block, checks
the witness and contiguous epochs, and proves the same recovered
prefix and stopping block as `scan`. Recovery records one logical
read and syncs before accounting for the replay.

Within a log group `RecordBuffer` parses operations in batches, retaining
an unfinished operation and retrying it after geometrically more input or
at LAST. `LogStream::feed` proves that Stage batches followed by Commit
concatenate to exactly the decoded record and have its table effect
(`lemma_apply_log_cat`). Reaching the operation count alone cannot commit
a group. `LogReplay` in the driver clones the current roots on the first
nonempty Stage. It adopts the candidate or reports the provisional error
only on Commit. Stop or EOF drops the candidate. A single-batch Commit can
apply directly because failure aborts open. The driver keeps scanning after
a replay error to preserve the priority of read errors, durable cuts and
epoch gaps.

The protocol is sans-I/O machines in `clank-durable`: the log writer, the
checkpointer and recovery, and the committer and the engine (below). Each
takes events (I/O results, epochs, requests) and returns one command at a
time (`Io`, publish, ack, replay). The drivers in `crates/clank` only
execute the commands against the `Vfs` (`durability::Files`). Each machine
records a ghost trace of what it emitted and what it was told, and proves
that every step keeps a safety predicate over that trace and over the
abstract disk the trace produces
(`DiskM`: per file, the data, the durable contents and the pending writes;
the directory entries, the durable entries, and removed entries a crash
can bring back):

* **P1, ack ⇒ durable.** `Publish(e)` and `Ack(e)` happen only when every
  generation of this writer is durable with exactly the frames of all its
  payloads.
* **P2, append-only.** Blocks are numbered from 0 per generation, epochs
  are contiguous, and a write starts at the end of the file's contents. The
  writer writes only its own generation and creates only the next one,
  after a directory sync.
* **P3, fail-stop.** After a failure, nothing is issued, framed,
  published or acknowledged.
* **P4, checkpoint order.** The manifest is written only when the
  checkpoint file is durable with exactly the image, which is not empty,
  and has nothing pending. A file is removed only when the manifest
  durably names a superblock that does not name it.
* **P5, recovery.** The directory is listed first and synced before
  anything is created. The checkpoint is replayed first, with the
  manifest's block count, then logs `log_gen, log_gen+1, ...` with
  contiguous epochs; anything else is corruption. The new generation is
  past every listed one, so recovery never appends to a generation that
  existed. Nothing is assumed about the directory before recovery.
  The removal rule, which does not depend on the checkpoint format:
  recovery removes a file only when no superblock valid in either slot
  of the durable manifest names it (`unnamed`). So a read that takes a
  slot for bad cannot make recovery remove state that the slot names,
  newer than the superblock it took. To meet the rule, before the first
  removal recovery writes the superblock it took, with the sequence
  number one lower (`prev_sb`), into the other slot and syncs the
  manifest. The superblock it took still wins, and both slots name the
  same files. A copy with the sequence number one higher (in the same
  slot) would meet the rule too, but then the copy would win, and
  recovery would have to hand out a superblock other than the one it
  read, while `theorem_restart` states that it hands out the one it took.
* **P7, committer** (`committer.rs`; `lemma_seals` gives `co_props`).
  Epochs are numbered contiguously. Each is sent to the writer exactly
  once, in increasing order, with the payload submitted for it, to
  non-decreasing generations. A rotation `Rotate(g, b)` comes after every
  epoch ≤ b was sent, each to a generation below g, and before any later
  epoch is sent, each to g or later.
* **P8, engine** (`engine.rs`; `Engine::lemma_safe`). Every step keeps
  P1–P4 and P7 for the three machines' traces. While nothing failed, the
  writer has framed exactly the epochs the committer sent, on the
  committer's generation, and the checkpoint names no newer log generation
  (`aligned`). A checkpoint run's cut `(g, b)` is the newest rotation and
  separates the sent epochs: an epoch is ≤ b exactly when it went to a
  generation below g (`cut_ok`). The checkpointer then runs exactly the
  request `(id g, epoch b, log_gen g)`. Every request it ever made names a
  rotation (`reqs_cut`), so every requested superblock, which a crash can
  leave in the manifest, and the current one are such cuts
  (`Engine::lemma_gc`; the start superblock given that recovery replayed
  up to it, which `Recovery::finish` ensures). So a log generation below
  the superblock's holds only epochs up to its epoch, and every later
  epoch is in the superblock's generation or a later one: GC loses no
  epoch the checkpoint does not hold, and replay from the superblock
  misses none. The writer's frames, in order (`frs`), are a prefix of the
  epochs the committer sent with their generations and payloads
  (`co_frs`): `commit` frames exactly the payload it is given, and no
  other writer step frames anything. So the `i`-th frame is epoch
  `e0 + i + 1` with the `i`-th payload submitted (`lemma_co_frs`), and a
  generation's payloads (`pays`) are those of its frames
  (`lemma_pays_frs`).
* **Page checkpointer** (`pager.rs`; built next to the checkpointer, to
  replace it: `backlog/pages-checkpoint.md`). The page file holds 4 KiB
  blocks, and each superblock reaches a page image. A run writes only
  blocks that neither the current superblock nor the one before it
  reaches, syncs the page file, then writes the next superblock into the
  older manifest slot and syncs the manifest. After a failure from the
  manifest write on, it starts no run until the database reopens. The
  machine (`Pager`) keeps one bitmap per image to check a request's runs
  against both, and every fact it records meets the safety properties
  (`pager_ok`). After a crash at any point, the manifest names the current
  or the next superblock, and the page file holds the page image of the
  one it names (`pager::lemma_pages_survive`; `witness::witness_pages`
  shows that its hypotheses hold together). No theorem uses it yet, and
  no driver runs it: Theorem 1 will, once recovery reads pages.
* **Composition** (`compose.rs`). The checkpointer never touches a log
  generation that its current superblock names (`lemma_ckpt_io`); the
  writer touches only log generations (`lemma_writer_io`). So the IO of
  each keeps the other's start condition and the files the other depends
  on (`lemma_ckpt_keeps_writer`: `writer_start`, `log_durable`;
  `lemma_writer_keeps_ckpt`: `ckpt_start`, `mf_names`, `ckpt_ready`).
  `sim_file`, `lemma_sim_other` and `lemma_sim_own` are the step that
  lifts a machine's ghost disk to the real disk.
* **P6, lift** (`compose::lemma_lift`, `Engine::lemma_lift`). The driver
  runs the log and checkpoint lanes' IO concurrently, so their effects
  reach the disk in any order that keeps each lane's own. Take any
  interleaving of the writer's and the checkpointer's completions, each
  lane's perhaps ending in that of the command it was handed and has not
  reported (`owed`, with any result). The real disk after it simulates
  the writer's ghost disk on every log generation the current checkpoint
  names, and the checkpointer's on the manifest and every checkpoint
  (`lifted`): the same file, and a durable name stays durable. A machine
  (re)makes only files fresh on its ghost disk (`lemma_w_fresh`,
  `lemma_c_fresh`), given a start disk with no log generation above the
  writer's and no checkpoint above the superblock's (`fresh_start`).
  Recovery leaves such a disk: a log generation above the new one or a
  checkpoint above the superblock's that is still on the disk, as an
  entry or a durable name, was there at the start and is not in the
  listing (`clean`, in `Recovered`), because recovery removes every listed
  file the superblock does not name and syncs the directory. Given that
  the listing names every file present (`truthful`, `tq`: the model leaves a
  listing's result free), there is none (`Recovery::finish`), and an
  engine of the machines it hands out has `fresh_start` (`Engine::new`).
* **P6, crash** (`model.rs`, `writer.rs`, `Engine::lemma_crash`). A crash
  image of a disk (`crash_disk`, as `SimVfs::crash_image` makes one) keeps
  every file with a durable name, may keep others or bring back removed
  ones, and has nothing pending. A kept file is no longer than its durable
  contents or the end of one of its pending writes. This is needed for a
  second crash: a file left with a partial trailing page by the first
  crash and synced by recovery must not come back one page longer, where
  the zero-padded page could be a whole valid block that the first
  recovery did not read. Each whole page of a kept file is what its
  durable contents and some subset of its pending writes leave there, as
  far as its reader looks (`key`: a manifest slot's superblock bytes); or
  the page is past the durable contents or under a pending write, and its
  reader rejects it (`rejects`: `block_valid`, superblock decoding). The
  writer keeps a crash invariant (`w_crash_inv`, from every trace its
  safety properties allow, `lemma_w_crash`): each of its generations is a
  log with a durable name whose durable contents are the frames of a
  prefix of its payloads that holds the acknowledged ones, and whose
  pending writes are whole frames of later payloads past them. A payload
  is framed only when every earlier block is synced, so the mark of each
  block is at most the synced prefix when the block was written. So a crash
  image of it is what wal's `crash_ok` allows (`lemma_crash_log`,
  `lemma_pl_crash_ok`; a zero page is no valid block,
  `lemma_zero_invalid`). With the lift, this holds on the real disk for
  every log generation from the current superblock's on
  (`Engine::lemma_crash`). The checkpointer keeps a crash invariant too
  (`ck_crash_inv`, from every trace its safety properties allow,
  `lemma_ck_crash`): the manifest has a durable name and two whole slots,
  holds the current superblock in its slot durably, and has pending
  writes only of the whole other slot (`mf_file`). Every superblock that
  slot holds, durably, currently or in a pending write, is older than the
  current one, or is the next one from a request (`staged`). The current
  superblock is the start one or a requested one, and the checkpoint of
  each of these is durable with exactly its image and has nothing pending
  (`ck_clean`). So a crash image of the manifest names the current
  superblock or a staged one (`lemma_mf_crash`; recovery's `pick` names
  nothing unless both slots are whole), and a crash image of such a
  checkpoint holds exactly its image as far as its reader looks
  (`lemma_ckpt_crash`, `ckpt_survives`). With the lift, this holds on the
  real disk (`compose::lemma_ck_lift`, `Engine::lemma_crash_ck`).
* **P6, restart** (`restart.rs`). `recover` has a functional spec too:
  `scan` reads block groups from block 0 to the first gap or group that
  does not decode, and on a crash image that `crash_ok` allows it returns
  a prefix of the records written with at least the synced ones
  (`lemma_scan_crash`; an encoding has one record, `lemma_record_inj`), and
  no valid block past where it stops has a mark past that point
  (`tail_ok`, `lemma_tail_crash`). Recovery checks this (`tail_witness`):
  a valid block with such a mark shows that a synced block reads back bad
  (Corrupt reads). A plan disk (`plan_ok`) is clean, its manifest names a
  superblock whose checkpoint agrees with it, and its log generations from
  the superblock's on are present up to some `T`, contiguous in epochs,
  and pass that check (`log_tail_ok`; `lemma_gen_tail` for the writer's
  generations, `lemma_logs_tail`). On
  one, a recovery run with `truthful` results fails only with `env_fail`
  and, if it recovers, hands out the checkpoint's records and then each
  generation's (`theorem_restart`). A first recovery leaves its
  checkpoint and the generations it replayed settled, with the records it
  handed out (`tinv`). After a crash of the engine started there, the
  manifest names the start superblock or a requested one (P6, crash); for
  each, the crash image is a plan disk: the replayed generations and the
  checkpoint are unchanged, the writer's generations hold the submitted
  records from the superblock's epoch on, through every acknowledged
  epoch (`lemma_logs`), and no later generation holds a record
  (`lemma_above`). `theorem_durable` puts these together, and
  `rebuild::theorem_durable_tables` carries it to the tables that the
  records give (`tables_of`).

**The epoch record.** The commit lane keeps a batch's record in parts
(`RecordPart`): a DDL operation, or one table's writes as one sorted batch
(merged across transactions by `OpRuns`). Each incoming batch is checked
once as it enters the runs. DDL flushes all preceding runs before the
schema change. For a single job, `Txn::into_job` already emits sorted
table batches and the builder passes them directly to the record.
The verified `encode_parts`
appends exactly `enc_record((epoch, parts_ops(parts)))`, the record of the
parts' operations in order, and ensures `record_encodable`; that is the
payload submitted. `Tables::apply_parts` applies each batch through
`Keyed::apply_checked` without copying its rows, and ensures that the
tables after are `apply_log` of the tables before and `parts_ops(parts)`:
the operations of the record that is logged. For a record of at least
`PAR_OPS` (4096) operations the encoding runs on a rayon task while the
batches apply; both only read the parts. The commit lane frees the parts
after it submits the record, while the log lane writes it. Before the
commit lane encodes the parts, the verified check `parts_valid` makes sure
that they are well-formed (`parts_wf`): an operation part holds DDL, a
writes part is not empty, and no two writes parts of one table are
adjacent. If the check fails, the batch fails and nothing is logged. Replay
groups the decoded operations with the verified `into_parts`, which makes
well-formed parts with exactly those operations. Well-formed parts are the
grouping of their operations (`lemma_into_parts_inv`:
`into_parts_spec(parts_ops(p)) == p`), so whole-record replay reconstructs
the original parts. Incremental replay can split a run of writes. Its
batches preserve operation order and compose by `lemma_apply_log_cat`.

**The tables a log gives** (`clank_wal::tables`, `clank-state`). The
table state is a map from table id to the table's column types, key
definition and rows (`DbV`). A logged operation changes it (`apply_op`):
`CreateTable` adds an empty table under an id not in use, `DropTable`
removes a table, and `Put` and `Del` are a batch of one write
(`apply_ops`) to a table that exists, whose row fits the columns and
whose key is the encoding of the row's key columns (`row_key`). An operation that does not apply makes
the state `None`. `apply_log` applies operations in order, `replay`
applies records epoch by epoch, and `tables_of` replays records from no
tables. `Tables` (`clank-state`) holds one `Keyed` table version per id,
and its view is a `DbV`. The commit lane calls `Tables::apply_parts` to
apply the parts' operations. Recovery calls `ReplayTables::replay` for each
checkpoint record and log batch, obtaining the parts and the tables given
by `apply_log`. Completed groups compose by `lemma_replay_cat`.
Each fails if the spec is `None`, fails with
`ReplayError::Invalid` only then, and otherwise only with a storage
error. A `Writes` part applies as batches, one per maximal run of
increasing keys, through `Keyed::apply_checked`, which refuses a batch
exactly when it is not sorted or one of its writes is not `write_ok`.
`lemma_writes` shows that a sorted batch does what its writes do one by
one. The type invariant of `Tables` is that each table version keeps
`Keyed::inv`, which `Tables::get` ensures. The glue keeps the catalog
(table names) beside the tables and applies the table definitions among
the same parts (`state::ReplayState::apply`).

During recovery `ReplayTables` separates rows from index definitions.
Base tables receive ordered writes. A second table map receives all DDL
on empty rows. Both receive table creation and removal. The projection
proofs show that taking the first map's rows and the second map's ordered
index definitions gives exactly the logical state after each batch.
After all input files sync, before fresh log creation, `finish` checks
compatibility and builds each surviving secondary index from the final
rows. This adds a scan per index while avoiding repeated changes to
scattered secondary pages during replay. `assemble` proves the resulting
table map on success. Its storage failures are tracked in `checks/partial.txt`.
The table spec models index contents. The trusted driver also checks
each decoded put against the current catalog's NOT NULL flags using
`writes_present`. It validates each surviving UNIQUE index with a
one-leaf-at-a-time `IndexTree::unique` pass before creating the next log.
This checks the final state, allowing transient duplicates during swaps
and repeated NULLs. A duplicate repaired by subsequent WAL can pass.
An invalid required value fails even if overwritten later. Catalog flags,
binding each check to its table, and driving the checks remain trusted.

Writing these proofs found a crash bug in the old driver: a process crash
during init or rotation, then a power loss after the restart, could leave a
durable log name and no durable manifest. Recovery now syncs the directory
right after it lists it.

**The engine machine.** `engine::Engine` holds the committer, the log
writer and the checkpointer, and has three lanes. The commit lane decides a
batch (`epoch.rs`: `validate_batch`, apply, encode) and `submit`s its
record. The log lane takes `LCmd`s: IO, publish, ack, rotated. The
checkpoint lane takes `KCmd`s: sealed, image, IO, done. The engine owns the
trigger and the boundary. A run starts when the log has grown by
`checkpoint_bytes` since the last rotation, or on an explicit request (a
run in progress whose boundary is the newest submitted epoch serves the
request). The run seals the committer at the newest submitted epoch `b`.
The log lane rotates to generation `g` once every epoch ≤ b is
acknowledged. The driver holds the immutable cut at `b` and streams
records to `ckpt.<g>` with `log_gen = g`. A `BeginImage` fact reserves
the generation before exclusive creation. Each `ImagePart` is framed
outside the engine lock. The machine checks its id, epoch and first
block, then appends at the current end. `Seal` records a request only
after the last successful write. The normal sync and manifest protocol
follows. Aborting a build leaves unreferenced bytes for later GC.
Nothing reads a clock: a waiting caller sleeps on a condition variable
until its epoch is published or the database is poisoned.

`commit.rs` runs the lanes in one of two drivers, with the same step
functions. Normally each lane is one thread that sleeps while its lane is
idle. With `Options::sim` (a seed) there are no threads: a caller that
would block steps lanes in an order drawn from the seed until it can go
on, and a state in which no lane can move is reported as a bug
(`tests/sim.rs`). The simulator takes the commit lane's decision and its
submission as two steps, so that other lanes run in between. It catches
a lane's panic as the thread driver's `LaneGuard` does, and a dead lane
never steps again. A commit can be sent without a wait
(`Connection::commit_pending`), so an epoch can batch several
transactions. In the simulator only, the drivers count the branches that
the simulation test must reach (`clank::sim`): the failure exit of each
wait, each failure branch of a commit, each batch of two or more, and
each corrupt read that the page cache or recovery detects.

### Corrupt reads

The restart theorem requires `truthful` through `tq`. In particular a
successful read must deliver the entire file. A prefix ending on a valid
record boundary can silently lose acknowledged commits. `read_exact_at`
retries interrupts and positive short reads and rejects zero progress
or an impossible byte count. The `read.eof` marker ties the error return
to a test in `checks/hypotheses.txt` under LLVM coverage. The simulator
injects early EOF on intact manifests, checkpoints and logs, requires
open to fail, then retries and checks the recovered model. These checks
still rely on an accurate file length and truthful bytes from the VFS.
Coverage establishes execution only and cannot establish the contract.

The proofs assume that a synced block reads back exactly (environment
assumption 1 in the trust ledger). A real device can break this: a
flipped bit, a read of another offset, or a lost write that leaves an
older version of the block. The simulator breaks it on purpose, and
`tests/corrupt.rs` pins each case. What a corrupt read does, by kind of
file (`durability::FileKind`):

* **Page file.** Every read is checked (Page cache above). A bad page
  fails the statement with `Corrupt`. In the commit lane, it fails the
  database, as a failed page write does. In the checkpoint lane, it fails
  the checkpoint only.
* **Checkpoint.** A bad block leaves fewer valid blocks than the manifest
  names, and the open fails with `Corrupt`.
* **Manifest.** Each slot has a CRC32C. With no valid slot, the open fails
  with `Corrupt`. A bad newer slot makes `recovery::pick` take the older
  superblock. If its checkpoint or a log it needs is gone, the open fails
  with `Corrupt`. If they are still there (a crash came between a
  checkpoint's manifest sync and the removal of the old files), the open
  gives the full state, and recovery removes the newer checkpoint,
  because the superblock it took does not name it. Before it removes a
  file, recovery writes the superblock it took, with the sequence number
  one lower, over the other slot (here the newer one) and syncs the
  manifest (P5). So when the slot reads well again, no slot names the
  removed checkpoint, and the open takes the same superblock. Recovery
  relies on its read of the slot of the superblock it takes: a read that
  turns both slots at once into valid superblocks is not covered.
* **Log.** `recover` stops at the first block that is not valid: a bad
  synced block, or the torn tail of a crash. Each block has a mark, the
  number of blocks of its log that were synced when its record was
  framed, and the writer frames a record only when every earlier block is
  synced. So after a crash, no valid block past the synced blocks has a
  mark past them (`lemma_tail_crash`). Recovery reads the blocks past
  the point where `recover` stops. If a valid block there has a mark past
  that point, a synced block is bad, and the open fails with `Corrupt`
  (`RFail::LogCut`, found by `tail_witness`). If a later generation holds
  a record, that record's epoch does not follow the cut, and the open
  fails with `Corrupt` too.
  If no witness rejects the cut, the driver rereads the first block
  that produced Stop on the same immutable log. A disagreement fails
  open before executing the next command. A short read must complete.
  `LogStream::feed` proves that every invalid block produces Stop.
  The scanner retains the first Stop and proves the saved bytes and
  offset belong to its input. The driver still owes issuing that read
  on the right file and rejecting a failed comparison. No extra read is needed on clean logs.

  A consistently bad block in the last write of the last generation
  with records still looks like a torn tail. Recovery can discard
  acknowledged commits and reuse their epochs. Distinguishing those
  histories needs durable evidence beyond that write. A shutdown seal
  would only cover clean shutdowns. See environment assumption 1.

The manifest write does not weaken a theorem: recovery still hands out
the superblock it took, on every crash image (`theorem_restart`), and P5
states the removal rule (`unnamed`). The log check does not weaken a
theorem either: on every crash image it passes (`theorem_restart`).

In the simulator, the page cache and recovery count each corrupt read
they detect under its kind of file (`FileKind::corrupt_counter`), and the
default seeds must reach each counter (`MUST_REACH`). The simulator
refuses a file that has no kind, and fails if the counter of a kind that
the database opens is not in `MUST_REACH`. A new kind of file does not
compile until it has a counter and the simulator can corrupt it. The
simulator injects transient corruption even into the last acknowledged
record. Default seeds must detect both a later sync witness
(`corrupt.log_cut`) and inconsistent reads of the proposed cut
(`corrupt.log_inconsistent`). After
an open that a bad manifest slot rolled back, the simulator opens the
database again with good reads, and that open must succeed with the same
state (`corrupt.rollback_reopened`).

### Memory limits

`Options::memory` (`MemLimits`) sets three byte limits: per statement, per
transaction and per database (default: none). The limits count the
vectors that the query kernels grow, not all the memory a statement uses:
rows, the buffer pool, the write buffer and the other items under "Not
under a budget yet" below are not counted. A statement whose counted
allocations exceed a limit fails with `Error::OutOfMemory`, changes
nothing, and gives back every byte it charged; the connection, its
transaction and the database stay usable (`crates/clank/tests/memory.rs`).
Spilling to storage comes later.

* **Allocator parameter.** The verified kernels that fill a query's
  collections are generic over the allocator `A` of those vectors:
  `Storage::scan` and `scan_where` (the leaf slices), `select`,
  `eval_list_exec`, `JoinTable::build` (bucket heads and chains), `probe`,
  `hash_join` and `distinct_rows`. They grow a vector only through `try_push`/`try_filled`
  (`clank_spec::mem`, verified): `try_reserve(1)`, then `push`. Rows
  (`concat_row`, `pad_row`, `eval_list_exec`, `Leaf::row`) reserve their
  exact size first. Each kernel's contract allows exactly one extra
  outcome: `or_oom(r, s)` says the result equals the spec result `s` or is
  `Err(OutOfMemory)`; the store's `scan` and `get` can also fail with
  `Io` or `Corrupt` from a page load. A refused allocation is therefore an
  `Err`, never an abort, whatever allocator is passed.
* **Metered allocator.** `clank_spec::Metered` implements `Allocator`: it
  charges each block's size to a `Meter`, takes the block from `Global`,
  and refunds the meter on free. It is the only unverified code on the path
  (four lines in `checks/trust.txt`). The kernels never call it directly;
  it can only make an allocation fail, which their contracts already allow.
* **Nested budgets** (`crates/clank/src/mem.rs`). A `Budget` is an atomic
  byte counter with a limit and an optional parent. A charge succeeds only
  if it fits under every limit on the path to the root, else nothing stays
  charged. The database budget lives in the shared state, each transaction
  has a child of it, and each statement has a child of its transaction's
  on the stack, so all of a statement's vectors are freed (and refunded)
  when the statement returns. Library sorts that allocate on their own
  hold their scratch size from the budget (`Budget::hold`) while they run.
  `Database::memory_used` reports the bytes charged now.
* **Cost.** A level without a limit is not counted: a budget's parent is
  the nearest enclosing budget that has a limit (`Budget::nest`). Without
  limits (the default) statements share no counter and a transaction
  allocates no budget. With a database limit, every allocation of every
  statement updates one shared counter. When every statement charged it,
  point lookups on 8 threads fell from about 6M to 2M per second. Without
  limits, point lookups are within noise of the unmetered engine, and a
  range sum is about 4% slower: its aggregate output is copied into the
  budget and the result is copied out (two small allocations).
* **Why this design.** Passing the allocator keeps every growth step inside
  verified code and puts the whole budget logic in safe glue; the trusted
  part is one 20-line forwarding shim. A trusted fallible `Vec` wrapper or
  a global allocator would add trusted code to every kernel or affect the
  application.
* The result of a SELECT is moved into a vector on the global allocator
  when it returns (the outer vector only): it belongs to the caller.
* The library never sets `#[global_allocator]`; an application may.

Not under a budget yet (`backlog/query-state-budget.md`):
* the rows themselves (`Vec<Value>` and text payloads) and `Arc` control
  blocks: rows are reserved fallibly but on the global allocator;
* aggregation (`clank_exec::group`): its group table, DISTINCT value sets
  and output come from the global allocator and grow infallibly (the
  output is moved into the budget after it is built);
* the list of per-morsel results that `par_map` returns (each result is in
  the budget for metered kernels). Parallel shared sums also allocate
  bounds and inline partials globally, at most one per worker and at
  most 128 for the 1024-page window and eight-slice minimum morsel;
* the UPDATE change list, the transaction write buffer, the commit pipeline
  and checkpoints;
* most ORDER BY queries still sort all rows even with LIMIT. For eligible
  grouped queries, rank selection saves projection and sort work but still
  materializes every group before charging the statement for row handles.
  A small limit on results does not bound hash table memory;
* text concatenation (`concat_bytes`) and `Column::get` still allocate
  infallibly;
* the buffer pool: it counts leaves (`Options::pool_pages`), not bytes,
  and its frames and the leaves it decodes come from the global allocator.

### Query execution

* **Expressions** bind to the verified expression language; constructs it
  cannot express exactly are rejected, never approximated (BETWEEN and IN
  lower to their textbook definitions). `eval` follows Q1: when one side
  of AND or OR fails, it evaluates the other and returns FALSE (OR: TRUE)
  if that side decides, else the error; a run without errors evaluates as
  before, left to right, and stops at a decisive left side. WHERE and ON
  take AND, OR and NOT apart as `test` does (`ptest`, `test_in`).
  `lemma_eval_refines` and `lemma_pred_refines` prove that both refine the
  spec on the lowered expression: a value is the spec's value, an error
  is one of the spec's errors.
* **Plans**: a connection keeps the parsed statements of each SQL text and
  the plan of each SELECT in it. Binding reads the definitions of the named
  tables and no parameter value. A parameter stays a `Param` node until a
  run fills it in, and it is equal only to itself. So the GROUP BY and
  ORDER BY matches and the merging of equal aggregates are the same for
  all values. Each run evaluates LIMIT and OFFSET, splits the key range and
  places the join conjuncts again. Before a run reuses a plan, `is_current`
  looks up each table by name in the transaction's catalog and compares
  every field of its definition with the bound one. DDL in the same
  transaction, in another connection or earlier in the same text makes the
  next run bind again. There is no global version counter.
  `Connection::plans_built` counts SELECT plans. UPDATE retains the bound
  assignments, predicate and key shape for one immutable statement and
  checks the same definition equality on every execution. A fresh binding
  lowers each assignment before binding the next to preserve error order.
  Index definitions can change independently of the table definition.
  UPDATE always chooses access paths and applies constraints using the
  current transaction.
* **Single-table SELECT**: `scan_bounds` narrows the scan to the key range
  that `split_key_range` extracts from the WHERE clause and returns the
  residual predicate (the conjuncts the range does not decide, in order;
  for `id BETWEEN ? AND ?` nothing is left). That is for a table keyed by
  one INTEGER column; for any other key, the range is the byte prefix
  that equality conjuncts give the leading key columns, and the residual
  is the whole predicate. The eager reference `scan_where` proves that the
  slices with the residual give the result of the whole table with the
  predicate, for `select_spec` and `group_agg_spec`, whenever the latter
  succeeds; and, per row (`restricts`, which UPDATE, DELETE and the scans
  of a join use), that no row outside the range satisfies the predicate
  and that inside it the residual filters as the predicate does. It has no
  precondition: `pk_consistent` comes from the table's type invariant
  (`Keyed::key_def`, Storage). `select`
  (verified: equal to a left-to-right fold over the scanned rows) does
  filter, projection and limit directly over leaf slices. From 32K
  input rows, scans can use parallel morsels
  (8 leaves or 4096 materialized rows). Aggregations use at least
  that much work per morsel, with at most one partial per worker
  because the final merge is serial. Finite budgets disable partials
  for GROUP BY and DISTINCT aggregates. Results are concatenated or
  merged in scan order. A scan with a LIMIT runs sequentially and stops at the
  limit.
* **Vector path** (`clank_exec::vector`): a scan of at least `VEC_MIN`
  rows evaluates WHERE (in `select` and in aggregation) and the aggregate
  arguments (except grouped DISTINCT) on a batch of up to `BATCH`
  (256) rows of one leaf at a time, instead of on a `Value` per row.
  `vec_eval` reads a column in place (no gather, no copy of a text), keeps
  a literal scalar, and runs each operator as a plain loop over fixed-size
  lane arrays that the compiler vectorizes. An integer operand is a
  borrowed `Lanes` view (a column's slice or a computed array) or a scalar
  (`IntOpd`); there is one kernel per operand shape (`arith_ll`,
  `arith_ls`, `cmp_ll`, `cmp_ls`) and, inside it, one loop per operator,
  so the loop has no branch on the operator. A kernel writes its result
  array in place, and `vec_eval` borrows its operands' results. Boolean
  lanes are one byte each, and AND, OR, NOT and the masks are branch-free
  (`kleene`, `open_lanes`). Its contract (`holds`) is `eval` on every
  active lane. A kernel returns `None` when an active lane would fail
  (overflow, division by zero, a type error) or when it does not handle the
  operands (`||`, a comparison of booleans, a literal operand of AND or
  OR, an expression deeper than `VEC_DEPTH`). Then that batch and the rest
  of the scan run on the verified per-row path, so the vector proof covers
  only batches without an error, and the first error in row order, LIMIT
  and the error rules of AND and OR stay exact. AND and OR evaluate their right side only on the lanes that their
  left side leaves open, so a guard like `x <> 0 AND y / x > 1` stays on
  the vector path. `select` keeps a mask per batch and projects each kept
  row as before. Aggregation folds each kept lane into its group through a
  `LaneRow`, a row view over the lanes, so the key hash and compare read
  the lanes without a copy, and `Acc::update_ref` takes the value by
  reference. A one-column integer key in `0 .. 4096` finds its group by
  direct indexing (`dmap_ok`) instead of hashing. The contracts did not
  change (`select` = `select_spec`, aggregation = `group_agg_spec`), so no
  caller's proof changed. For ungrouped DISTINCT, `LaneArg` borrows a
  single argument for the set lookup. Only a miss copies it into the set,
  which can outlive the input window. A set still grows with cardinality.
  Small feeds below `VEC_MIN`, grouped DISTINCT, joins, projections and
  scans over materialized rows (`Source::Rows`) still run per row.
* **Parallel SELECT** (`clank_exec::morsel`): `select_morsels` cuts the
  scan into morsels, runs `select` on each through `par_map`, and
  concatenates the results in scan order (`concat_rows`). It is proven
  equal to `select_spec`. When several morsels fail, it returns the error
  of the first one in scan order, the error the sequential scan returns.
  `project_morsels` (projection over materialized rows, with LIMIT),
  `sel_morsels` (WHERE and projection over materialized rows) and
  `filter_morsels` (WHERE over materialized rows; the kept rows move to the
  front in place) work the same way. `lemma_chunks` is the common step: a
  spec that splits over `a ++ b` (`lemma_sel_split`, `lemma_keep_split`,
  `lemma_join_split`) equals the concatenation of its morsel results.
* **Aggregation**: COUNT/SUM/MIN/MAX (± DISTINCT), GROUP BY, HAVING (a
  predicate over the aggregation output row). Group key order breaks ties in ORDER BY.
  Each aggregate is a verified accumulator (`clank_exec::Acc`): `update`
  refines one step of a left fold over the argument values, `finish` refines
  the SQL result, and `merge` refines the combination of two folds.
  `lemma_fold_merge` proves that merging the folds of `a` and `b` equals the
  fold of `a ++ b`. MIN/MAX use `val_lt`, the order on values (see
  Order).
  All aggregation runs in verified code (`clank_exec::group`).
  `group_agg_spec` is a left fold over the scanned rows. Per row: WHERE,
  the argument list (its first values are the group key), then each
  aggregate of that row's group in order; the first error in row order
  wins. Groups come out in first-occurrence order. Unless rank selection applies, std's
  `sort_unstable_by` puts them into key order with `row_order` (see Order). A DISTINCT aggregate keeps
  the values it has taken: it skips NULL and values already taken, and
  passes every other value to the accumulator. Without GROUP BY there is
  one group: `lemma_group_scalar` proves the result equal to
  `scalar_agg_spec`, and
  `lemma_scalar_columns` shows that each output is `agg_spec` of its own
  input column. `group_agg_leaves`/`group_agg_rows` cut the input into
  morsels, run them through `par_map`, merge the morsel tables in scan
  order, and are proven equal to the fold, including which error is
  reported. `lemma_group_merge` is the step: within 2^63 − 1 rows, the fold
  of `r1 ++ r2` is the merge of the two folds. For DISTINCT this needs
  `lemma_step_err`: a value accepted once is accepted from every state, so
  taking it in a later morsel instead of an earlier one cannot change an
  error. Each row does one hash lookup of its group key, and copies the key
  only when the group is new. `lemma_group_agg` (`clank_exec::lagg`)
  proves that the fold refines the spec's `aggregate` (`rel_ok`): a failed
  fold names an error of some row, and a fold without one has the groups
  of `group_keys`, each with the `agg_ev` of its rows. `run_plan` runs the
  aggregate node with `group_agg_rows` (`agg_rows`).
* **DISTINCT**: first occurrences in order, NULLs equal; applied before
  ORDER BY, which must use output columns only.
* **Order** (`clank_exec::order`): there is one order on values, `val_lt`.
  NULL < BOOLEAN < INTEGER < TEXT, false < true, integers by value, and
  text bytewise. MIN/MAX, the order of groups and ORDER BY all use it. Three
  comparators return `Ordering`:
  * `val_order` compares two values in `val_lt`;
  * `row_order` compares two rows in `row_lt`: the first position where
    they differ decides, and a proper prefix comes first. Groups are sorted
    with it; their keys lead each row and differ, so this is key order;
  * `sort_order` compares two rows in `sort_lt`, the order of ORDER BY. The
    first key on which the rows differ decides. Under one key, NULLs come
    first or last (`nulls_first`), and other values follow `val_lt`,
    reversed for DESC.

  Each comparator is proven to match its relation: `Less` exactly when the
  first argument comes first, `Greater` exactly when the second comes
  first, and `Equal` exactly when they are equal. For `sort_order`, equal
  means equal on every key (`sort_eq`). Each relation is proven
  irreflexive, transitive and total, and `sort_lt` gives the same result
  for rows that are `sort_eq` (`lemma_sort_eq_congr`). The glue's sorts
  need this: std's `sort_by` and `sort_unstable_by` and rayon's
  `par_sort_by` sort as stated only by a total order, and since Rust 1.81
  std's sorts may panic when the comparator is not one. Text compares eight bytes at a time as big-endian words
  (`bytes_cmp_exec`, proven equal to the bytewise `bytes_cmp`).
  `run_query` does not trust a sort: `sort_rows` (`clank_exec::lsort`) is
  a stable merge sort by `sort_order`, proven to keep its rows as a bag and
  to leave them sorted as the spec's `sorted` (`lemma_sorted_spec`). It
  runs on one thread.
* **Joins**: left-deep chains of inner, LEFT and comma/CROSS joins. Each step
  is a hash join (key columns from `l.x = r.y` conjuncts; build side = the new
  table) with a residual predicate, and LEFT JOIN padding. `join_morsels`
  builds the table once and probes it with morsels of left rows on all
  cores. It is proven equal to `join_spec`, so it keeps nested-loop output
  order and reports the first error in left-row order.

**Snapshot counts.** Every immutable inner node caches the sum of its
children's row counts, saturated at `usize::MAX`. The tree invariant
relates that number to the entries under the node. `table_count` proves
that the root count equals the unfiltered, ungrouped `COUNT(*)` result
of `group_agg_spec`, including on empty input. Saturation or a count
above `i64::MAX` sends execution through the normal aggregate. The SQL
driver recognizes the query shape, records a full-table read even for
an empty table, and applies HAVING, projection and limits normally.
The trust ledger exercises both the shape check and read registration.

**Borrowed results.** `query_each_ref` visits nonblocking single-table
scans a row at a time. Rust keeps the window alive through each callback.
`project_refs` proves agreement with expression evaluation for each row
and borrows direct text columns. The callback buffer is metered. Computed
text payloads remain unmetered. The verified delivery cursor separates the evaluation bound from
the requested output range. It proves exact slice membership and the
same remaining bounds after arbitrary window splits. A failed projection
or callback returns its error without a continuation. The driver owns
filtering, scan advancement, hidden columns, SQL bound selection and
callback invocation. A callback error stops
the scan before later SQL errors. Tests compare results and errors with
owned queries and update a later page through another connection during
delivery. The benchmark uses borrowed YCSB scans for each engine. Separate
Clank instruction and allocation controls retain the owned queries.

**Join input projection.** The driver collects all ON, WHERE and consumer
dependencies, including hidden sort keys, grouping and aggregate arguments.
For reordered counts it marks the checked expressions in execution order.
After a failed attempt it resets the mask for the original layout.
Wide masks charge the statement budget. The verified projection replaces
unreferenced slots with NULL, avoiding copies of text payloads while
retaining full row widths. The masking lemmas prove scalar and predicate
agreement under dependency coverage and composition across joins and
NULL padding. The completeness of the driver’s expression list and the
layout at every join step remain trusted.

**Join order.** An ungrouped scalar `COUNT(*)` can consume a bag. For
three or more inner inputs, the planner explores connected left-deep
orders along equalities between single-column unique keys. A row of any
member of a connected subset can identify at most one matching combination.
The smallest filtered input estimate therefore prices the subset independent
of arrival order. Repeated aliases have distinct positions. Search uses
resident range counts, integer endpoints and complete unique equalities.
The model charges for seed, build or binding probes, and intermediate
rows. It reuses join prices as proxies for scan and copy work.
These estimates never narrow an actual scan.

The frontier and retained winners use the statement allocator. Up to
64 alias bits, 4,096 groups and 32,768 transitions bound planning work.
Binding, expression copies and routing maps remain outside the budget.
Unsupported properties, exhausted search or failed validation keep the
source order. If reordered execution runs out of memory before returning
rows, the driver releases its intermediates and retries the original order
on the same snapshot. Extra read dependencies can cause conflicts.

`checked_predicates` checks the permutation, alias widths, column routing,
totality and one output per source clause. It proves equal evaluation on
corresponding alias rows. The driver still recognizes the consumer, binds
schemas, splits and places conjuncts, and supplies those rows. Bag equality
for the executed join chain remains a proof obligation. Exhaustive small
graphs check search costs against all connected permutations. SQL tests
exercise both directions of selective self joins with zero cache frames.

**Batched hash joins.** With a finite budget, two-table aggregates
can consume an equijoin in order when its predicates are total and
the right input has no searchable binding. Primary scans deliver one
left leaf at a time. The ordinary access window still decides whether
a secondary lookup can answer the left scan. Build the right table
once at the first non-NULL probe. On refusal, split a probe batch
before feeding any of its rows. Apply post-join filters after padding.
`lemma_join_split` covers the partition and `GroupFold::feed_rows`
proves ordered continuation. A row error persists under every suffix.
Only finish narrows SUM. The SQL driver still owes precise partitioning,
filters, snapshot dependencies and precedence of upstream failures.
The right build and the matches for one left row must fit. Payloads,
groups and DISTINCT sets still need accounting and spill.

**Runtime join filtering.** `ProbePaths` enumerates access paths that
a left row can narrow. Local equalities and a left binding can together
extend the primary prefix or complete a secondary key. Each probe combines
the local predicate with the current binding. Switching to a hash build
drops only the binding. For a LEFT JOIN, local ON filters run before
padding and WHERE filters on the padded side stay after the join.
Predicate placement and conjunction remain trusted Rust code.

For a single left row either plan takes one scan. For multiple rows,
`JoinCosts` prices separate probes against building the filtered right
input once. Both alternatives use the transaction snapshot, including
local writes. Probe locality uses the full table statistics. Build
pricing uses `pick_access` on the local predicate alone. It estimates
candidates before residual filtering from an integer span, a complete
primary key, an observed secondary range or the table size. For a
bounded primary range a one-leaf inspection can establish the exact
candidate count and footprint when the range fits. For a longer range,
price the first slice plus cached row and page counts for the remaining
span. Only boundary paths need descent. The last leaf can overstate
cardinality. Verus proves that the range walk returns at least the
saturated count of entries in the key range. Tests compare
estimates to leaf handles, and SQL never relies on their accuracy for
results. Build admission estimates retained left handles, right handles,
fixed cells and hash arrays. Payloads, vector growth, output and
concurrent charges can still exhaust memory. Secondary estimates
include index leaves and up to one base page per hit. Estimation can
perform extra I/O and surface storage errors. It discards its handles
and never justifies skipping execution or recording fewer dependencies.
An empty estimate still requires a real scan to observe the gap.

`ScanPolicy::join_cost` can replace the formula. The default charges scans for estimated
base leaves beyond capacity. With no frames each probe pays for its
tree descents. With a cache, the first binding can warm the path.
After that, observed page reads per probe price the unopened suffix.
The driver counts successful page file reads on the current thread
around the synchronous scan. Eviction by other queries can change
this estimate. A nested scan can inflate it. The counter supplies
no rows, key bounds or validation decisions. The default page price
comes from local measurements of read and decode time in `join_prices`
with zero frames versus a warm pool. See
[the comparison procedure](backlog/plan-in-glue.md#join-pricing-experiment).
The model declines a build if the estimated candidate handles alone
exceed a configured limit. This can overestimate filtered output.
Actual allocation checks still apply, including on mandatory fallbacks.

`join_probes` proves that count and, for zero, equivalence to the same
join with an empty right input for every possible right relation. This
covers a whole input and individual rows of a split join. A NULL in any
equality key needs no right scan or right read dependency. LEFT padding
still uses the join kernel. The driver must use the same plan and left
slice for the check and the join. The initial estimate
assumes one hit per probe. Reprice the remaining probes using the
current range size. If the actual scan uses a local-only path,
an incomplete window, a full scan, an expensive range or a declined
predicate, hash the locally filtered input once for
the unprocessed left suffix. A discarded scan can add conservative
read dependencies.

Each probe uses `singleton_probe` with that row, the normal scan and
read tracking, and the original join condition. For typed right inputs
the proof preserves ordered results, duplicates, LEFT padding and
residual errors. `lemma_join_split` gives the composition law for
consecutive slices including the first error. The Rust loop still owes
the correct partition, schema, plan, snapshot, scan and concatenation.
`join_probe` in the performance gate measures 100 parameterized self-joins
against 20,000 rows. Run
`cargo run --release -p clank-bench --example join_prices` to compare
forced hash, forced probes and the default choice across cardinalities.
The default prices approximate warm integer lookups and build costs in
nanoseconds. Cold reads, projection width, duplicate keys, parallelism
and memory pressure can change the crossover. `ScanPolicy::join_costs`
can replace the prices without controlling query semantics.

**Join planning rule.** The reference semantics is the nested loop that
evaluates each step's full ON on every pair and then WHERE on every row. A
conjunct is *total* if the static check `pred_total` shows it cannot fail on
rows of the declared column types (comparisons of same-typed operands, IS
NULL, NOT/AND/OR of those; not arithmetic, which can overflow). Only total
conjuncts move: into a table scan (where they also feed `extract_key_range`),
into hash keys, or to right after the step that introduces their last table.
Non-total conjuncts stay at their reference position, in original order. A
LEFT JOIN takes pushdown only into its right input, and WHERE conjuncts on its
right table run after the padding. Consequently every non-total conjunct is
evaluated only on rows where the reference evaluates it, and the plan returns
the reference result whenever the reference succeeds. The full argument is
in the module documentation of `crates/clank/src/sql/join.rs`.

Known limitation: an equality whose sides are arithmetic (`r.id = l.x + 1`)
is not total, so it cannot become a hash key, and the step falls back to
evaluating it as a residual on all pairs.

## Verification status

| crate         | verified items | what is proven                                                     |
|---------------|---------------:|--------------------------------------------------------------------|
| `clank-spec`  | 293 | secondary equality range and suffix, value model, the meaning of byte keys and of plans (`clank_spec::keyenc`, `clank_spec::plan`), the rewrites of plans, each proven to keep the meaning (`clank_spec::rewrite`, `clank_spec::congr`); the key encoding keeps the order of the values and is injective (`proof_enc_keeps_order`, `proof_enc_injective`); `Key` (a word or bytes, viewed as bytes) and its order `key_less`, on slices eight bytes at a time (`bytes_less`); `KeyDef::key_of` = `row_key`; `apply_ops`, catalog and key lemmas, `apply_ops` keeps `pk_consistent` (`lemma_apply_pk`) and its check `ops_pk_ok`, fallible growth (`try_push`, `try_filled`); secondary prefix parsing and adjacent uniqueness (`clank_spec::key_split`), the content of a secondary index (`clank_spec::index`): the index key of a row determines its table key (`lemma_index_key_injective`), and the changes `index_ops` of a sorted batch, applied to the index of a table, give the index of the changed table (`lemma_index_ops`) |
| `clank-store` | 378 | word-key suffix splitting at the byte target, early splitting of fresh short-key text batches, checked primary suffixes, sharing unchanged columns across aligned replacements, `Storage` interface over byte keys; `Keyed` (type invariant `pk_consistent`: each tree key is the encoding of its row's key columns, kept by `Keyed::apply_checked`); PAX leaf (keys as words or as byte strings in one buffer, `Keys`, `BKeys`) and COW B+tree over a page store refine `entries`/`apply_ops`/`entries_in_range`; ordered leaf loader (schema, order, key correspondence and exact concatenation on success), leaf codec (`decode` accepts exactly the encodings); buffer pool (capacity, no pinned or dirty eviction, refines a map from page to bytes) |
| `clank-txn`   | 110 | deferred put membership and overlap, exact range union (`try_extend_range`), `validate_batch` (its union of committed writes is a `WriteSet`, whose type invariant is the key order `History::push` needs), `coalesce` and `coalesce_checked`, `OpRuns` (`into_ops` = right-biased union of the batches pushed), `theorem_serializable` and its witness (`witness_serializable`) |
| `clank-wal`   | 220 | incremental provisional decoding (`RecordCursor`, `RecordBuffer`), codec round-trip (keys, key definitions and index definitions included), an encoding has one record (`lemma_record_inj`), `encode_parts` = `enc_record` of the parts' operations, `into_parts` makes well-formed parts with the given operations and well-formed parts are the grouping of their operations (`lemma_into_parts_inv`), block framing, `recover` under `crash_ok` and as a function (`scan`, `lemma_scan_crash`), no block past a crash's torn tail has a mark past it (`lemma_tail_crash`, checked by `tail_witness`), superblock codec, page frame codec (`encode_page`, `decode_page`: a frame decodes iff it is the frame of some payload at its block); the tables a log gives, with the id and key columns of their indexes (`apply_log`, `replay`, `tables_of`; `lemma_apply_log_cat`, `lemma_replay_cat`) |
| `clank-state` | 107 | `writes_present` checks required values in every put, `ReplayTables` projects DDL and data, `assemble` restores the logical table map; `TableLoader` installs a fresh base table with its definition and exact leaf contents, checking required columns on each push; `IndexTree::unique` checks all pairs by walking adjacent entries across leaf boundaries; `Tables` of `Indexed` table versions (type invariant: the rows keep `Keyed::inv`, and each index tree holds exactly the index of the rows, `index_holds`); `Indexed::apply` applies a batch to the rows and its index changes, derived from the old rows (`index_ops_of`), to each index in the same version; `Indexed::add_index` builds an index from the rows; `Tables::apply_parts` gives `apply_log` of the parts' operations and `Tables::replay` gives `replay` of one record and returns its parts, each fails when the spec is `None`, fails with `ReplayError::Invalid` only then, and otherwise fails only with a storage error; a sorted batch does what its writes do one by one (`lemma_writes`) |
| `clank-durable` | 438 | first rejected WAL block and offset, append-only page protection, published cleanup failures, log writer, checkpointer and recovery machines (including `LogStream` and `CheckpointStream`): P1–P5 (ack ⇒ durable, append-only, fail-stop, checkpoint and GC order, recovery replay order) over the `DiskM` disk model; committer (P7, `lemma_seals`); engine machine (P8, `Engine::lemma_safe`, `cut_ok`; log GC through checkpoint plus recovery, `Engine::lemma_gc`); writer/checkpointer IO disjointness (`lemma_ckpt_keeps_writer`, `lemma_writer_keeps_ckpt`); the lift to one disk over every interleaving of their IO (P6, `Engine::lemma_lift`); recovery leaves no newer log generation or checkpoint (`Recovery::finish`); crash images of the log generations meet wal's `crash_ok` with every acknowledged payload durable (`Engine::lemma_crash`); crash images of the manifest name the start or a requested superblock, whose checkpoint survives with exactly its image (`Engine::lemma_crash_ck`); the frames carry the submitted payloads in epoch order (`Engine::lemma_safe`, `frs`, `co_frs`); recovery on a plan disk (`theorem_restart`) and on every crash image of every engine run, to the records it hands out (Theorem 1, `theorem_durable`) and to the tables they give (`theorem_durable_tables`, `images_hold`); payloads and checkpoint images framed by construction (`Payload`, `ImagePart`, `Checkpointer::stream`, `CkptImage`, `lemma_imgs_ok`); a run that meets every hypothesis of Theorem 1 (`witness::witness_durable`); the page checkpointer's safety properties and crash invariant, built to replace the checkpointer: after a crash the manifest names the current or the next superblock, and the page file holds that superblock's page image (`pager::lemma_pages_survive`); the page checkpointer machine, whose every recorded fact meets them (`Pager`, `pager_ok`) |
| `clank-exec`  | 751 | lazy hash buckets for singleton sets, ordered row batches with persistent fold errors, window delivery, masked join projections, predicate routing across alias permutations, borrowed projection, exact partial SUM merge, `eval`, `select`, `pred_exec`, `eval` and `pred_exec` refine the spec's `ev` and `holds` (`lemma_eval_refines`, `lemma_pred_refines`), `split_key_range`, `scan_where` (the restricted scan selects and aggregates as the whole table; a range of word keys, or the byte range of an equality prefix of the key columns, `lemma_prefix_restricts`), aggregate accumulators, `lemma_fold_merge`, morsel-parallel aggregation with GROUP BY and DISTINCT = `group_agg_spec` (`group_agg_*`, `lemma_group_merge`, `lemma_group_scalar`, `lemma_scalar_columns`), morsel-parallel SELECT: `select_morsels` = `select_spec`, `sel_morsels` and `project_morsels` = `sel_rows`, `filter_morsels` = `filter_spec`, `join_morsels` = `join_spec`, errors included (`lemma_chunks`, `concat_rows`), hash join = `join_spec`, `theorem_join_refines`, `distinct_rows` = `distinct_spec`, `theorem_pred_total_sound`, the comparators `val_order`/`row_order`/`sort_order` match `val_lt`/`row_lt`/`sort_lt`, each a strict total order, and `keys_fit` checks `sort_order`'s precondition; the vector path: `vec_eval` = `eval` on every active lane, `vec_keep` = `pred_holds`, and the batch fold with direct-indexed keys = the per-row fold (`lemma_eval_list_lanes`, `lemma_dmap_keys`); the plan the executor runs (`LPlan`, a view to the spec plan) and `Planned`, which only the proven rewrites change (`Planned::apply`), so it keeps the meaning of the plan as bound; `run_plan` refines the meaning of the plan it runs (`rel_ok`; a projection at the top under a limit may stop there, `lim_ok`, `sel_limit`, `lemma_sel_limit_refines`), its filters by `filter_morsels` and its projections, with the filter below them, by `sel_morsels`, over a scanned table's rows in place (`lemma_filter_spec_refines`, `lemma_sel_refines`), its hash node by a hash join that probes in morsels on the side the node builds (`hash_rows`, `lemma_hash_rows`), its LEFT, semi and anti join node by the rows of each left row (`join_exec`), whose candidates, when ON is a key equality, are the pairs the hash build of the right rows finds (`probe_row`, `lemma_eq_keys`), its aggregate node by the morsel-parallel fold, which refines the spec's `aggregate` (`agg_rows`, `lemma_group_agg`), `sort_rows` and `par_sort_rows` (ORDER BY: a merge sort by `sort_order` that keeps the rows as a bag and leaves them sorted as the spec's `sorted`, `lemma_sorted_spec`), and `theorem_query_results` (Theorem 3) |
| **total**     | **2297** | 0 errors; two `external_body` items (`crc32c`, `par_map`)                 |

`cargo xtask verify` runs Verus on each crate in the image that
`crates/bench/Dockerfile` defines (linux/arm64 on every machine; the
Verus release, with its Z3, pinned by version and checksum; vstd pinned
in the workspace manifest). That run decides, before a push and in CI.
Z3 stops a function's proof at a resource count (30M units by default).
One Z3 binary counts the same for one input on every machine, but the
builds for other architectures do not: on x86-64, `lemma_logs` counted
more than 30M where arm64 counted 7.6M, so a tree that passed on a Mac
failed in CI. The run uses `-V spinoff-all`, one Z3 process per
function: in a shared process, a function's count depends on the proofs
before it, and an edit to one body moved later counts in its module by
up to 98%. With it, a count depends only on the function's body and its
module's definitions; a new definition still moves the counts in its
module (one rose 2.2x). The xtask prints each crate's heaviest
functions as a share of the limit and writes every count to
`target/verify/rlimit.txt` (a CI artifact). For a quick check, run
`cargo verus verify -- -V spinoff-all` in a crate directory; macOS on
arm64 counts the same as the image.

## Testing

* **Verification**: see above.
* **Machine crashes** (`crates/durable/tests/machines.rs`): every crash
  point of small schedules, every crash image the disk model allows at each,
  and every I/O error, run through the machines and recovery.
* **Crash recovery** (`tests/crash.rs`): a deterministic simulated file system
  (`SimVfs`) that loses or tears un-synced writes at random crash points;
  after every crash the database must open without reporting corruption and
  hold exactly the last acknowledged state (or, if a commit was in flight,
  possibly that commit's state), compared with a model. Default 300 seeds;
  `CLANK_CRASH_SEEDS=2000` runs 8000 crashes.
* **Whole-engine simulation** (`tests/sim.rs`): `Options::sim`, one thread,
  one seed for everything: SQL on several connections (interleaved
  transactions, pending commits that the commit lane batches, autocommit
  statements, reads), the order in which the commit, log and checkpoint
  lanes step, explicit and size-triggered checkpoints, power cuts at a
  random I/O, faults in a live database (one failed write, sync, create or
  read, or a lane that panics at its next I/O), corrupt reads in each kind
  of file (a flipped bit, another block, or the bytes from before the
  latest write; Corrupt reads above), crash images, clean
  shutdowns and recovery, over five open/crash cycles per seed. Checked
  against a model: every statement's outcome and every read (a read while
  commits are in flight sees the state after a prefix of them in send
  order), serializability (a committed transaction replayed in commit
  order makes the same statements fail), after a fault an error or a
  correct answer and never a hang, recovery to the acknowledged state (or
  that state plus a prefix, in send order, of the failed commits), no
  internal error, and the same seed gives the same run. The test asserts
  that its counters (`MUST_REACH`) are reached: each fault kind, each kind
  of corrupt read, each failure branch of `commit.rs`, the failure exit of
  each line of `checks/waits.txt`, batches of two or more, and a detected
  corrupt read in each kind of file. An open that a corrupt read fails
  must count it under its kind, and is tried again. Default 3000 seeds
  (about 5 s), and each counter must be reached at least 5 times
  (`MIN_REACH`), so that a change that makes a branch rare fails in that
  change, not later when an unrelated change shifts the random stream;
  `CLANK_SIM_SEEDS=20000` runs about 53K crashes, 813K commits, 14K
  batches of two or more, 90K size-triggered rotations and 15K corrupt
  reads (9K of them fail an open) in 33 s.
* **Corrupt files** (`tests/corrupt.rs`): one test for each kind of
  corrupt file that recovery reports, and one for a bad read of the newer
  manifest slot, after which the database must open again.
* **Concurrency** (`tests/concurrency.rs`): threads running conflicting
  transactions; checks serializability-visible invariants (e.g. conserved
  totals) and that aborted transactions leave no trace.
* **Differential** (`tests/differential.rs`): random DML and random queries
  over two tables — projections, ORDER BY/LIMIT/OFFSET, aggregates, GROUP BY,
  HAVING, DISTINCT, inner/LEFT/comma/self/three-way joins — run on ClankDB and
  SQLite; results must agree (`CLANK_DIFF_SEEDS=2000`: 180K queries, 68K of
  them joins). A second test runs joins, filters and DISTINCT on 60K-row
  tables to exercise the parallel paths.

## Deterministic checks

`cargo xtask lint | verify | test | all` (commands in CLAUDE.md), and
`cargo xtask perf | bench` (Benchmarks). The rules are data in `checks/`,
and this section lists them all: these are the guardrails (CLAUDE.md
says each in one bullet under Rules). A rule fails when the code and its list differ in either direction, so
each list is exact and every addition shows as a line in the diff. The
lint checks the lists' bookkeeping. For the covers in `hypotheses.txt`
it also checks part of the argument: a `test` must run the call and a
`check` must run before it. A `design` cover is only reviewed, and
`covers.txt` counts those. The rules:

* `trust.txt`: everything Verus trusts in a verified crate (trusted
  verifier attributes, `assume`, `admit`, `unsafe`, functions outside
  `verus!`, public exec functions without `ensures`). A token-level scanner
  finds them inside `verus!` bodies, which syn, tree-sitter and ast-grep
  see only as opaque token trees.
* `allows.txt`: every lint suppression.
* `effects.txt` with `clippy.toml`: file system, `Vfs` I/O, threads,
  clocks and blocking channels only in driver files; everything else is
  sans-I/O.
* `ratchet.txt`: counts of restriction lints (`unwrap`, indexing,
  unchecked arithmetic, `as` casts, ...) in the unverified glue. They only
  go down.
* `covers.txt`: counts of the covers in `hypotheses.txt` that no rule
  checks against the code: the `design` items, and the `test` items of
  `theorem` and `lemma` lines (these lines have no call for the coverage
  step to find). They only go down; `cargo xtask lint --bless` writes
  lower counts.
* `deps.txt`: the direct dependencies of every crate. A verified crate
  depends (outside dev-dependencies) only on verified crates.
* `verified.txt`: the Verus item counts, which must also equal the table
  under Verification status. `cargo xtask verify` checks them in the
  pinned image (Verification status).
* `hypotheses.txt`: each call from the glue (the `clank` library and its
  bins) to a verified function with a `requires`, with the clause and what
  covers it; each glue `impl` of a verified trait's method with an
  `ensures` (verified code relies on it, and Verus does not check it
  outside a verified crate; the trait is matched by name, so the glue may
  not rename it); and the hypotheses of each top-level theorem. Clippy finds
  the calls by type: the lint gives it every such function as a disallowed
  method, so rustc's name resolution reports each call, also through a
  function value, a generic or a trait object. Limits: a call in a
  `macro_rules!` body is reported at the macro's definition; the tests are
  out of scope (they are not part of the database), and so is unverified
  code in verified crates (`trust.txt` lists it); implicit calls
  (operators, `Drop`, `Deref`) cannot reach a `requires`, because Verus
  allows none on a trait implementation's method.

  Each cover item says what covers the hypothesis. The lint checks each
  kind against the code:

  * `test NAME` must resolve to one runnable test. The coverage step
    checks the compiled test list and runs each cited test alone by
    exact name. On a `call` or `impl` line it also checks execution of
    each guarded call or a line of the glue method. Plain theorem and
    lemma citations still need human review for relevance. An
    `exercise TEST at SITE` additionally requires the test to execute
    the marked production line. These checks use LLVM source coverage
    (`-C instrument-coverage` in `target/covers`) and require a
    second, instrumented build. That build uses optimization level 1
    without LTO or debug symbols. It keeps release assertions and
    overflow settings. The full suite separately runs at production
    release settings. Limit: a line counts as run when any code on it ran.
  * `check NAME`: on a `call` line, the function that holds the call must
    call NAME before each guarded call, on every path, and go on only when
    NAME passes. The return type of NAME says what passes: `true` for a
    `bool`, `Ok` or `Some` for a `Result` or an `Option` (of anything but
    a `bool`). The lint reads the tokens of the function (`flow.rs`) and
    accepts these shapes. For a `bool`: an `if !NAME(..)` whose block
    returns, breaks, continues or panics; `assert!(NAME(..))`; and a call
    inside the block of `if NAME(..)`. For a `Result` or an `Option`:
    `NAME(..)?` and `let Some(..) = NAME(..) else`. Any other shape fails,
    also a check in a helper function or a macro.
    The lint does not compare the arguments of the check and the call;
    review does. A `theorem` or `lemma` line has no call of its own, so it
    names one: `check NAME before CALLEE in FILE FUNCTION`. An `impl` line
    has no call, so it cannot have a `check`.
  * `ensures NAME`: a verified function with an `ensures`. Verus proves
    the `ensures`; review checks that it gives the property.
  * `invariant TYPE::PRED`: the type declares the invariant, has no
    public field and no derived `Default`, and each public verified
    function that returns a TYPE or borrows one mutably ensures PRED.
  * `design HEADING`: the DESIGN.md section exists. Review checks its
    argument, and `covers.txt` counts these items.

  Three more kinds of line. A `lemma` line lists a proof function with a
  `requires` that no verified code reaches: Verus checks a lemma's
  `requires` only at its calls, so an uncalled lemma's hypotheses are
  checked nowhere. Reachability starts at the verified exec functions and
  the functions the `statement` lines name, and follows calls by name; only
  the outermost unreached lemmas need a line. A `statement` line names the
  Verus function that states a top-level theorem, with its `requires`
  clause for clause, or says `open` and what is missing. A `witness` line
  names, for each stated theorem, a function of a verified crate with no
  `requires` and no trust marker that calls the theorem, and says what
  run it builds. Verus proves the theorem's `requires` at that call, so
  its hypotheses do not contradict each other; without a witness, a
  theorem whose hypotheses contradict each other would verify and prove
  nothing. A call under a condition that never holds escapes the lint,
  so the line's description of the run is reviewed. The status table
  under Verification status and the block between the `theorems` markers
  in README.md must agree with these lines; the lint prints the README
  block, which counts each theorem's hypotheses by cover (proven, checked
  at run time, argued or tested, open).
* `partial.txt`: each public exec function of a verified crate whose
  contract holds only on success. It returns a `Result` or an `Option`,
  and its `ensures` names the result only under `r matches Ok(..) ==>`,
  `r is Ok ==>` or the same with `Some`, so a body that always fails, or
  always returns `None`, meets it. Each line says which errors (or when
  `None`) the function can return, read from the code. The item `backlog/contracts-errors.md`
  shrinks the list.
* `waits.txt`: every blocking call in the database, with what answers it,
  what answers it when the database fails or a lane dies, and the
  simulator counter of that failure exit, which the default seeds must
  reach (the liveness bullet of the Trust ledger).
* README.md: the Layout table lists every crate and marks exactly the
  crates of `verified.txt` as verified.
* Citations: each lemma, theorem and qualified lower-case name (such as
  `Pool::fill`) that DESIGN.md cites in backticks names code that exists.
* The shape of BACKLOG.md (Now and Next, with limits, and the pool that
  the lint generates from `backlog/`), the fields of each item file, and
  that each link to an item file names one.
* `perf.txt`: the instruction and allocation counts of the performance
  gate (see Benchmarks). The lint checks only that it lists exactly the
  bench's workloads; `cargo xtask perf` runs the gate, in Docker.
* The benchmark table under Benchmarks is the one
  `crates/bench/results.json` and `capabilities.txt` give.
* `capabilities.txt`: the basic capabilities of an in-process SQL
  database, as a review against SQLite and DuckDB would list them. The
  other lists check the code against its own claims; this one checks the
  claims against what a database needs. Each line names the `#[test]`
  that shows the capability (it must exist and not be `#[ignore]`d; a
  test of a toy case does not count), or says `missing` and names the
  item in `backlog/` that adds it. `missing.txt` counts the `missing`
  lines; the count only goes down, and `cargo xtask lint --bless` writes
  a lower one. A `missing` line may name the workloads that ClankDB
  cannot run without the capability. The benchmark table shows each as a
  row marked unsupported, and the ClickBench queries these rows name
  must be exactly those that `results.json` records as unsupported.

Also: rustfmt, and clippy with warnings as errors. CI
(`.github/workflows/ci.yml`) and the git hooks in `.githooks` run them.
The pre-push hook also runs the performance gate, so a `perf.txt`
measured on other code (a branch merged after main moved) fails before
the push, not in CI after it.

## Benchmarks

Each workload is measured against the fastest in-process engine for it.
`clank-bench` (the `crates/bench` crate) runs every workload on ClankDB,
SQLite (through `rusqlite`) and DuckDB (through the `duckdb` crate), all
three in process and built from bundled source, and checks that they
give the same answers. `cargo xtask bench` runs it at full size and
writes `crates/bench/results.json`. The table below is generated from
that file and `checks/capabilities.txt`, and `cargo xtask lint` fails if
they differ.

The workloads are in `crates/bench/src/bin/clank-bench/workloads.rs`.
Each TPC-style workload says there how it differs from the real one. The
SQL stays inside what ClankDB implements: INTEGER-family and TEXT
columns, and count, sum, min and max. A workload that needs more is a
row marked unsupported, which names the capability it needs (a
`missing` line of `checks/capabilities.txt`).

* Micro, on one table of `rows` rows: bulk load, checkpoint, point
  lookups, 100-row range sums, a scan with a filter and an aggregate,
  GROUP BY over 1000 groups, durable 1-row commits, and close, reopen
  and first query. For new runs, the reopen timer starts before the last
  connection closes, after a checkpoint and one committed update. It
  stops with the new connection open. The recovered value must match
  both the pre-close read and the other engines. The historical table
  below timed a variable number of updates and excluded closing the
  last connection, so its reopen row is not directly comparable.
* TPC-H-style Q1, Q6 and Q3. Money is integer cents, discount and tax are
  integer percents, and dates are integer days since 1992-01-01. Q1
  returns sums and counts without its three averages. Q3 adds
  `l_orderkey` to its ORDER BY, so that ties have one answer. `lineitem`
  has a surrogate key, the tables have only the columns the queries
  read, and the data is uniform random, not dbgen's.
* YCSB-style A (50% updates), B (5% updates), C (reads only) and E (95%
  short scans, 5% inserts), on ten 100-byte text fields per record. The
  keys are scrambled zipfian (constant 0.99), as integers instead of
  `user<hash>` strings.
* TPC-C-style: New-Order and Payment, half each, one home warehouse per
  thread, on TPC-C's composite primary keys. Payment finds its customer
  by last name 60% of the time, through the index `customer_last` on
  (c_w_id, c_d_id, c_last). There are no other transactions, no remote
  warehouses or customers and no 1% rollback; there are 10 times fewer
  items and customers, 100 last names in each district with 3 customers
  each, Payment takes the middle one by id (TPC-C: by first name), and
  there is no think time.
* ClickBench, as Turso runs it in its CI: the first 1M lines of
  ClickBench's `hits.csv` (999 977 records), with ClickBench's SQLite
  schema and queries (DuckDB runs its own). ClankDB's schema stores the
  Date, TIMESTAMP, CHAR and VARCHAR columns as TEXT and has no composite
  primary key. The 15 queries that ClankDB cannot run are reported as
  unsupported (`backlog/clickbench-sql.md`), in a row for each capability
  they need. Each ClankDB result must equal SQLite's, row for row. The
  exceptions are the 7 queries whose answer is not unique on this data
  (ties under ORDER BY ... LIMIT, and Q18, which has a LIMIT without
  ORDER BY); `clickbench::compare` defines what a correct answer is for
  them. The source and license of
  the query files are in `crates/bench/clickbench/NOTICE`.

All three engines are durable at each commit and hold the data in memory
(the bench's `main.rs` gives the settings). Wall time comes from one run
on a machine that other jobs share, so it is provisional. A ratio is
ClankDB against that engine: more than 1 means ClankDB is better.

**Historical results warning.** The previous release profile enabled
DuckDB's C++ debug checks through Cargo's debug symbols setting. Treat
the DuckDB times and all comparisons that depend on them below as
unreliable until the scoreboard is regenerated. CI checks the resolved
release profile for the bundled DuckDB library before timing it.

<!-- bench:begin: generated by `cargo xtask bench` from crates/bench/results.json -->
Results of `cargo xtask bench` (2026-12-07, Apple M4 Pro, 14 cores, 48 GB, macos aarch64; one run): ClankDB 0.1.0 (04d2e58-dirty), SQLite 3.54.1, DuckDB v2.0.1. 1 000 000 rows, T = 8 threads, sync `full`. Wall time on a machine that other jobs shared while this ran: provisional. Ratios are ClankDB against each engine; more than 1 means ClankDB is better.

| workload | unit | ClankDB | SQLite | DuckDB | vs SQLite | vs DuckDB | vs best |
|---|---|---|---|---|---|---|---|
| bulk load, one transaction | rows/s | 3.87M | 3.28M | 1.23M | 1.18× | 3.15× | 1.18× |
| checkpoint after the load | ms | 162 | 0.67 | 18.9 | 0.0041× | 0.12× | 0.0041× |
| point lookup, 1 thread | q/s | 1.26M | 875K | 3.14K | 1.44× | 401× | 1.44× |
| point lookup, T threads | q/s | 7.23M | 765K | 18.1K | 9.45× | 399× | 9.45× |
| range sum (100 rows) | q/s | 503K | 336K | 927 | 1.50× | 543× | 1.50× |
| scan + filter + aggregate | ms | 2.42 | 25.6 | 1.52 | 10.6× | 0.63× | 0.63× |
| GROUP BY (1000 groups) | ms | 41.2 | 306 | 6.62 | 7.43× | 0.16× | 0.16× |
| durable 1-row commits, 1 thread | commits/s | 205 | 231 | 172 | 0.89× | 1.19× | 0.89× |
| durable 1-row commits, T threads | commits/s | 926 | 217 | 208 | 4.27× | 4.45× | 4.27× |
| close, reopen, first query | ms | 223 | 0.54 | 32.7 | 0.0024× | 0.15× | 0.0024× |
| TPC-H-style Q1 | ms | 72.9 | 1.72K | 22.7 | 23.6× | 0.31× | 0.31× |
| TPC-H-style Q6 | ms | 21.9 | 150 | 6.15 | 6.85× | 0.28× | 0.28× |
| TPC-H-style Q3 | ms | 489 | 230 | 21.3 | 0.47× | 0.044× | 0.044× |
| YCSB-style A (50% updates), T threads | ops/s | 1.82K | 439 | 475 | 4.15× | 3.83× | 3.83× |
| YCSB-style B (5% updates), T threads | ops/s | 17.7K | 4.35K | 3.01K | 4.07× | 5.88× | 4.07× |
| YCSB-style C (reads), T threads | ops/s | 3.13M | 665K | 6.74K | 4.71× | 464× | 4.71× |
| YCSB-style E (short scans), T threads | ops/s | 19.5K | 3.76K | 1.15K | 5.19× | 17.0× | 5.19× |
| TPC-C-style New-Order + Payment, T threads | txn/s | 918 | 213 | 221 | 4.31× | 4.15× | 4.15× |
| ClickBench load (999 977 rows) | s | 14.4 | 13.3 | 13.9 | 0.92× | 0.96× | 0.92× |
| ClickBench, sum of the 28 queries all three run | ms | 1.27K | 4.46K | 225 | 3.51× | 0.18× | 0.18× |
| ClickBench Q19, Q29, Q40 (needs GROUP BY an output alias) | ms | unsupported | 1.83K | 124 | - | - | - |
| ClickBench Q3, Q4, Q10, Q28, Q29, Q31, Q32, Q33 (needs AVG) | ms | unsupported | 2.06K | 135 | - | - | - |
| ClickBench Q29 (needs subqueries) | ms | unsupported | 999 | 63.2 | - | - | - |
| TPC-H, the 14 of its 22 queries with a subquery (needs subqueries) | - | unsupported | - | - | - | - | - |
| ClickBench Q40 (needs CASE) | ms | unsupported | 413 | 38.5 | - | - | - |
| ClickBench Q21, Q22, Q23, Q24 (needs LIKE) | ms | unsupported | 436 | 44.4 | - | - | - |
| ClickBench Q28, Q29 (needs string functions such as length, substr and instr) | ms | unsupported | 1.13K | 71.2 | - | - | - |
| ClickBench Q19, Q43 (needs date and time functions) | ms | unsupported | 672 | 28.5 | - | - | - |

`vs best` is ClankDB against the faster of SQLite and DuckDB on the row. ClankDB is ahead of it on 10 of the 20 rows it runs, and behind on 10: close, reopen, first query (0.0024×); checkpoint after the load (0.0041×); TPC-H-style Q3 (0.044×); GROUP BY (1000 groups) (0.16×); ClickBench, sum of the 28 queries all three run (0.18×); TPC-H-style Q6 (0.28×); TPC-H-style Q1 (0.31×); scan + filter + aggregate (0.63×); durable 1-row commits, 1 thread (0.89×); ClickBench load (999 977 rows) (0.92×). ClankDB cannot run the workloads of the 8 rows marked unsupported; each names the capability it needs, a `missing` line of `checks/capabilities.txt`. On such a ClickBench row, SQLite's and DuckDB's values are the sums of their times on its queries, and a query that needs several capabilities is in the row of each.

ClickBench: ClankDB runs 28 of 43 queries, each with the same result as SQLite's (`clickbench::compare`). Over the 28 queries all three engines run, the geometric mean of the per-query ratios is 6.95× against SQLite and 0.38× against DuckDB. Per-query times are in `crates/bench/results.json`.
<!-- bench:end -->

What the numbers say (one run; each gap is a backlog item):

* Against SQLite, ClankDB is ahead on every workload except four. A
  checkpoint after the load (162 ms against under 1 ms) and close, reopen
  and first query (223 ms against 0.5 ms) are slow because a checkpoint
  writes the whole table and an open reads it all back (`backlog/pages-are-the-truth.md`). TPC-H-style Q3, a join of three tables, is at 0.47×
  (`backlog/faster-joins.md`). A durable commit on one thread is at 0.89×, because
  each one waits for its own sync (`backlog/pipelined-commits.md`). The ClickBench load
  is within 10% of both engines.
* Against DuckDB, ClankDB is ahead on point reads, range sums, short
  scans and every write mix (YCSB-style A, B and E, TPC-C-style, commits
  from 8 threads). It is behind on analytics: scan + filter + aggregate
  at 0.63×, GROUP BY at 0.16×, TPC-H-style Q1 and Q6 at about 0.3×, Q3
  at 0.04×, and ClickBench at 0.18× in sum and 0.38× in geometric mean
  (`backlog/scans-at-duckdb-speed.md`, `backlog/column-batches.md`,
  `backlog/faster-joins.md`).
* The three engines are equally durable: under `--sync full` each commit
  waits for F_FULLFSYNC on macOS. DuckDB's default sync is fsync, which
  on macOS does not flush the drive's cache. With that default, DuckDB
  made 1.6K commits per second on one thread instead of 172, so the bench
  sets its `fsync_mode` to FULL.

### The performance gate

Wall time on shared machines changes by more than the regressions the
gate must find, so the gate counts instructions and allocations instead.
`cargo xtask perf` builds the bench in the Docker image that
`crates/bench/Dockerfile` defines (the one `cargo xtask verify` runs in),
and runs each workload of the bench's
`perf` module under Callgrind, at a small fixed size (20 000 rows, 2 000
TPC-H orders, 5 000 YCSB records and 1 000 operations, 100 TPC-C
transactions), on one thread, with fixed seeds. The `epoch_merge`
series queues 64, 256 and 1024 transactions with four interleaved
composite keys each. It measures the commit pipeline from the first
wait through the last reply. It checks that all jobs share one epoch
and that the table has the expected key sum.

The `shifted_sums` workload checks all 90 results over one integer column.
`group_serial` groups 32,768 rows directly and after a self-join.
Both inputs reach the parallel scan threshold. The allocation count
guards against building redundant partial tables on a single worker.
`group_limit` ranks high-cardinality text groups by frequency,
skips seven and returns ten. `distinct_text` counts 64 distinct phrases
among 20,000 rows. Its allocation count catches a copy on every input.
`distinct_int` counts 10,000 integers, each seen twice. It guards against
a heap allocation for each singleton key. DISTINCT stores one value
inline, while GROUP BY retains arbitrary-width keys. Both use the same
verified insertion order and collision checks. Text payloads still allocate.

The growth check follows the idea of measuring work over input sizes
in [Goldsmith, Aiken and Wilkerson](https://theory.stanford.edu/~aiken/publications/papers/fse07.pdf)
and the [doubling hypothesis](https://algs4.cs.princeton.edu/lectures/keynote/14AnalysisOfAlgorithms-2x2.pdf).
Here each step quadruples the job count. Subtract successive instruction
counts to cancel fixed costs. For work of the form `a + b n^p`, the ratio
of the second increase to the first is `4^p`. The gate rejects a ratio
above 8, the midpoint between linear and quadratic exponents. This
allows the intended sorted-run merge. The cutoff is a regression alarm
specific to this workload. Other input shapes or a smaller quadratic
term can escape it. A phase transition can also trigger it.

Both counts are of the
workload's region alone, not of its setup or teardown, and the bench
takes both itself (`crates/bench/src/bin/clank-bench/measure.rs`). Per
workload, `checks/perf.txt` holds:

* instructions: Callgrind's total (`Ir`) in the region. Callgrind starts
  with collection off, and the bench switches it on and off around the
  region with Callgrind's client request (`CALLGRIND_TOGGLE_COLLECT`,
  five instructions that change nothing outside Valgrind);
* allocations: the allocating calls (`alloc`, `alloc_zeroed`, `realloc`)
  the region makes. The bench's global allocator is the system one with
  a thread-local count, read before and after the region and printed for
  the xtask.

Neither count depends on how Callgrind tracks calls and returns, which
moves with code generation. The gate used to depend on it, and was wrong
both ways. `--toggle-collect` on a region function missed the function's
return, so most workloads also counted the teardown of the connection
and the database after the region (1.4M instructions with the 20 000-row
table, 39% of TPC-H Q6's count). Callgrind's call counts into `malloc`
included calls outside the region (most of a 20 000-row load's
allocations showed up in every workload that loads it) and charged tail
calls to whichever function Callgrind took for the caller.

The gate fails when an instruction count rises more than 1% above its
line, or an allocation count rises at all. `--bless` writes decreases;
an intended rise is a hand edit of the line, reviewed like any other.
The CI job `perf` runs the same command on an arm64 runner (the
architecture of Docker on Apple silicon) and uploads the Callgrind files,
whose per-function self costs show where a rise comes from.

The counts repeat exactly from run to run. ClankDB runs in simulation
mode (no background threads), the workloads draw from seeded generators,
`fixed-random.so` (in `LD_PRELOAD`) fixes the seeds of the standard
library's HashMap hashing, and `glibc.cpu.name=generic` stops glibc from
choosing string routines by host CPU. The image pins the base image by
digest, Valgrind and glibc by version, and the Rust toolchain through
`rust-toolchain.toml`. The 1% is for what can still differ between hosts
(Valgrind passes some CPU details through); allocations do not depend on
the CPU, so they have no tolerance.

## Trust ledger

Everything ClankDB's correctness relies on that is not machine-checked.

**Tools and libraries.** Verus, vstd and the Z3 SMT solver; rustc 1.100.0
and std; rayon; sqlparser (a misparse yields a different query, never a
crash in a kernel). The sort algorithms are trusted: std's `sort_by` and
`sort_unstable_by` and rayon's `par_sort_by` sort by the comparator they
are given, and `sort_by`/`par_sort_by` are stable. The comparators are
verified (see Order).

**Text hashing.** Execution hashes eight-byte words with MurmurHash64A
rounds, folds the remaining bytes with FNV and compares full keys on a
hash match. The hash is local to query execution. Fixed seeds make the
gate repeatable but leave collision chains vulnerable to quadratic work
on deliberately chosen inputs. The hash is unsuitable for durable routing.
Group keys reserve space for result columns only up to the key width.
Each partial table pays this cost until merge.

**Shared integer sums.** `AffineSum` proves that each offset gives the
same result as checked addition followed by the ordinary SUM fold.
The SQL glue accepts one or more plain sums on the same integer
column, with no grouping or residual predicate. The ordinary scheduler splits each
window into morsels. Each worker returns one exact summary per morsel.
For every offset, merging two summaries equals merging their ordinary
SUM states, including arithmetic errors. `lemma_merge_shift_rows` shows
that appending a separately folded slice agrees with feeding it directly.
The SQL glue checks every argument in call order. A bare column has
offset zero and adding an integer on
either side has the same value and overflow condition. Checking both
extreme offsets covers every addition before fetching the next window.
The final sum may return to range through cancellation, so it is checked
only at the end. The matcher, partitioning and merge loop are trusted. A differential
test forces the ordinary fold with a residual that is always true.

**Grouped LIMIT.** For a strict subrange of completed groups with ORDER BY,
no HAVING or SELECT DISTINCT, and only columns and literals in the projection,
`rank_groups` can map sort keys to group columns. It partitions at the end
and start of the requested range with std's `select_nth_unstable_by`, sorts
that range and projects only its rows. It compares by `sort_order` then
`row_order` to preserve the stable sort's tie order. The remapping, choice
of range, tie breaking and std partition are trusted. The differential test
`ranked_groups_match_full_sort` checks the result against full sorting,
including hidden sort keys, NULLs, ties and offsets. All aggregate calls
finish before selection. Fallible projections stay on the ordinary path.

**Trusted code inside verified crates.** `checks/trust.txt` is the
complete list, with reasons; `cargo xtask lint` checks it against the code.
Two `external_body` items:
* `clank_wal::crc32c`, with the uninterpreted spec `spec_crc32c`. No proof
  depends on CRC values.
* `clank_exec::par_map`, the only scheduling code the proofs rely on. Its
  contract is purely functional: the output has one element per input, and
  element `i` satisfies the closure's postcondition for input `i`. It runs
  on rayon's indexed `collect`, which keeps input order; inputs of length
  ≤ 1 run inline. `group_agg_morsels_agree` and the `*_morsels_agree`
  tests of parallel SELECT test every morsel split against the
  single-morsel result and a reference implementation, error cases
  included.

One allocator shim: `clank_spec::Metered` (`Allocator` is an unsafe trait;
four lines in `checks/trust.txt`). It charges a `Meter`, then forwards the
block to `Global`, and refunds on free. The kernels are generic over their
allocator and do not depend on it; it can only make an allocation fail.
`metered_kernels_fail_cleanly` runs the kernels under every limit in a
sweep and checks each result equals the unlimited one or is
`OutOfMemory`, with every byte refunded.

**Library behavior the memory proofs rely on.** vstd does not model `Vec`
capacity. `try_push` relies on the documented `Vec` behavior that `push`
after a successful `try_reserve(1)` does not allocate. `concat_rows`
relies on the same behavior for `append` after a successful
`try_reserve_exact` of the total length. Without it, a refused allocation inside `push` or `append` would
abort instead of returning `Err` (the contracts would still hold, the
process would not).

**Environment assumptions** (the `crash_ok` predicate):
1. blocks written before a completed fsync read back exactly (Corrupt
   reads says what happens when one does not). When one does not, one
   loss is silent: a consistently bad block in the last write of the last log
   generation with records is taken for a torn tail, and the
   acknowledged commits from it on are lost;
2. un-synced blocks may be lost, torn, stale, zero or garbage;
3. the device does not invent a block valid for the current generation and
   position (fresh generations; no CRC32C collision on a torn block). The
   same holds for checkpoint blocks and manifest slots: a torn page, or a
   page past the durable contents that holds bytes no subset of the
   pending writes leaves there, is rejected by its reader (`rejects`);
4. records are encodable and the log fits in `u64` block numbers.
Also: the OS honours `F_FULLFSYNC`/`fdatasync` and directory fsync, and a
real file system behaves as the `DiskM` model says (including: a failed
operation has no effect), and after a power loss leaves a disk that
`crash_disk` allows (as `SimVfs::crash_image` simulates: durable contents
plus a subset of the pending writes, in order, some torn; a name that is
not durable may vanish, and a removed file may come back; and a file is
no longer than its durable contents or the end of one of its pending
writes).

**Errors after a write took effect.** A real write can return an error
after changing a prefix or even the entire requested extent.
For an immediate reopen without a power cut, `writer::lemma_failed_append_prefix`
takes a valid writer trace and an allowed log append. For every byte count
from zero through the full append, the visible log meets `pl_crash_ok`
with at least the acknowledged payloads durable in the WAL recovery model.
This statement concerns the log bytes visible to recovery. It says nothing
about a subsequent power loss or a failed sync.

The simulator tests beyond the no-effect assumption above. It injects both kinds of
error and counts only writes that actually left bytes behind. A separate
test targets log, checkpoint and manifest writes, crashes after the error,
and checks two successive opens against the acknowledged rows. A failed
log append may also survive as a complete transaction. These tests do
not extend the theorem.

Under `SyncMode::Barrier` (macOS F_BARRIERFSYNC), a sync only orders
writes: what it covers reaches the device before anything written after
it, but may still be in the device's cache when it returns. A power loss
then leaves a disk that a crash during some earlier sync could leave
under `Full`, so Theorem 1 holds with a weaker last clause: recovery
returns a prefix that holds every epoch acknowledged before that sync, not
every acknowledged epoch. This reduction is an argument, not a lemma over
`DiskM`. It assumes that all of the database's files are on one device,
that a barrier also orders the directory operations (create, rename,
remove) before it, and that a write from the other lane that runs during
a sync is ordered wholly before or wholly after it. The barrier is one
system call, `vfs::barrier_fsync`, the only
`unsafe` in the glue (`checks/allows.txt`).

**Unverified engine glue** (`crates/clank`):
* SQL binding and planning, including the join planning rule above (a prose
  proof, tested differentially) and `pred_total`'s use for pushdown;
* the plan cache: that binding reads no parameter value, and that a plan
  bound against a definition equal to the current one is the plan that
  binding afresh makes (tested in `tests/prepared.rs` and differentially).
  `SessionSnapshot` pairs a published snapshot with its private copy. It
  can reuse the private catalog across data changes because it pins the
  prior published catalog and compares allocation identity. Catalog changes
  use copy-on-write. The epoch and data roots always come from the new
  publication. `cached_update_tracks_catalog_and_new_rows` checks concurrent
  DDL, rolled-back table id reuse, new unique constraints and key changes;
* LIMIT/OFFSET, DISTINCT placement, HAVING and the projection over the
  aggregation output;
* the sort elision: `ORDER BY` the primary key, ascending, over one
  table's scan skips the sort. Under LIMIT, the verified `scan_total`
  checks whether WHERE and every projection are error-free on all rows
  conforming to the schema. If it cannot establish that, both result APIs
  evaluate the remaining windows without retaining the suffix. This
  preserves the ordered fault rule of `allowed`. Supplying the actual
  schema and lowered expressions, and driving the scan through its final
  window, remain glue obligations (`ordered_limit_observes_suffix_faults`).
  The store's `scan` is proven to return the
  entries in the key range of a key-sorted tree, so the scan is in key
  order. Not proven: that `filter_rows` and `project` keep the row order,
  and that the ORDER BY order of the key column's values is the order of
  their keys (`proof_enc_keeps_order` proves that the byte order of keys
  is `key_lt`, which is not proven equal to the ORDER BY comparator;
  tested differentially). A lookup through an index (below) is in key
  order too: it fixes every index column, so the index keys it reads are
  ordered by the row key that ends them;
* read-set recording in `Txn` — the well-formedness hypothesis of
  `theorem_serializable` (every key a transaction's writes depend on lies in
  a recorded read range). Reads are recorded by construction. The snapshot
  and the transaction's tables are private to `Txn`, and a statement
  reaches a table only through three methods: `Txn::get` records the key,
  `Txn::scan_where` records the scanned range, and `Txn::new_keys` gives
  an INSERT its keys (below). This includes the catalog key: every writing
  transaction reads it and every DDL writes it, so validation orders DDL
  against the transactions that ran concurrently with it. A lookup
  through an index, inside `Txn::scan_where`, records the index range it
  reads and the key of each row it finds. A transaction that writes a
  table with indexes records each key it writes as read: the commit lane
  derives the index changes from the row that the write replaces, so they
  are the transaction's only if that row is unchanged since its snapshot.
  A write to a table with a UNIQUE index records the index range of each
  new row's index key, which it counts. CREATE INDEX reads the whole
  table. An INSERT of a
  row without a key does not meet the hypothesis as written: the key it
  takes depends on the snapshot's largest key (`max_key`, not recorded)
  and on a counter shared by all transactions (`RowIds`). The argument:
  take each allocated key `k` as an input of the transaction, so that the
  theorem applies to the program "insert this row at `k`". That program's
  writes depend only on whether `k` is in use. `NewKeys::alloc` records
  the allocated keys as read, and `NewKeys::taken` records each key whose
  use it checks; it reads the largest key only to skip the lookup of a key
  above it, which gives the same answer. So the INSERT commits only if no
  transaction since its snapshot wrote `k`, and the committed history
  equals a serial run in which each automatic key is a key not in use at
  that point of the run. That is what an automatic key promises (Semantic
  deviations). It is not the key that the serial run would allocate (T1
  with snapshot maximum 10 takes 11; T2 inserts 100 and commits first; T1
  still commits with 11). What stays trusted is that each method records
  all it reads, and that the SQL code reads a scan's leaves only inside
  the slice bounds it is given. The test
  `writes_depend_only_on_recorded_reads` checks this on the running code:
  it runs each transaction again on two snapshots that differ only
  outside the recorded ranges, with the same allocated keys, and asserts
  the same results and the same writes. This is an argument about the
  glue, not a proof;
* `pk_consistent` (each row's tree key is the encoding of its
  primary-key columns) is
  not trusted: it is the type invariant `Keyed::inv` (Storage), kept by
  the check `ops_pk_ok` in `Keyed::apply_checked`, and `scan_where` proves
  from it, with no precondition, that a scan restricted to a key range
  gives the whole table's successful result (SELECT, UPDATE, DELETE and
  the scans of a join). What remains is glue: that `scan_source` filters
  the windows with the residual that `scan_bounds` returns, which is the
  composition of kernels (Query results). A glue bug that writes a row
  whose key columns disagree with its key now fails the statement with
  `Error::Constraint` instead of corrupting later scans;
* the lookup through an index (`pick_access`, `index_lookup`). That each
  index holds exactly the index keys of its table's rows is not trusted:
  it is the type invariant `Indexed::ok` (`ix_ok`), kept by
  `Indexed::apply` and `Indexed::add_index`. What remains is glue:
  `pick_access` builds the looked-up prefix with `KeyDef::key_of` from the
  conjuncts `column = literal` of the predicate. For a full equality
  key, `lemma_index_suffix` proves that interval membership is exactly
  equality of encoded values, including an unbounded interval end.
  `Leaf::primary_suffix` returns the corresponding primary key on
  success. The caller must pass the length of that same complete prefix
  and the correct key shape, use the matching snapshot and visit every
  hit. An in-bounds cut alone cannot establish those facts. The final
  predicate filters extra rows but cannot recover missed rows.
  Tested differentially: the odd seeds of `agrees_with_sqlite` index
  `t` and `u`, and `index_lookups_match_a_scan` compares each lookup
  with a scan. `backlog/verified-index-lookup.md` moves the lookup into
  verified code;
* the preconditions of verified functions that the glue calls, which
  Verus does not check at the call site. `checks/hypotheses.txt` lists
  each call with what covers it, and the lint keeps the list equal to the
  code (Deterministic checks). Most rest on a type invariant that the lint
  checks (`Pool::wf`, `History::wf`, `Engine::inv`, `Recovery::inv`), on
  the `ensures` of the function that made the argument, or on a run-time
  check (`keys_fit` before `sort_order`). Two rest on this ledger: `fill`'s
  bytes (the page cache bullet below), and `pinned.requires` for `victim`
  and `evict`, which every argument meets because `pinned` is a plain
  function with no precondition;
* the commit drivers (`commit.rs`, `epoch.rs`): that each published or
  acknowledged epoch's state and replies are the ones submitted with it,
  that the state kept at a rotation is the state at the boundary (checked
  at run time), and the explicit-request bookkeeping (which run serves a
  request);
* liveness: no theorem says that a waiting caller is answered, or that a
  recovery run ends (`theorem_durable` says how it ends, if it does).
  `checks/waits.txt` lists every blocking call with what answers it and
  what answers it on failure (the lint keeps the list equal to the code).
  The lanes poison the database when the engine refuses an epoch and when
  a lane thread panics (`LaneGuard`), and a checkpoint caller stops
  waiting on poison (tests: `*_lane_panic_fails_the_database`,
  `lane_panic_ends_every_wait`); the simulator fails on a stall, where no
  lane can move and a caller still waits. Each line of `checks/waits.txt`
  names the counter of its failure exit, and the lint fails unless the
  simulation test asserts that the default seeds reach it (with injected
  faults and lane panics). This is a test, not a proof: it shows each exit
  taken, not that every wait ends;
* the durability drivers: the `FileId` ↔ file name mapping, and that each
  `Io` command is executed as issued, takes effect once and atomically
  between the call that hands it out and the report of its result, one at
  a time per lane, and its result is reported truthfully (`truthful`: a
  complete listing and a read returning the page-cache contents).
  The recovery machine also proves `safe_create` on each concrete command
  independently of listing accuracy. It can only request truncation of a
  listed manifest. For missing names it emits `CreateNew`. The driver must
  refuse collisions without changing the existing file. Both operations
  share the same success effect in the disk model. This extra check does
  not establish restart correctness for arbitrary false listings.
  For whole-file reads the driver probes one byte at the reported end.
  The verified `read_progress` accepts completion exactly on a zero count
  at that end and advances only by a positive in-bounds count. The driver
  still supplies the offsets, buffers and observed counts. Consistently
  stale contents or matching false length and EOF remain outside the proof.
  For checkpoints and logs the driver submits each block from consecutive
  64 KiB windows to `CheckpointStream::feed` or `LogStream::feed`. Each accepted block extends the
  exact byte history. Completion proves the same records as the verified
  whole-image scanner. Immutable checkpoints require canonical framing,
  mark zero, the manifest epoch and exact length, including no trailing
  bytes. The driver stages returned records in private state before sync.
  The machine records the replay only after successful sync. We trust the
  driver to apply every returned record once, in order, and publish
  nothing on failure. Log parsing targets 64 KiB of input between attempts.
  A wide operation can grow that interval and the following batch.
  Malformed nested fields can look incomplete through LAST or EOF.
  Checkpoints still buffer one full group. Rebuilding trees also needs
  the page pool, resident routing metadata and temporary storage. The
  fresh-process `reopen_heap` example measures peak requested Rust heap
  during open, excluding allocator overhead, RSS and file cache.
* the loops that call the verified replay, and `checkpoint_records`
  (`state.rs`, `durability.rs`, `epoch.rs`): that recovery hands the
  checkpoint records and log batches to `ReplayTables::replay` in order
  from `ReplayTables::empty()`, adopts staged changes and errors only at
  Commit, discards unfinished groups and calls `finish` before creating
  the next log; that the commit
  lane applies each epoch's parts to its tables with
  `Tables::apply_parts`, the same parts it encodes with
  `Payload::encode`, in epoch order, from the tables recovery left; and
  that the records of a checkpoint image give the tables at its epoch
  (`images_hold`, the hypothesis of the last clause of
  `theorem_durable_tables`). The catalog (table names) is glue too: the
  same loops replay its definitions beside the tables, and a lookup
  trusts that the catalog and the tables agree. Only this is trusted.
  What each call does is proven: `ReplayTables::replay` advances the logical
  tables by `apply_log` of the batch, and `Tables::apply_parts` makes them
  `apply_log` of its parts' operations. The form is proven: a
  `Payload` is the encoding of its record (`Payload::encode`), and
  `Checkpointer::stream` checks the record sequence from block 0, in the checkpoint's
  generation, at its epoch, in as many blocks as the request names
  (`lemma_imgs_ok`). The rest of `theorem_durable` is proven over
  `DiskM`: the lift from the machines' ghost disks to the one real disk
  (`Engine::lemma_lift`), garbage collection (`Engine::lemma_gc`), crash
  images of the logs, the manifest and the checkpoints
  (`Engine::lemma_crash`, `Engine::lemma_crash_ck`), the frames
  (`Engine::lemma_safe`) and recovery on the crash image
  (`theorem_restart`);
* experimental page images (`pages/image.rs`, outside the durability
  theorem). The caller must keep the file append-only with one writer,
  sync its directory and persist the right token. The driver binds each
  definition to an ordered directory, pairs immutable cache handles with
  frame addresses in fold order, checks extent, epoch and checksum, and
  syncs before returning a token. These steps are trusted. The verified
  loader binds the id, schema and primary key and installs the concatenated
  rows only at a fresh id. The driver still determines which leaves belong
  to that id, validates names and rebuilds indexes through replay. Unique
  checks use the same glue as CREATE UNIQUE INDEX.
  `snapshot_catalog_and_indexes_roundtrip` reopens both tokens on disk.
  `snapshot_power_cuts_keep_catalog_and_data_together` tests interrupted
  writes with the earlier token available.
  The verified `AppendCursor` reserves disjoint frames beyond the reported
  length and the highest root end this handle has synced or validated.
  A validated root raises the floor before loading any child. A failed
  restore keeps the higher floor and the previous reuse map.
  A truthful EOF probe protects the entire file. With inconsistent reads,
  only the known prefix is guaranteed. The driver must retain that floor,
  have exclusive write access and issue writes at the reserved offsets.
  `snapshot_append_preserves_every_known_prefix` combines length and read
  faults across successive writes, reopens, interrupted restores and restores of older roots.
  `snapshot_replay_maintains_secondary_keys` exercises
  a later epoch. These tests do not establish atomic token publication.
* Each empty shard can hold its first dirty page inline. The second
  simultaneous page promotes it permanently to the clock pool before
  eviction or file I/O. `ShardPool::clock` proves that promotion preserves
  the page map and capacity and returns a valid pool. Its mutable borrow
  must leave the pool well formed. The driver uses only the ordinary
  pool methods, whose invariant checks cover this obligation.
  A shard with zero capacity always bypasses the inline slot.
  `one_frame_promotion_retries_dirty_writeback_and_pinned_bypass`
  injects failed writeback with and without a scan pin and rereads both
  versions before and after the retry.
* the page cache (`pages.rs`): that `load` returns a leaf with the rows
  and schema of the leaf `store` was given for that page (the `Pages::load`
  contract the tree's proofs use), that it fills a frame only with the
  leaf decoded from the bytes written for that page (`fill`'s
  precondition), and that it marks a frame clean only after the frame's
  bytes are in the file (`cleaned`). A handle must belong to this cache
  even on a hit. Page numbers never wrap. The regression test
  `page_handles_do_not_alias_across_caches` checks two stores with
  identical page numbers, schemas and keys but different rows, with
  and without a resident frame. Each disk read is checked (Page cache):
  the crc32c and page number of the bytes, and the row count and first
  and last keys of the leaf. So a read that returns other bytes fails
  with `Corrupt` (no CRC32C collision assumed, as in the log). Trusted:
  the extent map and checksum as kept in memory, that a frame is marked
  clean only after its write, and that `fill` is given the leaf decoded
  from those checked bytes;
* `Vfs` implementations.

**Verified kernels with open obligations:**
* `clank-exec::join` — `probe`/`hash_join` equal `join_spec` (errors
  included), `distinct_rows` equals `distinct_spec`, `pred_total` is sound
  (`theorem_pred_total_sound`), and `theorem_planner_join_refines` proves
  that hash keys plus the planner's residual return the reference join's
  rows whenever the reference succeeds. The parallel probe is proven:
  `join_morsels` equals `join_spec` (with `lemma_join_split`). Open: that
  the planner's conjunct split, key selection and column types meet the
  theorem's hypotheses, and pushdown of total conjuncts into scans and
  between join steps (prose, above).
* `split_key_range` is sound for *successful* results only: a predicate
  that would fail on a row outside the extracted range may succeed when the
  scan is restricted (the same direction as join pushdown). This reaches
  writes: an UPDATE or DELETE whose predicate would fail on a row outside
  the range commits where the reference evaluation fails. The
  `pk_consistent` it needs is a type invariant (`Keyed::inv`, above).
* B+tree shape (fill factor, height bound) is not proven; it affects
  performance, not correctness.

**Semantic deviations from SQLite** (by design): strict typing (no type
affinity, no mixed-type comparison); integer overflow and division by zero
are errors; BOOLEAN is a real type; key changes in UPDATE are checked on the
final state; PRIMARY KEY columns are NOT NULL (SQLite allows NULL in a
PRIMARY KEY other than an INTEGER PRIMARY KEY). A row inserted without a key gets a key not in use when its
transaction commits, not necessarily one above every key at that time
(SQLite without AUTOINCREMENT promises only an unused key too).
