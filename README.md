# ClankDB

An in-process SQL database built proof-first in Rust and
[Verus](https://github.com/verus-lang/verus), with the aim of being the
fastest in-process database in the world. The kernels are verified
against specifications: the storage interface and B+tree, OCC validation
and the serializability theorem, the log and checkpoint codecs and the
durability state machines, and expression, scan, join and aggregation
evaluation. Most contracts say what holds when a call succeeds, not that
it succeeds. The durability theorem is proven over a disk model, for
every run of the engine machine and every crash image, to the records
that recovery hands out. The glue that binds SQL, plans queries, drives
the machines and rebuilds the state from those records is unverified.
DESIGN.md says which top-level theorems are stated in Verus, and its trust
ledger lists everything not proven.

* Immutable columnar (PAX) copy-on-write B+tree snapshots. Readers never block.
* Composite and text primary keys, secondary indexes and CREATE UNIQUE INDEX.
* A database directory has one owner. Share the database handle across connections.
* Serializable optimistic transactions with deterministic epoch-batched
  commit and group-commit fsync.
* Morsel-parallel scans, aggregation and hash joins whose output does not
  depend on scheduling.
* SQL subset: CREATE/DROP TABLE, INSERT/UPDATE/DELETE, SELECT with WHERE,
  ORDER BY, LIMIT/OFFSET, aggregates, GROUP BY, HAVING, DISTINCT, and
  inner/LEFT/cross joins. Typing is strict.

See [DESIGN.md](DESIGN.md) for the principles, architecture, verification
status, benchmarks and the trust ledger.

## Status

The four top-level theorems, and how each hypothesis is covered: proven in
Verus, checked at run time, argued in DESIGN.md or tested, or open.
`cargo xtask lint` generates this table from `checks/hypotheses.txt` and
fails when it differs. Mixed evidence counts under the weakest category.
A proof of a kernel plus a test of its caller counts as tested.

<!-- theorems: generated from checks/hypotheses.txt; `cargo xtask lint` prints it -->
| Top-level theorem | Stated in Verus as | Hypotheses proven | checked at run time | argued or tested | open |
|---|---|---|---|---|---|
| Durability | `theorem_durable_tables` | 1 | 0 | 6 | 0 |
| Serializability | `theorem_serializable` | 2 | 0 | 3 | 0 |
| Query results | `theorem_query_results` | 0 | 1 | 7 | 0 |
| Resources | not yet: a theorem per kernel (the spec result or `OutOfMemory`); the bound itself is open | 0 | 0 | 3 | 1 |
<!-- /theorems -->

[Trusted code](checks/trust.txt) lists proof escapes inside verified
crates. [Hypotheses](checks/hypotheses.txt) records what each theorem
still needs from the rest of the system. For an assumption enforced in
the driver, put `// trust-site:NAME` on the relevant executable line
and cite `exercise TEST at NAME` in the hypothesis. `cargo xtask scan`
prints the links and `cargo xtask covers` checks that the test runs the
line. A passing test is evidence for its scenario. Unmarked code and
assumptions missing from the specification still need human review.

## Layout

`cargo xtask lint` checks that this table names every crate, and that
"yes" marks exactly the crates in `checks/verified.txt`.

| crate            | role                                                       | verified  |
|------------------|------------------------------------------------------------|-----------|
| `crates/spec`    | value model, table semantics (`apply_ops`), catalog        | yes       |
| `crates/store`   | PAX leaves, persistent B+tree, primary-key invariant       | yes       |
| `crates/txn`     | OCC validation, serializability theorem                    | yes       |
| `crates/wal`     | record codec, block framing, recovery, superblock          | yes       |
| `crates/state`   | the tables: replay of logged records (`apply_log`)         | yes       |
| `crates/durable` | commit, checkpoint and recovery state machines, crash model | yes       |
| `crates/exec`    | expressions, scans, key ranges, joins, aggregation, sort   | yes       |
| `crates/clank`   | SQL front end, planner, drivers for the machines, VFS      | no (glue) |
| `crates/xtask`   | `cargo xtask`: lint, verify, test                          | no (tool) |
| `crates/bench`   | scoreboard against SQLite and DuckDB, performance gate     | no (tool) |

## Usage

```rust
let db = clank::Database::open("data.clank")?;
let mut c = db.connect();
c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT)")?;
c.execute_with("INSERT INTO t VALUES (?, ?)", &[1.into(), "one".into()])?;
let r = c.query("SELECT v FROM t WHERE id = ?", &[1.into()])?;
assert_eq!(r.rows[0][0], "one".into());
c.query_each("SELECT v FROM t ORDER BY id", &[], |row| {
    println!("{row:?}");
    Ok(())
})?;
```

`query_each` streams a single-table projection in scan order, including
WHERE, LIMIT and OFFSET. A callback can return an error to stop. If a
later page fails, earlier callbacks have already run. Use `query` to
collect results or to run joins, sorting, DISTINCT and aggregation.

For direct text columns, `query_each_ref` lends the callback a
`ValueRef::Bytes` slice from the pinned page. Computed text may use
`ValueRef::Owned`. Copy any bytes you need after the callback returns.
A callback error stops evaluation immediately, even before a later
error on the same page.

The page cache can be smaller than a table. SQL scans load bounded
windows and aggregation retains group state between windows. Index
builds sort one window at a time. Full checkpoints, recovery, large
writes, resident tree metadata and blocking
operators can still require memory proportional to their inputs.
[Capabilities](checks/capabilities.txt) tracks these limits separately.

### Experimental incremental snapshots

`Database::write_snapshot` appends changed base leaves and a complete
catalog to a dedicated `pages::image::TreeFile`. Reuse the same writer
between exports. Keep its file exclusive and separate from the live
database. After syncing the data directory, save the returned token
durably alongside the image. Keep the prior token until that succeeds.
`TreeFile::restore_snapshot` takes the token, a fresh scratch cache and
query limits. It rebuilds indexes and returns a read-only SQL snapshot.
See [the disk round trip](crates/clank/tests/pages.rs) in
`snapshot_catalog_and_indexes_roundtrip`.

The format is experimental. The token must come from the matching
trusted file. Checksums detect accidental corruption. Automatic
checkpoints and log retirement still use the existing record format.

## Building and testing

```sh
git config core.hooksPath .githooks   # once per clone: lint before commit and the full gate before push
cargo xtask lint      # formatting, clippy, and the rules in checks/
cargo xtask verify    # Verus on each verified crate (Docker)
cargo xtask test      # release tests and isolated coverage checks
cargo xtask check     # lint and test without Docker
cargo xtask gate      # same checks as pre-push, without pushing
CLANK_CRASH_SEEDS=2000 CLANK_DIFF_SEEDS=2000 cargo xtask test
cargo xtask all       # lint, verify, test
cargo xtask bench     # ClankDB, SQLite and DuckDB; writes crates/bench/results.json
cargo xtask perf      # instruction and allocation gate (Docker), checks/perf.txt
```

Run a focused suite with `cargo test -p clank --test integration pages::`
or run `cargo test -p clank --test concurrency` for the subprocess tests.
Most Clank integration tests share one binary to amortize release linking.
Register each new test file in `crates/clank/tests/integration.rs`.
`cargo xtask lint` checks the module list, and coverage runs each test
cited in `checks/hypotheses.txt` separately by its exact name. Only
`call`, `impl` and `exercise` citations require specific lines to run.

`cargo xtask verify` and `cargo xtask perf` run in a pinned linux/arm64
Docker image (`crates/bench/Dockerfile`), so they need Docker. For a quick
check of one crate, run `cargo verus verify -- -V spinoff-all` in its
directory with Verus 0.2026.11.29.f823b28 on PATH.
