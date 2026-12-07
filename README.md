# ClankDB

An in-process SQL database built proof-first in Rust and
[Verus](https://github.com/verus-lang/verus), with the aim of being the
fastest in-process database in the world. Storage, transactions, the
write-ahead log with crash recovery, and expression and scan evaluation are
verified against specifications. The engine glue on top is kept thin, and
everything not proven is listed in the trust ledger.

* Immutable columnar (PAX) copy-on-write B+tree snapshots. Readers never block.
* Serializable optimistic transactions with deterministic epoch-batched
  commit and group-commit fsync.
* Morsel-parallel scans, aggregation and hash joins whose output does not
  depend on scheduling.
* SQL subset: CREATE/DROP TABLE, INSERT/UPDATE/DELETE, SELECT with WHERE,
  ORDER BY, LIMIT/OFFSET, aggregates, GROUP BY, HAVING, DISTINCT, and
  inner/LEFT/cross joins. Typing is strict.

See [DESIGN.md](DESIGN.md) for the principles, architecture, verification
status, benchmarks and the trust ledger.

## Layout

| crate          | role                                                    | verified |
|----------------|---------------------------------------------------------|----------|
| `crates/spec`  | value model, table semantics (`apply_ops`), catalog     | yes      |
| `crates/store` | PAX leaves, persistent B+tree                           | yes      |
| `crates/txn`   | OCC validation, serializability theorem                 | yes      |
| `crates/wal`   | record codec, block framing, recovery, superblock       | yes      |
| `crates/exec`  | expression evaluation, scans, key-range extraction      | yes      |
| `crates/clank` | SQL front end, planner, commit pipeline, durability, VFS | no (glue) |
| `crates/bench` | scoreboard against SQLite and DuckDB, performance gate | no (tool) |

## Usage

```rust
let db = clank::Database::open("data.clank")?;
let mut c = db.connect();
c.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT)")?;
c.execute_with("INSERT INTO t VALUES (?, ?)", &[1.into(), "one".into()])?;
let r = c.query("SELECT v FROM t WHERE id = ?", &[1.into()])?;
assert_eq!(r.rows[0][0], "one".into());
```

## Building and testing

```sh
cargo test --release --workspace                  # unit, crash, concurrency, differential
CLANK_CRASH_SEEDS=2000 CLANK_DIFF_SEEDS=2000 cargo test --release --workspace
cargo xtask bench        # ClankDB, SQLite and DuckDB; writes crates/bench/results.json
cargo xtask perf         # instruction and allocation gate (Docker), checks/perf.txt

# Verification (per crate)
export PATH="$HOME/.local/verus/verus-arm64-macos:$PATH"
(cd crates/store && cargo verus verify)
```
