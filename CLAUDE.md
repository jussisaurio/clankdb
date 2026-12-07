# ClankDB

A proof-first in-process SQL database. Read `DESIGN.md` (architecture,
top-level theorems, trust ledger) and `BACKLOG.md` (what to work on).

The bar: a proof-first database that is the fastest in-process database
in the world. Each workload is measured against the fastest in-process
engine for it (today DuckDB for analytics, SQLite for transactions). Do
not trade one half for the other: an optimization comes with a proof or a
listed trust line, and a proof does not cost speed without a backlog item
to win it back.

## Commands

* `cargo xtask lint`: formatting, clippy with warnings as errors, and every
  rule in `checks/`. Run it before each commit (the pre-commit hook does).
* `cargo xtask verify`: Verus on each verified crate. The counts must equal
  `checks/verified.txt`.
* `cargo xtask test`: the release test suite. Deep runs:
  `CLANK_CRASH_SEEDS=2000 CLANK_DIFF_SEEDS=2000 cargo xtask test`.
* `cargo xtask all`: lint, verify, test (the pre-push hook and CI).
* `cargo xtask scan`: print the trust markers, lint suppressions and
  blocking calls in the code, in the format of the lists in `checks/`.
* Enable the hooks once per clone: `git config core.hooksPath .githooks`.

Verus is found through `$VERUS_HOME`, or else `~/.local/verus/verus-*`.
The Rust toolchain is pinned to the one Verus uses (`rust-toolchain.toml`).

## Rules

`cargo xtask lint` enforces all of these. Each list in `checks/` must match
the code exactly, so an addition is always a visible, reviewed line.

* **Trust** (`checks/trust.txt`): every `external_body` and other trusted
  verifier attribute, `assume`, `admit`, `unsafe`, function outside
  `verus!`, and public exec function without `ensures` in a verified crate,
  with a reason. Shrink this list; do not grow it to make a proof pass.
* **Hypotheses** (`checks/hypotheses.txt`): every call from the glue (the
  `clank` library and its bins) to a verified function with a `requires`,
  with the clause and what covers it: a test, a run-time check, the
  `ensures` that produced the argument, a type invariant (which the lint
  checks), or a DESIGN.md section. Also each glue `impl` of a verified
  trait method with an `ensures` (Verus does not check it there), and the
  hypotheses of each top-level theorem. Clippy finds the calls by type. Limits: a call in a
  `macro_rules!` body is listed at the macro's definition; the tests and
  unverified code in verified crates (listed in `checks/trust.txt`) are
  out of scope; implicit calls cannot reach a `requires`. Remove a
  precondition (a checked variant, a type invariant) before you list it.
* **Suppressions** (`checks/allows.txt`): every `allow`/`expect` attribute.
  Fix the code instead of adding one.
* **Effects** (`checks/effects.txt`, `clippy.toml`): file system, `Vfs`
  I/O, threads, clocks and blocking channels only in driver files. Logic is
  a sans-I/O state machine that a driver runs.
* **Waits** (`checks/waits.txt`): every blocking call in the database (a
  condition-variable wait, channel receive, thread join or park), with what
  answers it, what answers it when the database fails or a lane dies, and
  the simulator counter of that failure exit. Each counter must be counted
  in the line's file and be in `MUST_REACH` in `crates/clank/tests/sim.rs`,
  which asserts that the default seeds reach it.
* **Glue ratchet** (`checks/ratchet.txt`): counts of `unwrap`, indexing,
  unchecked arithmetic, `as` casts and other restriction lints in the
  unverified `clank` library. They never go up; `cargo xtask lint --bless`
  records decreases.
* **Dependencies** (`checks/deps.txt`): the exact direct dependencies.
* **Verified counts** (`checks/verified.txt`): equal to the Verus output and
  to the table in `DESIGN.md`.
* **Citations**: each lemma, theorem and qualified lower-case name (such as
  `Pool::fill`) that `DESIGN.md` cites in backticks exists in the code.
* **Backlog** (`BACKLOG.md`): Now (at most 3, with `Owner:` and
  `Done when:`), Next (at most 7, ranked, with `Done when:`), Later (at most
  20).
* No `dbg!`, `todo!` or `unimplemented!` anywhere. The glue denies
  `unsafe`; the one exception (a system call in `vfs.rs`) is an
  `expect(unsafe_code)` listed in `checks/allows.txt`.
