# ClankDB

A proof-first in-process SQL database. Read `DESIGN.md` (architecture,
top-level theorems, trust ledger), `BACKLOG.md` (what to work on) and
`backlog/` (every item of work).

The bar: a proof-first database that is the fastest in-process database
in the world. Each workload is measured against the fastest in-process
engine for it (today DuckDB for analytics, SQLite for transactions). Do
not trade one half for the other: an optimization comes with a proof or a
listed trust line, and a proof does not cost speed without a backlog item
to win it back.

## Commands

* `cargo xtask lint`: formatting, clippy with warnings as errors, and every
  rule in `checks/`. Run it before each commit (the pre-commit hook does).
* `cargo xtask verify`: Verus on each verified crate, in Docker. The counts
  must equal `checks/verified.txt`.
* `cargo xtask test`: release tests and `cargo xtask covers` in parallel.
  Deep runs: `CLANK_CRASH_SEEDS=2000 CLANK_DIFF_SEEDS=2000 cargo xtask test`.
* `cargo xtask covers`: run each `test` cover of a `call` or `impl` line
  and each `exercise` in `checks/hypotheses.txt` alone under LLVM coverage. It fails unless
  the test passes and runs the guarded call. It needs the `llvm-tools`
  rustup component, and adds it if it is missing.
* `cargo xtask all`: lint, then verify and test concurrently.
* `cargo xtask check`: lint and test without Docker.
* `cargo xtask gate`: all checks including perf. The pre-push hook runs
  this command. Lint supplies the coverage sites. Release tests, coverage,
  verification and perf use separate build directories and run concurrently.
* `cargo xtask scan`: print what the code has (trust markers,
  suppressions, blocking calls, partial contracts, glue calls to verified
  functions), in the format of the lists in `checks/`.
* `cargo xtask bench`: the scoreboard against SQLite and DuckDB at full
  size. It writes `crates/bench/results.json`, from which the DESIGN.md
  benchmark table is generated.
* `cargo xtask perf [--bless]`: the performance gate. Instruction and
  allocation counts of fixed workloads under Callgrind, in Docker, against
  `checks/perf.txt`. `--bless` records decreases; a rise is a hand edit.
* Enable the hooks once per clone: `git config core.hooksPath .githooks`.

`cargo xtask verify` runs Verus in the pinned linux/arm64 image
(`crates/bench/Dockerfile`), because Z3's counts, and so whether a proof
fits its limit, differ between architectures. For a quick check, run
`cargo verus verify -- -V spinoff-all` in a crate directory with Verus
0.2026.11.29.f823b28 on PATH; on Apple silicon it counts the same.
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
  hypotheses of each top-level theorem. Also each proof function with a
  `requires` that no verified code reaches (a `lemma` line: Verus checks a
  lemma's `requires` only where it is called), and one `statement` line
  per top-level theorem that names its Verus function or says `open`,
  with a `witness` line for each stated one: a verified function with no
  `requires` that calls the theorem, so its hypotheses cannot contradict
  each other. The
  status table in DESIGN.md and the block the lint generates in README.md
  must agree with the `statement` and `theorem` lines. Clippy finds the
  calls by type. Limits: a call in a
  `macro_rules!` body is listed at the macro's definition; the tests and
  unverified code in verified crates (listed in `checks/trust.txt`) are
  out of scope; implicit calls cannot reach a `requires`. Remove a
  precondition (a checked variant, a type invariant) before you list it.
  What each cover proves:
  * `test NAME`: a `#[test]` function that is not ignored. On a `call` or
    `impl` line, `cargo xtask test` runs it alone under coverage, and it
    must run the line of the guarded call (or the glue's method).
  * `check NAME`: on a `call` line, the same function calls NAME before
    the guarded call, on every path, and goes on only when NAME passes:
    it returns `true` (a `bool`), or `Ok` or `Some` (a `Result` or an
    `Option`). A `theorem` or `lemma` line names the call: `check NAME
    before CALLEE in FILE FUNCTION`. An `impl` line cannot have a `check`.
  * `ensures NAME`: a verified function with an `ensures`.
  * `invariant TYPE::PRED`: a type invariant, which the lint checks.
  * `design HEADING`: a DESIGN.md section. No rule checks it, so
    `checks/covers.txt` counts these, and the `test` items of `theorem`
    and `lemma` lines. The counts only go down; `cargo xtask lint
    --bless` records decreases.
* **Partial contracts** (`checks/partial.txt`): every public exec function
  in a verified crate that returns a `Result` or an `Option` and whose
  `ensures` names the result only under `r matches Ok(..) ==>` (or
  `Some(..)`), with the errors it can return. A body that always fails
  meets such a contract. Shrink this list.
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
  which asserts that the default seeds reach it at least `MIN_REACH`
  times.
* **Glue ratchet** (`checks/ratchet.txt`): counts of `unwrap`, indexing,
  unchecked arithmetic, `as` casts and other restriction lints in the
  unverified `clank` library. They never go up; `cargo xtask lint --bless`
  records decreases.
* **Dependencies** (`checks/deps.txt`): the exact direct dependencies. A
  verified crate depends (outside dev-dependencies) only on verified
  crates.
* **Performance** (`checks/perf.txt`): the lint checks that it names
  exactly the bench's workloads; `cargo xtask perf` (and CI) fails when an
  instruction count rises more than 1% or an allocation count rises.
* **Verified counts** (`checks/verified.txt`): equal to the Verus output and
  to the table in `DESIGN.md`.
* **README**: the Layout table lists every crate and marks exactly the
  verified ones; the theorem status block is generated (see Hypotheses).
* **Citations**: each lemma, theorem and qualified lower-case name (such as
  `Pool::fill`) that `DESIGN.md` cites in backticks exists in the code.
* **Capabilities** (`checks/capabilities.txt`, `checks/missing.txt`): one
  line per basic capability of an in-process SQL database, with the
  `#[test]` that shows it (not a toy case), or `missing` and the
  `backlog/` item that adds it. When in doubt, it is missing. The count of
  `missing` lines never goes up; `cargo xtask lint --bless` records
  decreases. A workload that ClankDB cannot run is a benchmark row marked
  unsupported, named on the `missing` line of the capability it needs.
* **Backlog**: every item of work is a file in `backlog/` (`# Title`,
  `Area:`, `Done when:`, optional `After:`), with no limit. `BACKLOG.md`
  is the plan: Now (at most 3, each with an `Owner:`), Next (at most 7,
  ranked), and a pool of the other items that `cargo xtask lint --bless`
  generates. Each link to `backlog/<slug>.md` names an item, and the code
  an item cites exists.
* No `dbg!`, `todo!` or `unimplemented!` anywhere. The glue denies
  `unsafe`; the one exception (a system call in `vfs.rs`) is an
  `expect(unsafe_code)` listed in `checks/allows.txt`.
