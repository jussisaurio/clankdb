//! `cargo xtask <command>`: the project's deterministic checks.
//!
//! * `lint [--bless]`: formatting; clippy with warnings as errors; the glue
//!   lint ratchet; the trust allowlist; lint suppressions; effects; blocking
//!   calls and the simulator counters of their failure exits; direct
//!   dependencies; verified-item counts in DESIGN.md; the plan in
//!   BACKLOG.md and the items in `backlog/` (`backlog.rs`); the glue's calls to verified functions with a
//!   `requires` and what covers each (`checks/hypotheses.txt`, with the
//!   `check` covers' order, `flow.rs`); the covers no rule checks
//!   (`checks/covers.txt`); the code DESIGN.md and backlog items cite; the workloads in
//!   `checks/perf.txt`; the DESIGN.md benchmark table, with a row marked
//!   unsupported for each workload ClankDB cannot run; the capabilities of
//!   a database, each with its test or its item, and the count of the
//!   missing ones (`checks/capabilities.txt`, `checks/missing.txt`,
//!   `capabilities.rs`). `--bless` writes lower counts back to
//!   `checks/ratchet.txt`, `checks/covers.txt` and `checks/missing.txt`,
//!   and the generated pool to BACKLOG.md.
//! * `verify`: `cargo verus verify` in each verified crate, in the pinned
//!   linux/arm64 image (`verify.rs`, `gate.rs`); the counts must equal
//!   `checks/verified.txt`.
//! * `test`: `cargo test --release --workspace` and `covers` concurrently.
//! * `covers`: run each `test` cover of a `call` or `impl` line under
//!   coverage; it must run the guarded call (`cover.rs`).
//! * `all`: lint, then verify and test concurrently.
//! * `gate`: like `all`, including perf. Runs checks only, no Git operations.
//! * `check`: lint and test on the host without Docker.
//! * `scan`: print every trust marker, lint suppression, blocking call and
//!   glue call to a verified function with a `requires`, in the format of
//!   the lists in `checks/`.
//! * `perf [--bless]`: the instruction and allocation gate (`perf.rs`).
//! * `bench [options]`: the scoreboard against SQLite and DuckDB
//!   (`bench.rs`).
//!
//! Every rule reads its data from `checks/`. A rule fails when the code and
//! its list differ in either direction, so the lists are always exact.
#![expect(clippy::disallowed_methods, reason = "build tool: runs commands and reads files")]

mod backlog;
mod bench;
mod capabilities;
mod counters;
mod cover;
mod flow;
mod gate;
mod hyp;
mod perf;
mod scan;
mod verify;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

/// Restriction lints counted (not denied) in the unverified engine glue.
/// The count of each may only go down.
const RATCHET: &[&str] = &[
    "clippy::unwrap_used",
    "clippy::expect_used",
    "clippy::panic",
    "clippy::unreachable",
    "clippy::print_stdout",
    "clippy::print_stderr",
    "clippy::indexing_slicing",
    "clippy::arithmetic_side_effects",
    "clippy::as_conversions",
    "clippy::cast_possible_truncation",
    "clippy::cast_sign_loss",
    "clippy::cast_possible_wrap",
    "clippy::string_slice",
    "clippy::exit",
    "clippy::mem_forget",
];
/// The crate whose library the ratchet covers.
const GLUE: &str = "clank";
const GLUE_SRC: &str = "crates/clank/src/";
const EFFECT_LINTS: &[&str] = &["clippy::disallowed_methods", "clippy::disallowed_types"];

struct Cx {
    root: PathBuf,
    errors: Vec<String>,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().expect("workspace root");
    let mut cx = Cx { root, errors: Vec::new() };
    let bless = args.iter().any(|a| a == "--bless");
    match args.first().map(String::as_str) {
        Some("lint") => {
            cx.lint(bless);
        },
        Some("verify") => verify::run(&mut cx),
        Some("focus") if args.len() >= 3 => verify::focus(&mut cx, &args[1], &args[2..]),
        Some("verify-replay") if (2..=3).contains(&args.len()) => verify::replay(&mut cx, &args[1], args.get(2)),
        Some("test") => cx.test(),
        Some("covers") => cx.covers(),
        Some("perf") => perf::run(&mut cx, bless),
        Some("bench") => bench::run(&mut cx, &args[1..]),
        Some("scan") => {
            let sources = cx.scan_all();
            let s = Cx::collect(&sources);
            for ((f, k, i), lines) in &s.markers {
                for l in lines {
                    println!("trust: {f} | {k} | {i} |  (line {l})");
                }
            }
            for ((f, l), lines) in &s.allows {
                println!("allow: {f} | {l} |  (lines {lines:?})");
            }
            for ((f, i, c), lines) in &s.waits {
                for l in lines {
                    println!("wait: {f} | {i} | {c} |  |  |  (line {l})");
                }
            }
            for ((f, n), lines) in &s.partial {
                for l in lines {
                    println!("partial: {f} | {n} |  (line {l})");
                }
            }
            for (f, inner, l) in &s.effects {
                println!("effect: {f}:{l}{}", if *inner { " (crate/module-wide)" } else { "" });
            }
            cx.scan_hypotheses(&sources);
        },
        Some(cmd @ ("all" | "gate" | "check")) => {
            let sites = cx.lint(false);
            if cx.errors.is_empty() {
                let host = |cx: &mut Cx| {
                    cx.parallel("release tests", Cx::release_tests, "coverage", |c| cover::run(c, &sites))
                };
                if cmd == "check" {
                    host(&mut cx);
                } else {
                    cx.parallel("host", host, "container", |c| {
                        let Some(user) = gate::build(c) else { return };
                        if cmd == "gate" {
                            c.parallel(
                                "proofs",
                                |v| verify::in_image(v, &user),
                                "perf",
                                |p| perf::in_image(p, &user, false),
                            );
                        } else {
                            verify::in_image(c, &user);
                        }
                    });
                }
            }
        },
        _ => {
            eprintln!(
                "usage: cargo xtask <lint [--bless] | verify | focus CRATE MODULE... | verify-replay FILE [CRATE] | test | covers | check | all | gate | scan | perf [--bless] | bench [options]>"
            );
            return ExitCode::from(2);
        },
    }
    if cx.errors.is_empty() {
        eprintln!("xtask: ok");
        ExitCode::SUCCESS
    } else {
        eprintln!("\nxtask: {} problem(s):", cx.errors.len());
        for e in &cx.errors {
            eprintln!("  {e}");
        }
        ExitCode::FAILURE
    }
}

/// Non-comment, non-blank lines of `checks/<name>`, split on `|`.
fn read_list(root: &Path, name: &str) -> Vec<(usize, Vec<String>)> {
    let path = root.join("checks").join(name);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.lines()
        .enumerate()
        .filter(|(_, l)| !l.trim().is_empty() && !l.trim_start().starts_with('#'))
        .map(|(n, l)| (n + 1, l.split('|').map(|f| f.trim().to_string()).collect()))
        .collect()
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            if p.file_name().is_some_and(|n| n != "target") {
                rs_files(&p, out);
            }
        } else if p.extension().is_some_and(|e| e == "rs") {
            out.push(p);
        }
    }
}

/// What the source scan found, keyed for comparison with the lists.
#[derive(Default)]
struct Found {
    /// (file, kind, item) -> lines
    markers: BTreeMap<(String, String, String), Vec<usize>>,
    /// (file, lints) -> lines
    allows: BTreeMap<(String, String), Vec<usize>>,
    /// (file, inner, line) of each effect permission
    effects: Vec<(String, bool, usize)>,
    /// (file, function, call) -> lines
    waits: BTreeMap<(String, String, String), Vec<usize>>,
    /// (file, function) -> lines: verified functions whose contract holds
    /// only on success ([`scan::partial`]).
    partial: BTreeMap<(String, String), Vec<usize>>,
}

struct Verified {
    dir: String,
    name: String,
    count: u64,
}

impl Cx {
    fn fail(&mut self, msg: String) {
        self.errors.push(msg);
    }

    fn cargo(&self) -> Command {
        let mut c = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()));
        c.current_dir(&self.root);
        c
    }

    /// Run a command with inherited output; record a failure.
    fn run(&mut self, what: &str, mut cmd: Command) {
        eprintln!("xtask: {what}");
        match cmd.status() {
            Ok(s) if s.success() => {},
            Ok(_) => self.fail(format!("{what}: failed (see output above)")),
            Err(e) => self.fail(format!("{what}: could not run: {e}")),
        }
    }

    fn verified(&self) -> Vec<Verified> {
        read_list(&self.root, "verified.txt")
            .into_iter()
            .map(|(n, f)| match f.as_slice() {
                [dir, name, count] => Verified {
                    dir: dir.clone(),
                    name: name.clone(),
                    count: count.parse().unwrap_or_else(|_| panic!("checks/verified.txt:{n}: bad count")),
                },
                _ => panic!("checks/verified.txt:{n}: expected `dir | crate | count`"),
            })
            .collect()
    }

    /// Join independent checks, keeping failures from either side. Each
    /// job writes to a distinct target directory. Panics fail the command.
    fn parallel(&mut self, a: &str, first: impl FnOnce(&mut Cx) + Send, b: &str, second: impl FnOnce(&mut Cx)) {
        fn run(root: &Path, label: &str, job: impl FnOnce(&mut Cx)) -> Vec<String> {
            let mut cx = Cx { root: root.to_owned(), errors: Vec::new() };
            let start = std::time::Instant::now();
            job(&mut cx);
            eprintln!("xtask: {label} finished in {:.1}s", start.elapsed().as_secs_f64());
            cx.errors
        }
        let root = &self.root;
        let (left, right) = std::thread::scope(|scope| {
            let left = scope.spawn(move || run(root, a, first));
            let right = run(root, b, second);
            (left.join().expect("check panicked"), right)
        });
        self.errors.extend(left);
        self.errors.extend(right);
    }

    fn lint(&mut self, bless: bool) -> Vec<hyp::Obligation> {
        let sources = self.scan_all();
        self.sources(&sources);
        if let Err(e) = hyp::check_suite(&sources) {
            self.fail(e);
        }
        self.deps();
        self.design_counts();
        self.readme_layout();
        self.backlog(bless);
        perf::lint(self);
        bench::lint(self);
        let mut fmt = self.cargo();
        fmt.args(["fmt", "--all", "--check"]);
        self.run("cargo fmt --all --check", fmt);
        let mut clippy = self.cargo();
        clippy.args(["clippy", "--workspace", "--all-targets", "--locked", "--", "-D", "warnings"]);
        self.run("cargo clippy (warnings are errors)", clippy);
        self.ratchet(bless);
        let sites = self.hypotheses(&sources, bless);
        capabilities::lint(self, &sources, bless);
        sites
    }

    fn collect(sources: &[hyp::Source]) -> Found {
        let mut found = Found::default();
        for src in sources {
            let rel = &src.rel;
            let scanned = &src.scan;
            if src.verified && !rel.ends_with("/tests.rs") && !rel.contains("/tests/") {
                for d in scanned.defs.iter().filter(|d| scan::partial(d)) {
                    let name = d.owner.as_ref().map_or_else(|| d.name.clone(), |o| format!("{o}::{}", d.name));
                    found.partial.entry((rel.clone(), name)).or_default().push(d.line);
                }
            }
            for w in &scanned.waits {
                found.waits.entry((rel.clone(), w.item.clone(), w.call.clone())).or_default().push(w.line);
            }
            for m in &scanned.markers {
                found.markers.entry((rel.clone(), m.kind.clone(), m.item.clone())).or_default().push(m.line);
            }
            for a in &scanned.allows {
                let (eff, rest): (Vec<String>, Vec<String>) =
                    a.lints.iter().cloned().partition(|l| EFFECT_LINTS.contains(&l.as_str()));
                if !eff.is_empty() {
                    found.effects.push((rel.clone(), a.inner, a.line));
                }
                if !rest.is_empty() {
                    found.allows.entry((rel.clone(), rest.join(", "))).or_default().push(a.line);
                }
            }
        }
        found
    }

    /// Trust markers, lint suppressions and effect permissions.
    fn sources(&mut self, sources: &[hyp::Source]) {
        let Found { markers, allows, effects, waits, partial } = Self::collect(sources);

        // Trust allowlist: exact multiset match.
        let mut listed: BTreeMap<(String, String, String), usize> = BTreeMap::new();
        for (n, f) in read_list(&self.root, "trust.txt") {
            match f.as_slice() {
                [file, kind, item, reason] if !reason.is_empty() => {
                    *listed.entry((file.clone(), kind.clone(), item.clone())).or_default() += 1;
                },
                _ => self.fail(format!("checks/trust.txt:{n}: expected `file | kind | item | reason`")),
            }
        }
        self.compare_multiset("trust", "checks/trust.txt", &markers, &listed, |(f, k, i)| format!("{f} | {k} | {i}"));

        // Lint suppressions: exact multiset match.
        let mut listed: BTreeMap<(String, String), usize> = BTreeMap::new();
        for (n, f) in read_list(&self.root, "allows.txt") {
            match f.as_slice() {
                [file, lints, reason] if !reason.is_empty() => {
                    *listed.entry((file.clone(), lints.clone())).or_default() += 1;
                },
                _ => self.fail(format!("checks/allows.txt:{n}: expected `file | lints | reason`")),
            }
        }
        self.compare_multiset("allow", "checks/allows.txt", &allows, &listed, |(f, l)| format!("{f} | {l}"));

        // Blocking calls: exact multiset match, each with its owner and the
        // counters of its failure exit.
        let mut listed: BTreeMap<(String, String, String), usize> = BTreeMap::new();
        let mut lines = Vec::new();
        for (n, f) in read_list(&self.root, "waits.txt") {
            match f.as_slice() {
                [file, func, call, answer, failure, counters] if !answer.is_empty() && !failure.is_empty() => {
                    *listed.entry((file.clone(), func.clone(), call.clone())).or_default() += 1;
                    let counters = counters.split(',').map(str::trim).filter(|c| !c.is_empty()).map(String::from);
                    lines.push(counters::Line { n, file: file.clone(), counters: counters.collect() });
                },
                _ => self.fail(format!(
                    "checks/waits.txt:{n}: expected `file | function | call | answered by | on failure | counters`"
                )),
            }
        }
        self.compare_multiset("wait", "checks/waits.txt", &waits, &listed, |(f, i, c)| format!("{f} | {i} | {c}"));
        self.wait_counters(&lines);

        // Contracts that hold only on success: exact match, each with the
        // errors the function can return.
        let mut listed: BTreeMap<(String, String), usize> = BTreeMap::new();
        for (n, f) in read_list(&self.root, "partial.txt") {
            match f.as_slice() {
                [file, func, errors] if !errors.is_empty() => {
                    *listed.entry((file.clone(), func.clone())).or_default() += 1;
                },
                _ => self.fail(format!("checks/partial.txt:{n}: expected `file | function | errors it can return`")),
            }
        }
        self.compare_multiset("partial", "checks/partial.txt", &partial, &listed, |(f, n)| format!("{f} | {n}"));

        // Effects: permissions only in listed driver files, never crate-wide
        // in a library root.
        let drivers: Vec<String> =
            read_list(&self.root, "effects.txt").into_iter().map(|(_, f)| f[0].clone()).collect();
        let mut used: BTreeSet<&str> = BTreeSet::new();
        for (file, inner, line) in &effects {
            match drivers.iter().find(|d| if d.ends_with('/') { file.starts_with(d.as_str()) } else { file == *d }) {
                Some(d) => {
                    used.insert(d);
                },
                None => self.fail(format!(
                    "effects: {file}:{line}: permission for I/O, threads, clocks or blocking outside a driver file; \
                     keep this code sans-I/O, or list the file in checks/effects.txt"
                )),
            }
            if *inner && file.ends_with("src/lib.rs") {
                self.fail(format!(
                    "effects: {file}:{line}: crate-wide effect permission in a library root; put #[expect] on the items"
                ));
            }
        }
        for d in &drivers {
            if !used.contains(d.as_str()) {
                self.fail(format!("effects: checks/effects.txt lists {d}, which has no effect permission (remove it)"));
            }
        }
    }

    /// Each wait's failure exit has a counter that the simulation test
    /// asserts (see `counters`).
    fn wait_counters(&mut self, lines: &[counters::Line]) {
        let read = |f: &str| std::fs::read_to_string(self.root.join(f));
        let must = match read(counters::TEST).map_err(|e| format!("{}: {e}", counters::TEST)) {
            Ok(src) => counters::must_reach(&src),
            Err(e) => Err(e),
        };
        let must = match must {
            Ok(m) => m,
            Err(e) => return self.fail(format!("wait counters: {e}")),
        };
        let mut sources = BTreeMap::new();
        for l in lines {
            if let Ok(src) = read(&l.file) {
                sources.insert(l.file.clone(), src);
            }
        }
        for e in counters::check(lines, &sources, &must) {
            self.fail(format!("wait counters: {e}"));
        }
    }

    fn compare_multiset<K: Ord + Clone>(
        &mut self,
        rule: &str,
        list: &str,
        found: &BTreeMap<K, Vec<usize>>,
        listed: &BTreeMap<K, usize>,
        show: impl Fn(&K) -> String,
    ) {
        for (k, lines) in found {
            let n = listed.get(k).copied().unwrap_or(0);
            if lines.len() > n {
                let at: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
                self.fail(format!(
                    "{rule}: `{}` occurs {} time(s) (lines {}), {list} allows {n}; remove it, or add it with a reason",
                    show(k),
                    lines.len(),
                    at.join(", ")
                ));
            }
        }
        for (k, n) in listed {
            let have = found.get(k).map_or(0, Vec::len);
            if have < *n {
                self.fail(format!(
                    "{rule}: {list} allows `{}` {n} time(s), the code has {have}; update the list",
                    show(k)
                ));
            }
        }
    }

    /// Direct dependencies of every workspace package, exactly.
    fn deps(&mut self) {
        let out = self.cargo().args(["metadata", "--format-version", "1", "--no-deps", "--locked"]).output();
        let out = match out {
            Ok(o) if o.status.success() => o,
            _ => return self.fail("deps: cargo metadata failed".into()),
        };
        let meta: serde_json::Value = serde_json::from_slice(&out.stdout).expect("cargo metadata json");
        let packages = meta["packages"].as_array().cloned().unwrap_or_default();
        let workspace: BTreeSet<&str> = packages.iter().filter_map(|p| p["name"].as_str()).collect();
        let verified: BTreeSet<String> = self.verified().into_iter().map(|v| v.name).collect();
        let mut have = BTreeSet::new();
        let mut upward = Vec::new();
        for p in &packages {
            let pkg = p["name"].as_str().unwrap_or("?");
            for d in p["dependencies"].as_array().into_iter().flatten() {
                let kind = d["kind"].as_str().unwrap_or("normal");
                let dep = d["name"].as_str().unwrap_or("?");
                have.insert(format!("{pkg} | {kind} | {dep}"));
                // Verified code builds only on verified workspace code.
                // (Verus rejects a call into unverified code that has no
                // trusted specification, and trust.txt lists those; this
                // keeps the layering visible.) Tests are out of scope.
                if verified.contains(pkg) && kind != "dev" && workspace.contains(dep) && !verified.contains(dep) {
                    upward.push(format!(
                        "deps: the verified crate `{pkg}` depends on `{dep}`, which is not verified (checks/verified.txt)"
                    ));
                }
            }
        }
        for e in upward {
            self.fail(e);
        }
        let want: BTreeSet<String> =
            read_list(&self.root, "deps.txt").into_iter().map(|(_, f)| f.join(" | ")).collect();
        for d in have.difference(&want) {
            self.fail(format!("deps: `{d}` is not in checks/deps.txt; a new dependency needs a reviewed entry there"));
        }
        for d in want.difference(&have) {
            self.fail(format!("deps: checks/deps.txt lists `{d}`, which is not a dependency (remove it)"));
        }
    }

    /// The verification table in DESIGN.md states the counts in verified.txt.
    fn design_counts(&mut self) {
        let design = std::fs::read_to_string(self.root.join("DESIGN.md")).expect("DESIGN.md");
        let mut table: BTreeMap<String, u64> = BTreeMap::new();
        let mut total = None;
        for l in design.lines() {
            let cells: Vec<&str> = l.split('|').map(str::trim).collect();
            if cells.len() < 3 {
                continue;
            }
            let num = cells[2].trim_matches('*').parse::<u64>().ok();
            if let (Some(name), Some(n)) = (cells[1].strip_prefix('`').and_then(|c| c.strip_suffix('`')), num) {
                table.insert(name.to_string(), n);
            } else if cells[1] == "**total**" {
                total = num;
            }
        }
        let verified = self.verified();
        let mut sum = 0;
        for v in &verified {
            sum += v.count;
            if table.get(&v.name) != Some(&v.count) {
                self.fail(format!(
                    "design: DESIGN.md's verification table must say `{}` has {} verified items (checks/verified.txt)",
                    v.name, v.count
                ));
            }
        }
        for name in table.keys() {
            if !verified.iter().any(|v| &v.name == name) {
                self.fail(format!(
                    "design: DESIGN.md's verification table lists `{name}`, which checks/verified.txt does not"
                ));
            }
        }
        if total != Some(sum) {
            self.fail(format!("design: DESIGN.md's verification table total must be {sum}"));
        }
    }

    /// README.md's layout table has one row per crate directory, and its
    /// last cell says `yes` exactly for the crates in verified.txt.
    fn readme_layout(&mut self) {
        let readme = std::fs::read_to_string(self.root.join("README.md")).expect("README.md");
        let mut rows: BTreeMap<String, bool> = BTreeMap::new();
        for l in readme.lines() {
            let cells: Vec<&str> = l.split('|').map(str::trim).collect();
            let dir = cells.get(1).and_then(|c| c.strip_prefix("`crates/")).and_then(|c| c.strip_suffix('`'));
            if let (Some(dir), Some(last)) = (dir, cells.iter().rev().nth(1)) {
                rows.insert(dir.to_string(), last.starts_with("yes"));
            }
        }
        let verified: BTreeSet<String> = self.verified().into_iter().map(|v| v.dir).collect();
        let dirs: BTreeSet<String> = std::fs::read_dir(self.root.join("crates"))
            .expect("crates/")
            .filter_map(|e| e.ok())
            .filter(|e| e.path().join("Cargo.toml").exists())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        for d in &dirs {
            match rows.get(d) {
                None => self.fail(format!("readme: README.md's layout table has no row for `crates/{d}`")),
                Some(&yes) if yes != verified.contains(&format!("crates/{d}")) => self.fail(format!(
                    "readme: README.md's layout table must say `crates/{d}` is {}verified (checks/verified.txt)",
                    if yes { "not " } else { "" }
                )),
                Some(_) => {},
            }
        }
        for d in rows.keys().filter(|d| !dirs.contains(*d)) {
            self.fail(format!("readme: README.md's layout table lists `crates/{d}`, which is not a crate"));
        }
    }

    /// `BACKLOG.md` and the item files in `backlog/` (see backlog.rs).
    /// `--bless` writes the generated pool block.
    fn backlog(&mut self, bless: bool) {
        let (items, mut errs) = self.backlog_items();
        let path = self.root.join("BACKLOG.md");
        let plan = std::fs::read_to_string(&path).expect("BACKLOG.md");
        let checked = backlog::check(&plan, &items);
        errs.extend(checked.errs);
        for f in ["DESIGN.md", "README.md", "CLAUDE.md", "BACKLOG.md"] {
            let text = std::fs::read_to_string(self.root.join(f)).unwrap_or_default();
            errs.extend(backlog::links(f, &text, &items));
        }
        for (slug, text) in self.backlog_files() {
            errs.extend(backlog::links(&format!("backlog/{slug}.md"), &text, &items));
        }
        match checked.blessed {
            Some(text) if bless => {
                std::fs::write(&path, text).expect("write BACKLOG.md");
                eprintln!("xtask: wrote the pool in BACKLOG.md");
            },
            Some(_) => errs.push(
                "BACKLOG.md: the pool is not the block generated from backlog/; run `cargo xtask lint --bless`".into(),
            ),
            None => {},
        }
        for e in errs {
            self.fail(e);
        }
    }

    /// The item files in `backlog/`, by file name without `.md`.
    fn backlog_items(&self) -> (BTreeMap<String, backlog::Item>, Vec<String>) {
        let mut errs = Vec::new();
        let mut items = BTreeMap::new();
        for (slug, text) in self.backlog_files() {
            if let Some(i) = backlog::item(&slug, &text, &mut errs) {
                items.insert(slug, i);
            }
        }
        (items, errs)
    }

    /// `(file name without .md, text)` of each file in `backlog/`.
    fn backlog_files(&self) -> Vec<(String, String)> {
        let dir = self.root.join("backlog");
        let mut out: Vec<(String, String)> = std::fs::read_dir(&dir)
            .expect("backlog/")
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "md"))
            .map(|p| {
                let slug = p.file_stem().unwrap_or_default().to_string_lossy().into_owned();
                (slug, std::fs::read_to_string(&p).expect("backlog item"))
            })
            .collect();
        out.sort();
        out
    }

    /// Every source file, scanned, for the hypotheses and citations rules.
    fn scan_all(&mut self) -> Vec<hyp::Source> {
        let verified = self.verified();
        let mut files = Vec::new();
        rs_files(&self.root.join("crates"), &mut files);
        let mut out = Vec::new();
        for path in &files {
            let rel = path.strip_prefix(&self.root).unwrap_or(path).to_string_lossy().replace('\\', "/");
            let src = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{rel}: {e}"));
            let Some((dir, in_crate)) = rel.strip_prefix("crates/").and_then(|r| r.split_once('/')) else { continue };
            let v = verified.iter().find(|v| rel.starts_with(&format!("{}/", v.dir)));
            let test_file = rel.ends_with("/tests.rs") || rel.contains("/tests/");
            let waits = !rel.starts_with("crates/xtask/") && !rel.contains("/src/bin/");
            match scan::scan(&src, v.is_some(), waits, test_file) {
                Ok(scan) => out.push(hyp::Source {
                    krate: v.map_or_else(|| dir.to_string(), |v| v.name.replace('-', "_")),
                    verified: v.is_some(),
                    module: in_crate.strip_prefix("src/").map(hyp::module_of).unwrap_or_default(),
                    rel,
                    scan,
                    text: src,
                }),
                Err(e) => self.fail(format!("{rel}: {e}")),
            }
        }
        out
    }

    /// Calls from the glue to verified functions with a `requires`: clippy
    /// reports each, with every such function configured as disallowed.
    fn glue_calls(&mut self, sources: &[hyp::Source]) -> Option<(Vec<hyp::Callee>, hyp::Clippy)> {
        let callees = hyp::callees(sources);
        let dir = self.root.join("target/xtask/hypotheses");
        let path = dir.join("clippy.toml");
        let conf = hyp::clippy_config(&callees);
        // Rewriting an unchanged file would make cargo lint the glue again.
        if std::fs::read_to_string(&path).ok().as_deref() != Some(conf.as_str()) {
            std::fs::create_dir_all(&dir).expect("create target/xtask/hypotheses");
            std::fs::write(&path, conf).expect("write the generated clippy.toml");
        }
        let mut cmd = self.cargo();
        cmd.env("CLIPPY_CONF_DIR", &dir);
        cmd.args(["clippy", "-p", GLUE, "--lib", "--bins", "--locked", "--no-deps", "--message-format=json", "--"]);
        cmd.args(["-A", "clippy::all", "--force-warn", "clippy::disallowed_methods"]);
        match cmd.stderr(Stdio::null()).output() {
            Ok(o) if o.status.success() => Some((callees, hyp::parse_clippy(&o.stdout))),
            _ => {
                self.fail("hypotheses: clippy failed".into());
                None
            },
        }
    }

    /// `checks/hypotheses.txt`, `checks/covers.txt` and the code DESIGN.md and backlog items
    /// cites (see hyp.rs).
    fn hypotheses(&mut self, sources: &[hyp::Source], bless: bool) -> Vec<hyp::Obligation> {
        eprintln!("xtask: hypotheses and citations");
        let design = std::fs::read_to_string(self.root.join("DESIGN.md")).expect("DESIGN.md");
        for e in hyp::citations(sources, "DESIGN.md", &design) {
            self.fail(e);
        }
        for (slug, text) in self.backlog_files() {
            for e in hyp::citations(sources, &format!("backlog/{slug}.md"), &text) {
                self.fail(e);
            }
        }
        let list = std::fs::read_to_string(self.root.join("checks/hypotheses.txt")).expect("checks/hypotheses.txt");
        let readme = std::fs::read_to_string(self.root.join("README.md")).expect("README.md");
        for e in hyp::readme_errors(&list, &design, &readme) {
            self.fail(e);
        }
        self.covers_ratchet(&list, bless);
        let Some((callees, clippy)) = self.glue_calls(sources) else { return Vec::new() };
        for e in hyp::check(sources, &callees, &clippy, &list, &design) {
            self.fail(e);
        }
        self.sites(sources, &callees, &clippy, &list)
    }

    /// Print the glue's calls and their callees' preconditions in the
    /// format of `checks/hypotheses.txt`.
    fn scan_hypotheses(&mut self, sources: &[hyp::Source]) {
        let Some((callees, clippy)) = self.glue_calls(sources) else { return };
        let calls = hyp::calls(sources, &callees, &clippy);
        let called: BTreeSet<&str> = calls.keys().map(|(_, _, c)| c.as_str()).collect();
        for c in callees.iter().filter(|c| called.contains(c.id.as_str())) {
            println!("hypotheses: requires | {} | {}", c.id, c.clause);
        }
        for ((f, func, c), lines) in &calls {
            for l in lines {
                println!("hypotheses: call | {f} | {func} | {c} |  (line {l})");
            }
        }
        let list = std::fs::read_to_string(self.root.join("checks/hypotheses.txt")).unwrap_or_default();
        let (sites, errors) = hyp::trust_sites(sources, &list);
        for e in errors {
            self.fail(e);
        }
        for o in sites {
            for (line, _) in o.sites {
                println!("hypotheses: {}:{} | {}:{line} | test {}", hyp::LIST_PATH, o.at, o.file, o.test);
            }
        }
        let roots = hyp::statements(&list)
            .into_iter()
            .filter_map(|s| s.target)
            .map(|t| t.rsplit("::").next().unwrap_or(&t).to_string())
            .collect();
        for l in hyp::unreached_lemmas(sources, &roots) {
            println!("hypotheses: requires | {} | {}", l.id, l.clause);
            println!("hypotheses: lemma | {} |  ({})", l.id, l.at);
        }
    }

    fn ratchet(&mut self, bless: bool) {
        eprintln!("xtask: glue lint ratchet");
        let mut cmd = self.cargo();
        cmd.args(["clippy", "-p", GLUE, "--lib", "--locked", "--message-format=json", "--"]);
        for l in RATCHET {
            cmd.args(["-W", l]);
        }
        let out = match cmd.stderr(Stdio::null()).output() {
            Ok(o) if o.status.success() => o,
            _ => return self.fail("ratchet: clippy failed".into()),
        };
        let mut have: BTreeMap<String, u64> = RATCHET.iter().map(|l| (l.to_string(), 0)).collect();
        for line in out.stdout.split(|b| *b == b'\n') {
            let Ok(m) = serde_json::from_slice::<serde_json::Value>(line) else { continue };
            if m["reason"] != "compiler-message" {
                continue;
            }
            // Path dependencies are linted too; count only the glue's own files.
            let primary = m["message"]["spans"].as_array().into_iter().flatten().find(|s| s["is_primary"] == true);
            let in_glue = primary.and_then(|s| s["file_name"].as_str()).is_some_and(|f| f.starts_with(GLUE_SRC));
            if let Some(n) = m["message"]["code"]["code"].as_str().and_then(|c| have.get_mut(c)).filter(|_| in_glue) {
                *n += 1;
            }
        }
        let header = "# Restriction-lint counts in the unverified glue (`clank` library).\n\
                      # Each may only go down. `cargo xtask lint --bless` writes lower counts.\n";
        self.ratchet_list("ratchet.txt", header, &have, bless, |lint, w, n| {
            format!("{lint} went up in {GLUE} from {w} to {n}; see `cargo clippy -p {GLUE} --lib -- -W {lint}`")
        });
    }

    /// Compare counts with a list of `name | count` in `checks/<file>`. A
    /// count above the list fails; one below fails too, unless `bless`
    /// writes the lower counts (after `header`) to the list.
    fn ratchet_list(
        &mut self,
        file: &str,
        header: &str,
        have: &BTreeMap<String, u64>,
        bless: bool,
        rise: impl Fn(&str, u64, u64) -> String,
    ) {
        let want: BTreeMap<String, u64> = read_list(&self.root, file)
            .into_iter()
            .map(|(n, f)| match f.as_slice() {
                [name, count] => {
                    (name.clone(), count.parse().unwrap_or_else(|_| panic!("checks/{file}:{n}: bad count")))
                },
                _ => panic!("checks/{file}:{n}: expected `name | count`"),
            })
            .collect();
        let mut up = false;
        let mut down = false;
        for (name, n) in have {
            let w = want.get(name).copied().unwrap_or(0);
            if *n > w {
                up = true;
                self.fail(format!("checks/{file}: {}", rise(name, w, *n)));
            } else if *n < w {
                down = true;
            }
        }
        if want.keys().any(|k| !have.contains_key(k)) {
            self.fail(format!("checks/{file}: lists a name the xtask does not count"));
        }
        if down && !up {
            if bless {
                let mut text = String::from(header);
                for (name, n) in have {
                    text.push_str(&format!("{name} | {n}\n"));
                }
                std::fs::write(self.root.join("checks").join(file), text).expect("write a ratchet list");
                eprintln!("xtask: checks/{file} lowered");
            } else {
                self.fail(format!("checks/{file}: counts went down; run `cargo xtask lint --bless` to lock that in"));
            }
        }
    }

    /// `checks/covers.txt`: the cover items of `checks/hypotheses.txt` that
    /// no rule checks against the code (`hyp::unchecked`).
    fn covers_ratchet(&mut self, list: &str, bless: bool) {
        let header = "# Cover items in checks/hypotheses.txt that no rule checks against the code: each\n\
                      # `design` item, and each `test` item on a `theorem` or `lemma` line (no call for the\n\
                      # coverage step to find). Each may only go down. `cargo xtask lint --bless` writes\n\
                      # lower counts.\n";
        self.ratchet_list("covers.txt", header, &hyp::unchecked(list), bless, |kind, w, n| {
            format!(
                "{kind} covers went up from {w} to {n}; cover the new hypothesis with a check, a test of its call, \
                 `ensures` or `invariant`"
            )
        });
    }

    /// The coverage step: each `test` of a `call` or `impl` line in
    /// `checks/hypotheses.txt` must run the call or the method (cover.rs).
    fn covers(&mut self) {
        eprintln!("xtask: covers (each test cover runs its call)");
        let sources = self.scan_all();
        let list = std::fs::read_to_string(self.root.join("checks/hypotheses.txt")).expect("checks/hypotheses.txt");
        let Some((callees, clippy)) = self.glue_calls(&sources) else { return };
        let sites = self.sites(&sources, &callees, &clippy, &list);
        cover::run(self, &sites);
    }

    fn sites(
        &mut self,
        sources: &[hyp::Source],
        callees: &[hyp::Callee],
        clippy: &hyp::Clippy,
        list: &str,
    ) -> Vec<hyp::Obligation> {
        match hyp::obligations(sources, callees, clippy, list) {
            Ok(o) => o,
            Err(errs) => {
                for e in errs {
                    self.fail(format!("covers: {e}"));
                }
                Vec::new()
            },
        }
    }

    fn test(&mut self) {
        self.parallel("release tests", Cx::release_tests, "coverage", Cx::covers);
    }

    fn release_tests(&mut self) {
        let mut cmd = self.cargo();
        cmd.args(["test", "--release", "--workspace", "--locked"]);
        self.run("cargo test --release --workspace", cmd);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concurrent_checks_join_and_preserve_both_failures() {
        let mut cx = Cx { root: PathBuf::new(), errors: Vec::new() };
        let barrier = std::sync::Barrier::new(2);
        cx.parallel(
            "first",
            |a| {
                barrier.wait();
                a.fail("host".into());
            },
            "second",
            |b| {
                barrier.wait();
                b.fail("image".into());
            },
        );
        assert_eq!(cx.errors, ["host", "image"]);
    }
}
