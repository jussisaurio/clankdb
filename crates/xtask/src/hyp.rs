//! The hypotheses rule (`checks/hypotheses.txt`) and the citations rule
//! (DESIGN.md names code that exists). Sans-I/O: `main.rs` reads the files
//! and runs clippy; this module decides.
//!
//! Verus checks a `requires` only where verified code calls the function.
//! The glue (the `clank` library and its bins) is not verified, so each of
//! its calls to a verified function with a `requires` is a precondition
//! nobody proves.
//! The rule finds those calls and requires a line for each in
//! `checks/hypotheses.txt`, with what covers the precondition.
//!
//! Detection is by type, not by name. [`callees`] lists every public exec
//! function with a `requires` in a verified crate. `main.rs` writes their
//! paths into a generated clippy configuration as `disallowed-methods` and
//! runs `clippy::disallowed_methods` on the glue, so rustc's own
//! name resolution finds each call: a method call, a path call, a function
//! reference passed as a value, a trait method called through a generic or
//! a trait object, and a call in a closure or a macro argument. Limits:
//!
//! * A call in a `macro_rules!` body is reported at the macro's definition,
//!   so the list names the function (or `name!` macro) that defines it.
//! * The tests are out of scope: they are not part of the database, so a
//!   precondition a test breaks can make that test wrong, not the database.
//! * Unverified code inside the verified crates is out of scope:
//!   `checks/trust.txt` lists each such function, with its reason.
//! * Implicit calls (operators, `Drop`, `Deref`, `for` loops) cannot reach
//!   a `requires`: Verus forbids a `requires` on a trait implementation's
//!   method, and only such methods are called implicitly.
//! * A function that clippy cannot name is a failure, not a gap: every
//!   callee must have a path that resolves.
//!
//! A sentinel path that never resolves proves that clippy's output is
//! still read correctly.
//!
//! The other direction: a verified crate calls a trait method and relies
//! on its `ensures`, but Verus checks an implementation's `ensures` only
//! where the implementation is verified. So each glue `impl Trait for
//! Type` of a trait from a verified crate needs a line for each of the
//! trait's exec methods with an `ensures` ([`impl_obligations`]). The
//! scanner matches the trait by the last segment of its path, so the rule
//! also forbids the glue to rename such a trait (`use .. as`).
//!
//! Each cover is checked against the code ([`cover_errors`]):
//!
//! * `test NAME`: one `#[test]` function of that name, not `#[ignore]`d.
//!   The coverage step runs each citation by exact name. For a `call`,
//!   `impl` or `exercise`, [`obligations`] also supplies the lines the
//!   test must run.
//! * `check NAME`: on a `call` line, every path through the function to
//!   each guarded call first passes the check (`flow.rs`). A `theorem` or
//!   `lemma` line names the call: `check NAME before CALLEE in FILE
//!   FUNCTION`. An `impl` line has no call, so it cannot have one.
//! * `ensures NAME`: a verified function with an `ensures`.
//! * `invariant Type::pred`: a type invariant the type declares.
//! * `design SECTION`: a DESIGN.md section. No rule checks the argument, so
//!   `checks/covers.txt` counts these ([`unchecked`]), with the `test`
//!   covers of `theorem` and `lemma` lines, and the counts only go down.
use crate::flow;
use crate::scan::{Def, FileScan};
use std::collections::{BTreeMap, BTreeSet};

/// A configured path that must be reported as unresolvable.
pub const SENTINEL: &str = "clank_spec::xtask_sentinel_not_a_function";
/// The list.
pub const LIST_PATH: &str = "checks/hypotheses.txt";

/// A scanned source file.
pub struct Source {
    /// Path from the workspace root, e.g. `crates/store/src/pool.rs`.
    pub rel: String,
    /// The crate as Rust names it, e.g. `clank_store`.
    pub krate: String,
    pub verified: bool,
    /// The file's module path in its crate, e.g. `["leaf", "codec"]`.
    pub module: Vec<String>,
    pub scan: FileScan,
    /// The file's text.
    pub text: String,
}

/// The module path of a file, from its path below `src/`.
pub fn module_of(in_src: &str) -> Vec<String> {
    let stem = in_src.strip_suffix(".rs").unwrap_or(in_src);
    let mut segs: Vec<String> = stem.split('/').map(str::to_string).collect();
    if matches!(segs.last().map(String::as_str), Some("lib" | "main" | "mod")) {
        segs.pop();
    }
    segs
}

/// A verified function that the glue might call.
#[derive(Debug)]
pub struct Callee {
    /// Its path by definition site, e.g. `clank_store::pool::Pool::fill`.
    pub id: String,
    /// The paths given to clippy; at least one must resolve.
    pub paths: Vec<String>,
    pub clause: String,
    /// `file:line` of its definition.
    pub at: String,
}

fn join(krate: &str, segs: &[String], owner: Option<&String>, name: &str) -> String {
    let mut p = vec![krate.to_string()];
    p.extend(segs.iter().cloned());
    p.extend(owner.cloned());
    p.push(name.to_string());
    p.join("::")
}

/// Every public exec function with a `requires` in a verified crate.
///
/// A function in a private module is named through the parent that
/// re-exports it (`pub use codec::*`), if no other function there has the
/// same name.
pub fn callees(sources: &[Source]) -> Vec<Callee> {
    // (crate, module path) -> declared `pub`
    let mut public_mod: BTreeMap<(String, Vec<String>), bool> = BTreeMap::new();
    for s in sources {
        for d in s.scan.defs.iter().filter(|d| d.kind == "mod") {
            let mut m: Vec<String> = s.module.iter().chain(&d.path).cloned().collect();
            m.push(d.name.clone());
            public_mod.insert((s.krate.clone(), m), d.public);
        }
    }
    let visible = |krate: &str, segs: &[String]| -> Vec<String> {
        (0..segs.len())
            .filter(|k| public_mod.get(&(krate.to_string(), segs[..=*k].to_vec())).copied().unwrap_or(true))
            .map(|k| segs[k].clone())
            .collect()
    };
    // (crate, visible module path, owner, name) -> number of functions
    let mut names: BTreeMap<(String, Vec<String>, Option<String>, String), usize> = BTreeMap::new();
    for s in sources.iter().filter(|s| s.verified) {
        for d in s.scan.defs.iter().filter(|d| d.kind == "fn" && !d.test) {
            let segs: Vec<String> = s.module.iter().chain(&d.path).cloned().collect();
            let key = (s.krate.clone(), visible(&s.krate, &segs), d.owner.clone(), d.name.clone());
            *names.entry(key).or_default() += 1;
        }
    }
    let mut out = Vec::new();
    for s in sources.iter().filter(|s| s.verified) {
        for r in s.scan.requires.iter().filter(|r| !r.ghost && r.public) {
            let segs: Vec<String> = s.module.iter().chain(&r.path).cloned().collect();
            let id = join(&s.krate, &segs, r.owner.as_ref(), &r.name);
            let mut paths = vec![id.clone()];
            let vis = visible(&s.krate, &segs);
            let key = (s.krate.clone(), vis.clone(), r.owner.clone(), r.name.clone());
            if vis != segs && names.get(&key) == Some(&1) {
                paths.push(join(&s.krate, &vis, r.owner.as_ref(), &r.name));
            }
            out.push(Callee { id, paths, clause: r.clause.clone(), at: format!("{}:{}", s.rel, r.line) });
        }
    }
    out
}

/// The clippy configuration that reports every call to a callee.
pub fn clippy_config(callees: &[Callee]) -> String {
    let mut paths: Vec<&str> = callees.iter().flat_map(|c| c.paths.iter().map(String::as_str)).collect();
    paths.push(SENTINEL);
    paths.sort_unstable();
    paths.dedup();
    let mut s = String::from(
        "# Generated by `cargo xtask lint`: verified functions with a `requires`.\ndisallowed-methods = [\n",
    );
    for p in paths {
        s.push_str(&format!("    {{ path = \"{p}\", reason = \"see checks/hypotheses.txt\" }},\n"));
    }
    s.push_str("]\n");
    s
}

/// A call clippy found.
#[derive(Debug, PartialEq, Eq)]
pub struct Hit {
    pub path: String,
    pub file: String,
    pub line: usize,
}

#[derive(Debug, Default)]
pub struct Clippy {
    pub hits: Vec<Hit>,
    /// Configured paths clippy could not resolve.
    pub unresolved: BTreeSet<String>,
}

fn backticked(s: &str) -> Option<String> {
    let rest = s.split_once('`')?.1;
    Some(rest.split_once('`')?.0.to_string())
}

/// Read clippy's JSON messages.
pub fn parse_clippy(stdout: &[u8]) -> Clippy {
    let mut out = Clippy::default();
    for line in stdout.split(|b| *b == b'\n') {
        let Ok(m) = serde_json::from_slice::<serde_json::Value>(line) else { continue };
        if m["reason"] != "compiler-message" {
            continue;
        }
        let text = m["message"]["message"].as_str().unwrap_or("");
        let Some(path) = backticked(text) else { continue };
        if m["message"]["code"]["code"] == "clippy::disallowed_methods" {
            let primary = m["message"]["spans"].as_array().into_iter().flatten().find(|s| s["is_primary"] == true);
            if let Some(s) = primary {
                let file = s["file_name"].as_str().unwrap_or("?").to_string();
                let line = s["line_start"].as_u64().and_then(|l| usize::try_from(l).ok()).unwrap_or(0);
                out.hits.push(Hit { path, file, line });
            }
        } else if text.contains("does not refer to") {
            out.unresolved.insert(path);
        }
    }
    out
}

/// A line of the list, split into `n` fields; the last takes the rest.
fn fields(line: &str, n: usize) -> Vec<String> {
    line.splitn(n, '|').map(|f| f.trim().to_string()).collect()
}

/// Whitespace does not count when a listed clause is compared with the code.
fn squash(s: &str) -> String {
    s.split_whitespace().collect()
}

/// The names of DESIGN.md's top-level theorems (`1. **Durability.**`).
pub fn theorems(design: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut inside = false;
    for l in design.lines() {
        if let Some(h) = l.strip_prefix("## ") {
            inside = h.trim() == "Top-level theorems";
            continue;
        }
        let item =
            l.split_once(". **").filter(|(n, _)| inside && !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
        if let Some(name) = item.and_then(|(_, rest)| rest.split_once("**")).map(|(t, _)| t.trim_end_matches('.')) {
            out.push(name.to_string());
        }
    }
    out
}

/// The function (or macro) whose lines contain `line`; the innermost wins.
fn enclosing(sources: &[Source], file: &str, line: usize) -> String {
    let extents = sources.iter().filter(|s| s.rel == file).flat_map(|s| &s.scan.extents);
    extents
        .filter(|e| e.first <= line && line <= e.last)
        .max_by_key(|e| e.first)
        .map_or_else(|| String::from("?"), |e| e.name.clone())
}

/// The items of a cover, each without its comment: the item, its kind and
/// what it names.
fn items(cover: &str) -> impl Iterator<Item = (&str, &str, &str)> {
    cover.split(';').map(|item| {
        let item = item.trim();
        let item = item.split_once(" (").map_or(item, |(a, _)| a).trim();
        let (kind, target) = item.split_once(' ').unwrap_or((item, ""));
        (item, kind, target.trim())
    })
}

/// `Type::name` as `(Some("Type"), "name")`, `name` as `(None, "name")`.
fn owner_name(target: &str) -> (Option<&str>, &str) {
    match target.rsplit_once("::") {
        Some((o, n)) => (Some(o), n),
        None => (None, target),
    }
}

fn last_segment(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

/// What the covers of a line of the list guard.
#[derive(Debug, Clone)]
enum Guard {
    /// A `call` line: the glue's calls to `callee` in `func` of `file`, at
    /// `lines` (empty when the code has none; another error says so).
    Call { file: String, func: String, callee: String, lines: Vec<usize> },
    /// An `impl` line: whether the `impl` defines the method.
    Impl { body: bool },
    /// A `theorem` or `lemma` line: no call of its own.
    Claim,
}

/// The `#[test]` functions named `target` (`name` or `Type::name`).
fn tests_named<'a>(sources: &'a [Source], target: &str) -> Vec<(&'a Source, &'a Def)> {
    let (owner, name) = owner_name(target);
    sources
        .iter()
        .flat_map(|s| s.scan.defs.iter().map(move |d| (s, d)))
        .filter(|(_, d)| d.kind == "fn" && d.is_test && d.name == name)
        .filter(|(_, d)| owner.is_none_or(|o| d.owner.as_deref() == Some(o)))
        .collect()
}

const SUITE: &str = "crates/clank/tests/integration.rs";

/// Clank disables Cargo's automatic integration targets so that the engine
/// goes through ThinLTO only once for all non-subprocess tests. A new test
/// file must be included directly, unconditionally and exactly once.
pub fn check_suite(sources: &[Source]) -> Result<(), String> {
    let suite = sources.iter().find(|s| s.rel == SUITE).ok_or_else(|| format!("{SUITE}: missing test suite"))?;
    let mut expected = Vec::new();
    for file in sources {
        let Some(name) = file.rel.strip_prefix("crates/clank/tests/").and_then(|f| f.strip_suffix(".rs")) else {
            continue;
        };
        if name.ends_with("/main") {
            return Err(format!("{}: register this test as a top-level module in {SUITE}", file.rel));
        }
        if !name.contains('/') && !matches!(name, "concurrency" | "integration") {
            expected.push(format!("mod {name};"));
        }
    }
    expected.push("mod common;".into());
    expected.sort();
    let mut actual: Vec<_> =
        suite.text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("//")).collect();
    actual.sort();
    if actual != expected {
        return Err(format!("{SUITE}: expected exactly these test modules: {}", expected.join(" ")));
    }
    Ok(())
}

/// The test target that runs the tests of the file `rel`: the crate's
/// directory, and the name of the integration test or `None` for the library.
pub fn test_target(sources: &[Source], rel: &str) -> Option<(String, Option<String>)> {
    let (dir, in_crate) = rel.strip_prefix("crates/")?.split_once('/')?;
    let krate = format!("crates/{dir}");
    if let Some(name) = in_crate.strip_prefix("tests/").and_then(|f| f.strip_suffix(".rs")) {
        let name =
            if dir == "clank" && !name.contains('/') && name != "concurrency" && sources.iter().any(|s| s.rel == SUITE)
            {
                "integration"
            } else {
                name
            };
        return (!name.contains('/')).then(|| (krate, Some(name.to_string())));
    }
    let lib = format!("{krate}/src/lib.rs");
    let in_lib = in_crate.starts_with("src/") && !in_crate.starts_with("src/bin/") && in_crate != "src/main.rs";
    (in_lib && sources.iter().any(|s| s.rel == lib)).then_some((krate, None))
}

/// The one test that `cargo xtask test` runs under the name `target`, in a
/// target the coverage step can build.
fn the_test<'a>(sources: &'a [Source], target: &str) -> Result<(&'a Source, &'a Def), String> {
    let all = tests_named(sources, target);
    let run: Vec<(&Source, &Def)> = all.iter().copied().filter(|(_, d)| !d.ignored).collect();
    match run.as_slice() {
        [] if all.is_empty() => Err(format!("`{target}` is not a `#[test]` function")),
        [] => Err(format!("`{target}` is `#[ignore]`d, so `cargo xtask test` does not run it")),
        [(s, d)] if test_target(sources, &s.rel).is_some() => Ok((s, d)),
        [(s, _)] => Err(format!(
            "the coverage step cannot run a test in {}; move it to `crates/<crate>/tests/<name>.rs` or into the crate's library",
            s.rel
        )),
        more => Err(format!("{} tests are named `{target}`, and the coverage step runs one; rename the others", more.len())),
    }
}

/// Why a `test` item does not hold: the test must exist and run. On a
/// `call` or `impl` line, it must also be the only test of that name, in a
/// target the coverage step can build; the coverage step (cover.rs) then
/// runs it alone and fails unless it runs the guarded call or the method.
fn test_errors(sources: &[Source], target: &str, guard: &Guard) -> Vec<String> {
    let all = tests_named(sources, target);
    match (the_test(sources, target), guard) {
        (Ok(_), Guard::Impl { body: false }) => {
            vec![String::from("the `impl` does not define the method, so no test can run it there")]
        },
        (Ok(_), _) => Vec::new(),
        (Err(_), Guard::Claim) if all.iter().any(|(_, d)| !d.ignored) => Vec::new(),
        (Err(e), _) => vec![e],
    }
}

/// Why the `#[test]` function `target` (`name` or `Type::name`) cannot
/// show a claim: it does not exist, or `cargo xtask test` does not run it.
/// `None` when it runs.
pub fn test_runs(sources: &[Source], target: &str) -> Option<String> {
    test_errors(sources, target, &Guard::Claim).into_iter().next()
}

/// How the function `check` (`name` or `Type::name`) says that it passed,
/// from its return type: `bool`, or a `Result` or an `Option` of anything
/// but a `bool` (whose `Ok(false)` would pass a `?`).
fn pass_of(sources: &[Source], check: &str) -> Result<flow::Pass, String> {
    let (owner, n) = owner_name(check);
    let passes: BTreeSet<Option<flow::Pass>> = sources
        .iter()
        .flat_map(|s| &s.scan.defs)
        .filter(|d| d.kind == "fn" && !d.test && d.name == n && owner.is_none_or(|o| d.owner.as_deref() == Some(o)))
        .map(|d| {
            let ids: BTreeSet<&str> =
                d.ret.iter().map(String::as_str).filter(|i| Some(*i) != d.ret_name.as_deref()).collect();
            let wraps = usize::from(ids.contains("Result")) + usize::from(ids.contains("Option"));
            if ids.len() == 1 && ids.contains("bool") {
                Some(flow::Pass::True)
            } else if wraps == 1 && !ids.contains("bool") {
                Some(flow::Pass::Ok)
            } else {
                None
            }
        })
        .collect();
    match passes.into_iter().collect::<Vec<_>>().as_slice() {
        [] => Err(format!("`{check}` is not a function")),
        [Some(p)] => Ok(*p),
        [None] => Err(format!(
            "`{check}` returns neither a `bool` nor a `Result` or an `Option` (of anything but a `bool`), \
             so the rule cannot tell when it passes"
        )),
        _ => Err(format!("the functions named `{check}` return different types; name one by `Type::name`")),
    }
}

/// Why a `check` item does not guard the call its line names: the check
/// must run, and pass, before the call on every path (flow.rs). On a
/// `call` line it guards the line's call. A `theorem` or `lemma` line has
/// no call of its own, so the item names one: `check NAME before CALLEE in
/// FILE FUNCTION`. An `impl` line has no call to guard.
fn check_errors(sources: &[Source], target: &str, guard: &Guard) -> Vec<String> {
    let gate = |file: &str, func: &str, check: &str, callee: &str, lines: Option<&[usize]>| -> Vec<String> {
        let pass = match pass_of(sources, check) {
            Ok(p) => p,
            Err(e) => return vec![e],
        };
        match sources.iter().find(|s| s.rel == file) {
            None => vec![format!("{file} is not a source file")],
            Some(s) => flow::gate_errors(&s.text, func, (last_segment(check), pass), last_segment(callee), lines)
                .into_iter()
                .map(|e| format!("{file}: {e}"))
                .collect(),
        }
    };
    let name = target.split(' ').next().unwrap_or_default();
    match guard {
        Guard::Impl { .. } => vec![String::from(
            "an `impl` line has no call for a check to run before; cover it with a test that runs the method, \
             or with the DESIGN.md section that argues it",
        )],
        Guard::Call { .. } if target.contains(' ') => {
            vec![String::from("on a `call` line, write `check NAME`: the line names the call")]
        },
        Guard::Call { .. } if pass_of(sources, name).is_err() => pass_of(sources, name).err().into_iter().collect(),
        Guard::Call { func, .. } if func.ends_with('!') => {
            vec![format!("the call is in the macro `{func}`, so no check in a function can run before it")]
        },
        Guard::Call { lines, .. } if lines.is_empty() => Vec::new(),
        Guard::Call { file, func, callee, lines } => gate(file, func, target, callee, Some(lines)),
        Guard::Claim => {
            let named = target.split_once(" before ").and_then(|(check, rest)| {
                let (callee, place) = rest.split_once(" in ")?;
                let (file, func) = place.trim().split_once(' ')?;
                Some((check.trim(), callee.trim(), file.trim(), func.trim()))
            });
            match named {
                Some((check, callee, file, func)) => gate(file, func, check, callee, None),
                None => vec![String::from(
                    "on a `theorem` or `lemma` line, write `check NAME before CALLEE in FILE FUNCTION`: \
                     the call that runs only after the check passes",
                )],
            }
        },
    }
}

/// Why the cover of a line does not hold. Items are separated by `;`, and
/// each may end with a comment in parentheses:
///
/// * `test NAME`: see [`test_errors`];
/// * `check NAME`: see [`check_errors`];
/// * `ensures NAME`: a verified function whose `ensures` gives the
///   argument the property;
/// * `invariant TYPE::PRED`: `PRED` holds of every `TYPE` the glue holds
///   ([`invariant_errors`]);
/// * `design HEADING`: a DESIGN.md section that argues it (a heading that
///   ends in a parenthetical may be named without it). Nothing checks the
///   argument, so `checks/covers.txt` counts these items ([`unchecked`]).
fn cover_errors(sources: &[Source], design: &str, cover: &str, guard: &Guard) -> Vec<String> {
    let mut errs = Vec::new();
    for (item, kind, target) in items(cover) {
        let (owner, name) = owner_name(target);
        let found = match kind {
            "test" => test_errors(sources, target, guard),
            "exercise" if matches!(guard, Guard::Claim) => Vec::new(), // checked together by trust_sites
            "check" => check_errors(sources, target, guard),
            "ensures" => {
                let ok = sources.iter().filter(|s| s.verified).flat_map(|s| &s.scan.defs).any(|d| {
                    d.kind == "fn"
                        && d.name == name
                        && owner.is_none_or(|o| d.owner.as_deref() == Some(o))
                        && !d.ghost
                        && d.ensures
                });
                if ok {
                    Vec::new()
                } else {
                    vec![format!("`{target}` is not a verified exec function with an `ensures`")]
                }
            },
            "invariant" => match owner {
                Some(o) => invariant_errors(sources, o, name),
                None => vec![format!("`{target}` is not `TYPE::PRED`")],
            },
            "design" => {
                let ok = design.lines().filter(|l| l.starts_with('#')).any(|l| {
                    let h = l.trim_start_matches('#').trim();
                    h == target || h.split_once(" (").is_some_and(|(h, _)| h == target)
                });
                if ok {
                    Vec::new()
                } else {
                    vec![format!("`{target}` is not a DESIGN.md heading")]
                }
            },
            _ => vec![String::from(
                "expected test, check, ensures, invariant or design (also exercise for a theorem or lemma)",
            )],
        };
        errs.extend(found.into_iter().map(|e| format!("`{item}`: {e}")));
    }
    errs
}

/// A test that must run a guarded call, or a glue method that verified
/// code relies on. The coverage step (cover.rs) runs it alone, under
/// coverage, and fails unless it runs a line in each of `sites`.
#[derive(Debug, PartialEq, Eq)]
pub struct Obligation {
    /// The line of `checks/hypotheses.txt`.
    pub at: usize,
    pub test: String,
    /// The crate's directory, e.g. `crates/clank`.
    pub krate: String,
    /// The integration test that holds it, or `None` for the library.
    pub target: Option<String>,
    /// Production file, or the test source for a plain claim.
    pub file: String,
    /// Required line ranges. Empty only for a plain claim test.
    pub sites: Vec<(usize, usize)>,
}

/// The lines of the method `Trait::method` in the glue's `impl Trait for
/// ty` in `file`.
fn impl_site(sources: &[Source], file: &str, ty: &str, method: &str) -> Option<(usize, usize)> {
    let (tr, m) = method.rsplit_once("::")?;
    let s = sources.iter().find(|s| s.rel == file)?;
    let mut impls = s.scan.impls.iter().filter(|i| !i.test && i.self_ty == ty && i.trait_name == tr);
    impls
        .find_map(|i| s.scan.extents.iter().find(|e| e.name == m && i.line <= e.first && e.last <= i.last))
        .map(|e| (e.first, e.last))
}

/// Connect a theorem or lemma to a particular production line, including
/// failure branches in adapters with no Verus precondition. A marker must
/// be unique and claimed. The test must actually execute that line.
pub fn trust_sites(sources: &[Source], list: &str) -> (Vec<Obligation>, Vec<String>) {
    let mut sites = BTreeMap::new();
    let mut used = BTreeSet::new();
    let mut errs = Vec::new();
    let mut out = Vec::new();
    for s in sources.iter().filter(|s| s.rel.starts_with("crates/clank/src/")) {
        for (i, line) in s.text.lines().enumerate() {
            let Some((code, tag)) = line.split_once("// trust-site:") else { continue };
            let tag = tag.trim();
            let at = i + 1;
            if code.trim().is_empty()
                || tag.split_whitespace().count() != 1
                || !s.scan.extents.iter().any(|e| e.first <= at && at <= e.last)
            {
                errs.push(format!("{}:{at}: put one trust-site name on an executable line", s.rel));
            }
            if sites.insert(tag, (&s.rel, at)).is_some() {
                errs.push(format!("{}:{at}: duplicate trust-site {tag}", s.rel));
            }
        }
    }
    for (i, line) in list.lines().enumerate() {
        let n = i + 1;
        let line = line.trim();
        let k = line.split('|').next().unwrap_or("").trim();
        let count = match k {
            "theorem" => 4,
            "lemma" => 3,
            _ => continue,
        };
        let f = fields(line, count);
        let Some(cover) = f.get(count - 1) else { continue };
        for (item, kind, target) in items(cover) {
            // Plain claim citations must pass in isolation too. Only an
            // exercise identifies a production line that must execute.
            let (name, site) = match kind {
                "test" => (target, None),
                "exercise" => {
                    let Some((name, tag)) = target.split_once(" at ") else {
                        errs.push(format!("{LIST_PATH}:{n}: expected exercise TEST at SITE"));
                        continue;
                    };
                    let Some(&(file, at)) = sites.get(tag) else {
                        errs.push(format!("{LIST_PATH}:{n}: no trust-site {tag}"));
                        continue;
                    };
                    used.insert(tag.to_string());
                    (name, Some((file, at)))
                },
                _ => continue,
            };
            match the_test(sources, name) {
                Ok((s, d)) => {
                    let (krate, target) = test_target(sources, &s.rel).expect("the_test checked its target");
                    out.push(Obligation {
                        at: n,
                        test: d.name.clone(),
                        krate,
                        target,
                        file: site.map_or_else(|| s.rel.clone(), |(file, _)| file.clone()),
                        sites: site.map_or_else(Vec::new, |(_, at)| vec![(at, at)]),
                    });
                },
                Err(e) => errs.push(format!("{LIST_PATH}:{n}: {item}: {e}")),
            }
        }
    }
    for (tag, (file, at)) in sites {
        if !used.contains(tag) {
            errs.push(format!("{file}:{at}: trust-site {tag} has no exercise in {LIST_PATH}"));
        }
    }
    (out, errs)
}

/// All test and exercise items for the coverage step.
/// An item that names no single runnable test, or a line whose call the
/// code no longer makes, is an error; `cargo xtask lint` says more.
pub fn obligations(
    sources: &[Source],
    callees: &[Callee],
    clippy: &Clippy,
    list: &str,
) -> Result<Vec<Obligation>, Vec<String>> {
    let found = calls(sources, callees, clippy);
    let (mut out, mut errs) = trust_sites(sources, list);
    for (n, line) in list.lines().enumerate().map(|(n, l)| (n + 1, l.trim())) {
        let f = fields(line, 5);
        let (file, sites, cover) = match f.as_slice() {
            [k, file, func, callee, cover] if k == "call" => {
                let lines = found.get(&(file.clone(), func.clone(), callee.clone())).cloned().unwrap_or_default();
                (file, lines.into_iter().map(|l| (l, l)).collect::<Vec<_>>(), cover)
            },
            [k, file, ty, method, cover] if k == "impl" => {
                (file, impl_site(sources, file, ty, method).into_iter().collect(), cover)
            },
            _ => continue,
        };
        for (item, _, target) in items(cover).filter(|(_, k, _)| *k == "test") {
            let run = the_test(sources, target).ok().and_then(|(s, d)| Some((test_target(sources, &s.rel)?, d)));
            match run {
                Some(((krate, t), d)) if !sites.is_empty() => out.push(Obligation {
                    at: n,
                    test: d.name.clone(),
                    krate,
                    target: t,
                    file: file.clone(),
                    sites: sites.clone(),
                }),
                _ => errs.push(format!(
                    "{LIST_PATH}:{n}: `{item}`: no single test, or nothing for it to run; `cargo xtask lint` says why"
                )),
            }
        }
    }
    if errs.is_empty() {
        Ok(out)
    } else {
        Err(errs)
    }
}

/// The kinds of cover item that no rule checks against the code.
pub const UNCHECKED: [&str; 2] = ["design", "test without a guarded call"];

/// The cover items that no rule checks against the code, by kind
/// (`checks/covers.txt`): each `design` item, and each `test` item on a
/// `theorem` or `lemma` line, which names no call for the coverage step
/// to find.
pub fn unchecked(list: &str) -> BTreeMap<String, u64> {
    let mut out: BTreeMap<String, u64> = UNCHECKED.iter().map(|k| (k.to_string(), 0)).collect();
    for line in list.lines().map(str::trim) {
        let kind = fields(line, 2).first().cloned().unwrap_or_default();
        let n = match kind.as_str() {
            "call" | "impl" => 5,
            "theorem" => 4,
            "lemma" => 3,
            _ => continue,
        };
        let f = fields(line, n);
        let Some(cover) = f.get(n - 1).filter(|_| f.len() == n) else { continue };
        for (_, k, _) in items(cover) {
            let key = match (k, kind.as_str()) {
                ("design", _) => UNCHECKED[0],
                ("test", "theorem" | "lemma") => UNCHECKED[1],
                _ => continue,
            };
            *out.entry(key.to_string()).or_default() += 1;
        }
    }
    out
}

/// Why `pred` may fail to hold of a `ty` the glue holds. It holds when:
///
/// * `ty` is a struct in a verified crate with no public field and no
///   derived `Default`, so the glue (which has no `unsafe`) makes and
///   changes one only through the verified crates' public functions;
/// * `pred` is a spec function of `ty`;
/// * each public exec function in a verified crate whose return type
///   names `ty` (or `Self`, in `ty`'s impl) mentions `.pred()` in its
///   `ensures`, and each one that borrows a `ty` mutably as `x` ensures
///   `final(x).pred()`. Trait implementations count as public.
///
/// A function returning a `ty` under a condition passes (`r matches Ok(e)
/// ==> e.inv()`), so its result is covered only where the condition holds.
pub fn invariant_errors(sources: &[Source], ty: &str, pred: &str) -> Vec<String> {
    let defs = || {
        sources
            .iter()
            .filter(|s| s.verified)
            .flat_map(|s| s.scan.defs.iter().map(move |d| (s, d)))
            .filter(|(_, d)| !d.test)
    };
    let Some((_, t)) = defs().find(|(_, d)| d.kind == "struct" && d.name == ty) else {
        return vec![format!("`{ty}` is not a struct in a verified crate")];
    };
    let mut errs = Vec::new();
    if t.derives.iter().any(|d| d == "Default") {
        errs.push(format!("`{ty}` derives `Default`"));
    }
    if !defs().any(|(_, d)| d.kind == "fn" && d.ghost && d.owner.as_deref() == Some(ty) && d.name == pred) {
        errs.push(format!("`{pred}` is not a spec function of `{ty}`"));
    }
    let names = |ids: &std::collections::BTreeSet<String>, d: &Def| {
        ids.contains(ty) || (ids.contains("Self") && d.owner.as_deref() == Some(ty))
    };
    for (s, d) in defs() {
        let at = format!("{}:{}", s.rel, d.line);
        let me = d.owner.as_ref().map_or_else(|| d.name.clone(), |o| format!("{o}::{}", d.name));
        if d.kind == "field" && d.public && d.owner.as_deref() == Some(ty) {
            errs.push(format!("its field `{me}` ({at}) is public"));
        }
        if d.kind != "fn" || !d.public || d.ghost {
            continue;
        }
        if names(&d.ret, d) && !d.post.iter().any(|p| p.contains(&format!(".{pred}()"))) {
            errs.push(format!("`{me}` ({at}) returns a `{ty}`, and its `ensures` does not mention `.{pred}()`"));
        }
        for (x, ids) in &d.muts {
            let keep = format!("final({x}).{pred}()");
            if names(ids, d) && !d.post.contains(&keep) {
                errs.push(format!("`{me}` ({at}) borrows a `{ty}` mutably, and does not ensure `{keep}`"));
            }
        }
    }
    errs
}

/// Glue impls keyed `(file, self type, Trait::method)`, with the impl's line.
pub type Impls = BTreeMap<(String, String, String), usize>;

/// The trait methods with an `ensures` that the glue implements. Also the
/// lines where the glue renames such a trait.
pub fn impl_obligations(sources: &[Source]) -> (Impls, Vec<String>) {
    // Trait name -> its exec methods with an `ensures`.
    let mut methods: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for s in sources.iter().filter(|s| s.verified) {
        let traits: BTreeSet<(&[String], &str)> = s
            .scan
            .defs
            .iter()
            .filter(|d| d.kind == "trait" && d.public && !d.test)
            .map(|d| (d.path.as_slice(), d.name.as_str()))
            .collect();
        for d in s.scan.defs.iter().filter(|d| d.kind == "fn" && !d.ghost && !d.test && d.ensures) {
            if let Some(t) = d.owner.as_deref().filter(|t| traits.contains(&(d.path.as_slice(), *t))) {
                methods.entry(t).or_default().push(&d.name);
            }
        }
    }
    let glue = sources.iter().filter(|s| !s.verified && !s.rel.contains("/tests/") && !s.rel.ends_with("/tests.rs"));
    let mut out = BTreeMap::new();
    let mut renames = Vec::new();
    for s in glue {
        for i in s.scan.impls.iter().filter(|i| !i.test) {
            for m in methods.get(i.trait_name.as_str()).into_iter().flatten() {
                out.insert((s.rel.clone(), i.self_ty.clone(), format!("{}::{m}", i.trait_name)), i.line);
            }
        }
        for (a, line) in s.scan.renames.iter().filter(|(a, _)| methods.contains_key(a.as_str())) {
            renames.push(format!(
                "{}:{line}: renames the verified trait `{a}`; the rule finds its impls by name, so use the name",
                s.rel
            ));
        }
    }
    (out, renames)
}

/// A proof function with a `requires` that no verified exec code reaches.
#[derive(Debug)]
pub struct Lemma {
    /// Its path by definition site, e.g. `clank_exec::join::theorem_and_shape`.
    pub id: String,
    pub clause: String,
    /// `file:line` of its definition.
    pub at: String,
}

/// The proof functions with a `requires` that nothing calls: no verified
/// exec function, no `verus!` code outside a function body (`broadcast
/// use` and `broadcast group`), no function in `roots` (those that state
/// the top-level theorems), and no other proof function, directly or
/// through others. Verus proves a `requires` where the function is called,
/// so the `requires` of such a lemma holds nowhere in the running code;
/// whatever cites the lemma relies on an argument outside Verus. A lemma
/// called only by such a lemma is not listed: its `requires` is proven
/// from the caller's.
///
/// A body calls every function it names. Names are not resolved: a use of
/// any function with the same name counts, so the rule can miss a lemma,
/// never flag one that is called. The tests call nothing. Of two lemmas
/// that only call each other, both are listed.
pub fn unreached_lemmas(sources: &[Source], roots: &BTreeSet<String>) -> Vec<Lemma> {
    let verified = || sources.iter().filter(|s| s.verified);
    let fns = || verified().flat_map(|s| s.scan.defs.iter()).filter(|d| d.kind == "fn" && !d.test);
    let mut uses: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for d in fns() {
        uses.entry(d.name.as_str()).or_default().extend(d.uses.iter().map(String::as_str));
    }
    fn reach<'a>(uses: &BTreeMap<&'a str, BTreeSet<&'a str>>, mut todo: Vec<&'a str>) -> BTreeSet<&'a str> {
        let mut seen = BTreeSet::new();
        while let Some(n) = todo.pop() {
            if seen.insert(n) {
                todo.extend(uses.get(n).into_iter().flatten().copied().filter(|m| *m != n));
            }
        }
        seen
    }
    let mut start: Vec<&str> = verified().flat_map(|s| s.scan.top_uses.iter().map(String::as_str)).collect();
    start.extend(fns().filter(|d| !d.ghost).map(|d| d.name.as_str()));
    start.extend(roots.iter().map(String::as_str));
    let reached = reach(&uses, start);
    // The ghost functions nothing reaches, and what each of them reaches
    // (itself excluded unless a cycle leads back).
    let loose: BTreeSet<&str> =
        fns().filter(|d| d.ghost && !reached.contains(d.name.as_str())).map(|d| d.name.as_str()).collect();
    let from: BTreeMap<&str, BTreeSet<&str>> =
        loose.iter().map(|&m| (m, reach(&uses, uses.get(m).into_iter().flatten().copied().collect()))).collect();
    // A lemma is called if another loose function reaches it and it does
    // not reach that function back.
    let called =
        |l: &str| from.iter().any(|(m, r)| *m != l && r.contains(l) && !from.get(l).is_some_and(|b| b.contains(m)));
    let mut out = Vec::new();
    for s in verified() {
        for r in s.scan.requires.iter().filter(|r| r.ghost && loose.contains(r.name.as_str()) && !called(&r.name)) {
            let segs: Vec<String> = s.module.iter().chain(&r.path).cloned().collect();
            out.push(Lemma {
                id: join(&s.krate, &segs, r.owner.as_ref(), &r.name),
                clause: r.clause.clone(),
                at: format!("{}:{}", s.rel, r.line),
            });
        }
    }
    out
}

/// A `statement` line: the Verus function that states a top-level theorem,
/// or `open`.
#[derive(Debug, Clone)]
pub struct Statement {
    pub theorem: String,
    /// The function's path by definition site; `None` for `open`.
    pub target: Option<String>,
    /// The function's `requires` (`none` if it has none), or for `open`,
    /// what is missing.
    pub text: String,
    pub line: usize,
}

/// The `statement` lines of the list.
pub fn statements(list: &str) -> Vec<Statement> {
    let mut out = Vec::new();
    for (n, line) in list.lines().enumerate().map(|(n, l)| (n + 1, l.trim())) {
        if let [kind, theorem, target, text] = fields(line, 4).as_slice() {
            if kind == "statement" {
                out.push(Statement {
                    theorem: theorem.clone(),
                    target: Some(target.clone()).filter(|t| t != "open"),
                    text: text.clone(),
                    line: n,
                });
            }
        }
    }
    out
}

/// The errors of a `witness` line that names `witness` for the theorem
/// stated by `target`. A witness is a function of a verified crate, outside
/// the tests, with no `requires` and no trust marker, whose body calls the
/// theorem's function. Verus proves the `requires` of each call, so the
/// witness shows that the theorem's hypotheses hold together on the run it
/// builds; without one, hypotheses that contradict each other would prove
/// anything. Names are not resolved, so the theorem's name must be defined
/// once. A call under a condition that never holds escapes the rule, since
/// Verus proves anything there; the line says what run the witness builds,
/// for review.
fn witness_errors(sources: &[Source], witness: &str, target: &str) -> Vec<String> {
    let short = target.rsplit("::").next().unwrap_or(target);
    let mut errs = Vec::new();
    let verified = || sources.iter().filter(|s| s.verified);
    let defined = verified().flat_map(|s| s.scan.defs.iter()).filter(|d| d.kind == "fn" && d.name == short).count();
    if defined != 1 {
        errs.push(format!(
            "`{short}` is defined {defined} times in the verified crates; a witness calls it by name, so give it a name of its own"
        ));
    }
    let found = verified().find_map(|s| {
        s.scan.defs.iter().filter(|d| d.kind == "fn" && !d.test).find_map(|d| {
            let segs: Vec<String> = s.module.iter().chain(&d.path).cloned().collect();
            (join(&s.krate, &segs, d.owner.as_ref(), &d.name) == witness).then_some((s, d))
        })
    });
    let Some((s, d)) = found else {
        errs.push(format!("`{witness}` is not a function of a verified crate outside the tests"));
        return errs;
    };
    let at = format!("{}:{}", s.rel, d.line);
    if s.scan.requires.iter().any(|r| r.line == d.line && r.name == d.name) {
        errs.push(format!("`{witness}` ({at}) has a `requires`, which Verus assumes in its body; a witness has none"));
    }
    if let Some(m) = s.scan.markers.iter().find(|m| m.item == d.name) {
        errs.push(format!("`{witness}` ({at}) is trusted ({}), so Verus does not check its call", m.kind));
    }
    if !d.uses.contains(short) {
        errs.push(format!("`{witness}` ({at}) does not call `{short}`"));
    }
    errs
}

/// The public proof functions of the verified crates by path, with their
/// `requires` (`none` if they have none) and `file:line`.
fn proof_fns(sources: &[Source]) -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    for s in sources.iter().filter(|s| s.verified) {
        for d in s.scan.defs.iter().filter(|d| d.kind == "fn" && d.ghost && d.public && !d.test) {
            let segs: Vec<String> = s.module.iter().chain(&d.path).cloned().collect();
            let pre = s.scan.requires.iter().find(|r| r.line == d.line && r.name == d.name);
            out.insert(
                join(&s.krate, &segs, d.owner.as_ref(), &d.name),
                (pre.map_or_else(|| String::from("none"), |r| r.clause.clone()), format!("{}:{}", s.rel, d.line)),
            );
        }
    }
    out
}

/// The rows of the status table under DESIGN.md's top-level theorems:
/// `| 1. Durability | stated | connected |` as (name, stated).
fn status_rows(design: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut inside = false;
    for l in design.lines() {
        if let Some(h) = l.strip_prefix("## ") {
            inside = h.trim() == "Top-level theorems";
            continue;
        }
        let cells: Vec<&str> = l.split('|').map(str::trim).collect();
        if let (true, Some(""), Some(name), Some(stated)) = (inside, cells.first().copied(), cells.get(1), cells.get(2))
        {
            if let Some((num, name)) = name.split_once(". ") {
                if !num.is_empty() && num.chars().all(|c| c.is_ascii_digit()) {
                    out.insert(name.to_string(), stated.to_string());
                }
            }
        }
    }
    out
}

/// Where README.md keeps the generated status of the top-level theorems.
pub const README_BEGIN: &str = "<!-- theorems: generated from checks/hypotheses.txt; `cargo xtask lint` prints it -->";
pub const README_END: &str = "<!-- /theorems -->";

/// The status block README.md must hold, from the `statement` and `theorem`
/// lines: for each top-level theorem, the function that states it in Verus
/// (or what is missing), and its hypotheses by how they are covered. A
/// hypothesis marked `(open)` is open. Use the weakest evidence cited:
/// a kernel postcondition cannot prove a caller's tested dispatch rule.
pub fn readme_block(list: &str, design: &str) -> String {
    let stated: BTreeMap<String, Statement> = statements(list).into_iter().map(|s| (s.theorem.clone(), s)).collect();
    let mut hyps: BTreeMap<String, [usize; 4]> = BTreeMap::new();
    for line in list.lines().map(str::trim) {
        if let [kind, name, hyp, cover] = fields(line, 4).as_slice() {
            if kind == "theorem" {
                let kinds: Vec<&str> =
                    cover.split(';').map(|i| i.trim().split(' ').next().unwrap_or_default()).collect();
                let has = |k: &str| kinds.contains(&k);
                let bucket = if hyp.ends_with("(open)") {
                    3
                } else if has("design") || has("test") || has("exercise") {
                    2
                } else if has("check") {
                    1
                } else if has("ensures") || has("invariant") {
                    0
                } else {
                    2
                };
                if let Some(c) = hyps.entry(name.clone()).or_default().get_mut(bucket) {
                    *c += 1;
                }
            }
        }
    }
    let mut out = format!(
        "{README_BEGIN}\n| Top-level theorem | Stated in Verus as | Hypotheses proven | checked at run time | argued or tested | open |\n|---|---|---|---|---|---|\n"
    );
    for t in theorems(design) {
        let s = match stated.get(&t) {
            Some(Statement { target: Some(f), .. }) => format!("`{}`", f.rsplit("::").next().unwrap_or(f)),
            Some(Statement { text, .. }) => format!("not yet: {text}"),
            None => String::from("?"),
        };
        let [proven, checked, argued, open] = hyps.get(&t).copied().unwrap_or_default();
        out.push_str(&format!("| {t} | {s} | {proven} | {checked} | {argued} | {open} |\n"));
    }
    out.push_str(README_END);
    out
}

/// Why README.md does not hold [`readme_block`].
pub fn readme_errors(list: &str, design: &str, readme: &str) -> Vec<String> {
    let want = readme_block(list, design);
    let have = readme.split_once(README_BEGIN).and_then(|(_, r)| r.split_once(README_END)).map(|(b, _)| b);
    match have {
        Some(b) if format!("{README_BEGIN}{b}{README_END}") == want => Vec::new(),
        _ => vec![format!(
            "README.md: the status of the top-level theorems must be the block generated from {LIST_PATH}:\n{want}"
        )],
    }
}

/// The calls the glue makes, keyed `(file, function, callee)`.
pub fn calls(
    sources: &[Source],
    callees: &[Callee],
    clippy: &Clippy,
) -> BTreeMap<(String, String, String), Vec<usize>> {
    let by_path: BTreeMap<&str, &Callee> =
        callees.iter().flat_map(|c| c.paths.iter().map(move |p| (p.as_str(), c))).collect();
    let mut found: BTreeMap<(String, String, String), Vec<usize>> = BTreeMap::new();
    for h in &clippy.hits {
        if let Some(c) = by_path.get(h.path.as_str()) {
            let f = enclosing(sources, &h.file, h.line);
            found.entry((h.file.clone(), f, c.id.clone())).or_default().push(h.line);
        }
    }
    found
}

/// Compare the code with `checks/hypotheses.txt`.
pub fn check(sources: &[Source], callees: &[Callee], clippy: &Clippy, list: &str, design: &str) -> Vec<String> {
    let (_, mut errs) = trust_sites(sources, list);
    let mut fail = |m: String| errs.push(format!("hypotheses: {m}"));
    if !clippy.unresolved.contains(SENTINEL) {
        fail(format!(
            "clippy did not report `{SENTINEL}` as unresolvable, so its output is not read correctly; fix crates/xtask/src/hyp.rs"
        ));
    }
    for c in callees {
        if c.paths.iter().all(|p| clippy.unresolved.contains(p)) {
            fail(format!(
                "clippy cannot name `{}` ({}), so calls to it would go unseen; make it `pub(crate)`, or make its module public",
                c.id, c.at
            ));
        }
    }
    let found = calls(sources, callees, clippy);
    let clause: BTreeMap<&str, &str> = callees.iter().map(|c| (c.id.as_str(), c.clause.as_str())).collect();
    let called: BTreeSet<&str> = found.keys().map(|(_, _, c)| c.as_str()).collect();
    let theorems = theorems(design);
    let stmts = statements(list);
    let roots: BTreeSet<String> = stmts
        .iter()
        .filter_map(|s| s.target.as_ref())
        .map(|t| t.rsplit("::").next().unwrap_or(t).to_string())
        .collect();
    let unreached = unreached_lemmas(sources, &roots);
    let lemmas: BTreeMap<&str, &Lemma> = unreached.iter().map(|l| (l.id.as_str(), l)).collect();
    let mut lemmas_listed: BTreeSet<String> = BTreeSet::new();

    let mut listed: BTreeMap<(String, String, String), Vec<usize>> = BTreeMap::new();
    let mut requires: BTreeMap<String, usize> = BTreeMap::new();
    let mut stated: BTreeSet<String> = BTreeSet::new();
    let mut witnesses: BTreeSet<String> = BTreeSet::new();
    let (impls, renames) = impl_obligations(sources);
    for r in renames {
        fail(r);
    }
    let mut impls_listed: BTreeSet<(String, String, String)> = BTreeSet::new();
    for (n, line) in list.lines().enumerate().map(|(n, l)| (n + 1, l.trim())) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let kind = fields(line, 2).first().cloned().unwrap_or_default();
        let (cover, f, guard) = match kind.as_str() {
            "requires" => {
                let f = fields(line, 3);
                let [_, callee, text] = f.as_slice() else {
                    fail(format!("{LIST_PATH}:{n}: expected `requires | callee | clause`"));
                    continue;
                };
                if requires.insert(callee.clone(), n).is_some() {
                    fail(format!("{LIST_PATH}:{n}: `{callee}` is listed twice"));
                }
                let lemma = lemmas.get(callee.as_str()).map(|l| l.clause.as_str());
                match clause.get(callee.as_str()).copied().or(lemma) {
                    Some(_) if lemma.is_none() && !called.contains(callee.as_str()) => {
                        fail(format!("{LIST_PATH}:{n}: the glue no longer calls `{callee}`; remove the line"));
                    },
                    Some(code) if squash(code) != squash(text) => fail(format!(
                        "{LIST_PATH}:{n}: the `requires` of `{callee}` is now `{code}`; check each of its `call` or `lemma` lines, then update the line"
                    )),
                    Some(_) => {},
                    None => fail(format!(
                        "{LIST_PATH}:{n}: `{callee}` is neither a public exec function with a `requires` in a verified crate \
                         nor a proof function with a `requires` that no verified code reaches; remove the line"
                    )),
                }
                continue;
            },
            "lemma" => {
                let f = fields(line, 3);
                let [_, id, cover] = f.as_slice() else {
                    fail(format!("{LIST_PATH}:{n}: expected `lemma | function | covered by`"));
                    continue;
                };
                if !lemmas.contains_key(id.as_str()) {
                    fail(format!(
                        "{LIST_PATH}:{n}: `{id}` is not a proof function with a `requires` that no verified code reaches; remove the line"
                    ));
                }
                if !lemmas_listed.insert(id.clone()) {
                    fail(format!("{LIST_PATH}:{n}: listed twice"));
                }
                (cover.clone(), f.clone(), Guard::Claim)
            },
            "statement" => {
                let Some(st) = stmts.iter().find(|s| s.line == n) else {
                    fail(format!(
                        "{LIST_PATH}:{n}: expected `statement | theorem | function | its requires (or none)` or `statement | theorem | open | what is missing`"
                    ));
                    continue;
                };
                if !theorems.contains(&st.theorem) {
                    fail(format!(
                        "{LIST_PATH}:{n}: `{}` is not a top-level theorem in DESIGN.md ({theorems:?})",
                        st.theorem
                    ));
                }
                if let Some(t) = &st.target {
                    match proof_fns(sources).get(t) {
                        None => fail(format!("{LIST_PATH}:{n}: `{t}` is not a public proof function in a verified crate")),
                        Some((pre, at)) if squash(pre) != squash(&st.text) => fail(format!(
                            "{LIST_PATH}:{n}: the `requires` of `{t}` ({at}) is now `{pre}`; check the theorem's `theorem` lines, then update the line"
                        )),
                        Some(_) => {},
                    }
                }
                if st.text.is_empty() {
                    fail(format!("{LIST_PATH}:{n}: a field is empty"));
                }
                continue;
            },
            "witness" => {
                let f = fields(line, 4);
                let [_, name, func, text] = f.as_slice() else {
                    fail(format!("{LIST_PATH}:{n}: expected `witness | theorem | function | the run it builds`"));
                    continue;
                };
                if f.iter().any(String::is_empty) {
                    fail(format!("{LIST_PATH}:{n}: a field is empty"));
                }
                let _ = text;
                match stmts.iter().find(|s| &s.theorem == name).map(|s| s.target.as_ref()) {
                    None => fail(format!("{LIST_PATH}:{n}: `{name}` has no `statement` line")),
                    Some(None) => fail(format!(
                        "{LIST_PATH}:{n}: `{name}` is open; its witness comes with the function that states it"
                    )),
                    Some(Some(t)) => {
                        for e in witness_errors(sources, func, t) {
                            fail(format!("{LIST_PATH}:{n}: {e}"));
                        }
                    },
                }
                if !witnesses.insert(name.clone()) {
                    fail(format!("{LIST_PATH}:{n}: `{name}` has more than one `witness` line"));
                }
                continue;
            },
            "call" => {
                let f = fields(line, 5);
                let [_, file, func, callee, cover] = f.as_slice() else {
                    fail(format!("{LIST_PATH}:{n}: expected `call | file | function | callee | covered by`"));
                    continue;
                };
                let key = (file.clone(), func.clone(), callee.clone());
                let lines = found.get(&key).cloned().unwrap_or_default();
                listed.entry(key).or_default().push(n);
                let guard = Guard::Call { file: file.clone(), func: func.clone(), callee: callee.clone(), lines };
                (cover.clone(), f.clone(), guard)
            },
            "impl" => {
                let f = fields(line, 5);
                let [_, file, ty, method, cover] = f.as_slice() else {
                    fail(format!("{LIST_PATH}:{n}: expected `impl | file | type | Trait::method | covered by`"));
                    continue;
                };
                let key = (file.clone(), ty.clone(), method.clone());
                if !impls.contains_key(&key) {
                    fail(format!(
                        "{LIST_PATH}:{n}: the glue has no `impl` of `{method}` for `{ty}` in {file} with an `ensures` to meet; remove the line"
                    ));
                }
                if !impls_listed.insert(key) {
                    fail(format!("{LIST_PATH}:{n}: listed twice"));
                }
                let guard = Guard::Impl { body: impl_site(sources, file, ty, method).is_some() };
                (cover.clone(), f.clone(), guard)
            },
            "theorem" => {
                let f = fields(line, 4);
                let [_, name, _, cover] = f.as_slice() else {
                    fail(format!("{LIST_PATH}:{n}: expected `theorem | name | hypothesis | covered by`"));
                    continue;
                };
                if !theorems.contains(name) {
                    fail(format!("{LIST_PATH}:{n}: `{name}` is not a top-level theorem in DESIGN.md ({theorems:?})"));
                }
                stated.insert(name.clone());
                (cover.clone(), f.clone(), Guard::Claim)
            },
            _ => {
                fail(format!(
                    "{LIST_PATH}:{n}: a line starts with `requires`, `call`, `impl`, `lemma`, `statement`, `witness` or `theorem`"
                ));
                continue;
            },
        };
        if cover.is_empty() || f.iter().any(String::is_empty) {
            fail(format!("{LIST_PATH}:{n}: a field is empty"));
        }
        for e in cover_errors(sources, design, &cover, &guard) {
            fail(format!("{LIST_PATH}:{n}: {e}"));
        }
    }
    for ((file, func, callee), lines) in &found {
        let have = listed.get(&(file.clone(), func.clone(), callee.clone())).map_or(0, Vec::len);
        if lines.len() > have {
            let at: Vec<String> = lines.iter().map(usize::to_string).collect();
            fail(format!(
                "{file}:{}: `{func}` calls `{callee}` {} time(s), {LIST_PATH} lists {have}; Verus does not check its `requires` here, \
                 so add `call | {file} | {func} | {callee} | <what covers it>`",
                at.join(","),
                lines.len()
            ));
        }
    }
    for ((file, func, callee), ns) in &listed {
        let have = found.get(&(file.clone(), func.clone(), callee.clone())).map_or(0, Vec::len);
        if ns.len() > have {
            fail(format!(
                "{LIST_PATH}:{}: lists `{file} | {func} | {callee}` {} time(s), the code has {have}; update the list",
                ns.first().copied().unwrap_or(0),
                ns.len()
            ));
        }
    }
    for c in &called {
        if !requires.contains_key(*c) {
            let text = clause.get(c).copied().unwrap_or("?");
            fail(format!("the glue calls `{c}`; add its precondition: `requires | {c} | {text}`"));
        }
    }
    for ((file, ty, method), line) in &impls {
        if !impls_listed.contains(&(file.clone(), ty.clone(), method.clone())) {
            fail(format!(
                "{file}:{line}: `{ty}` implements `{method}`, whose `ensures` verified code relies on and Verus does not \
                 check here; add `impl | {file} | {ty} | {method} | <what covers it>`"
            ));
        }
    }
    for l in &unreached {
        if !requires.contains_key(&l.id) {
            fail(format!(
                "{}: no verified code reaches `{}`, so nothing proves its `requires`; call it from the code whose proof needs it, \
                 delete it, or add `requires | {} | {}`",
                l.at, l.id, l.id, l.clause
            ));
        }
        if !lemmas_listed.contains(&l.id) {
            fail(format!(
                "{}: no verified code reaches `{}`, so nothing proves its `requires`; call it from the code whose proof needs it, \
                 delete it, or add `lemma | {} | <what covers it>`",
                l.at, l.id, l.id
            ));
        }
    }
    let rows = status_rows(design);
    for t in &theorems {
        let mine: Vec<&Statement> = stmts.iter().filter(|s| &s.theorem == t).collect();
        match mine.as_slice() {
            [] => fail(format!(
                "DESIGN.md's top-level theorem `{t}` has no `statement` line; add `statement | {t} | <proof function> | <its requires>` or `statement | {t} | open | <what is missing>`"
            )),
            [st] => {
                let short = st.target.as_ref().map(|f| f.rsplit("::").next().unwrap_or(f).to_string());
                match (rows.get(t), &short) {
                    (None, _) => fail(format!("DESIGN.md: the status table under Top-level theorems has no row for `{t}`")),
                    (Some(cell), Some(f)) if !cell.starts_with("yes") || !cell.contains(&format!("`{f}`")) => fail(format!(
                        "DESIGN.md: the status of `{t}` is `{cell}`; {LIST_PATH}:{} states it as `{f}`, so the cell starts with `yes` and cites `{f}`",
                        st.line
                    )),
                    (Some(cell), None) if !cell.starts_with("no") => fail(format!(
                        "DESIGN.md: the status of `{t}` is `{cell}`; {LIST_PATH}:{} says it is open, so the cell starts with `no`",
                        st.line
                    )),
                    _ => {},
                }
                if let (Some(f), false) = (&short, witnesses.contains(t)) {
                    fail(format!(
                        "{LIST_PATH}:{}: `{t}` is stated as `{f}`, and no `witness` line names verified code that calls it. Verus proves \
                         a `requires` only where it is called, so hypotheses that contradict each other would prove anything; \
                         add `witness | {t} | <a function with no requires that calls {f}> | <the run it builds>`",
                        st.line
                    ));
                }
            },
            _ => fail(format!("{LIST_PATH}: `{t}` has more than one `statement` line")),
        }
        if !stated.contains(t) {
            fail(format!(
                "DESIGN.md's top-level theorem `{t}` has no hypotheses; add `theorem | {t} | <hypothesis> | <what covers it>`"
            ));
        }
    }
    errs
}

/// A backticked identifier path in a Markdown file: `name`, `Type::name`,
/// `module::name`, with an optional `()`.
fn cited(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut fenced = false;
    for (n, l) in text.lines().enumerate() {
        if l.trim_start().starts_with("```") {
            fenced = !fenced;
            continue;
        }
        if fenced {
            continue;
        }
        for (k, span) in l.split('`').enumerate() {
            let span = span.strip_suffix("()").unwrap_or(span);
            let ident = |s: &str| {
                s.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                    && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            };
            if k % 2 == 1 && span.split("::").all(ident) {
                out.push((n + 1, span.to_string()));
            }
        }
    }
    out
}

/// `segs` occur in `path` in order.
fn subsequence(segs: &[&str], path: &[&str]) -> bool {
    let mut it = path.iter();
    segs.iter().all(|s| it.any(|p| p == s))
}

/// Each lemma, theorem and function name that `file` (DESIGN.md or a
/// backlog item) cites exists.
///
/// * `lemma_*` and `theorem_*` (with any qualifiers): a function of that
///   name in a verified crate, outside tests.
/// * `Q::name` with a lower-case `name`: a function, field or module of
///   that name anywhere in the workspace.
///
/// A qualifier is a crate, module, impl type or trait on the item's path.
/// Names in upper case (types, variants, constants) and bare names other
/// than lemmas and theorems are not checked: they include std items,
/// keywords and variables, so the check would fail on correct prose.
pub fn citations(sources: &[Source], file: &str, text: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let mut seen = BTreeSet::new();
    for (n, span) in cited(text) {
        let segs: Vec<&str> = span.split("::").collect();
        let Some((name, quals)) = segs.split_last() else { continue };
        let lemma = name.starts_with("lemma_") || name.starts_with("theorem_");
        let lower = name.chars().next().is_some_and(|c| c.is_ascii_lowercase() || c == '_');
        if !(lemma || (!quals.is_empty() && lower)) || !seen.insert(span.clone()) {
            continue;
        }
        let found = sources.iter().any(|s| {
            s.scan.defs.iter().any(|d| {
                let kind_ok = if lemma {
                    s.verified && d.kind == "fn" && !d.test
                } else {
                    matches!(d.kind, "fn" | "field" | "mod")
                };
                if d.name != *name || !kind_ok {
                    return false;
                }
                let mut path: Vec<&str> = vec![s.krate.as_str()];
                path.extend(s.module.iter().map(String::as_str));
                path.extend(d.path.iter().map(String::as_str));
                path.extend(d.owner.as_deref());
                subsequence(quals, &path)
            })
        });
        if !found {
            let what = if lemma { "a lemma or theorem in a verified crate" } else { "a function, field or module" };
            errs.push(format!("citations: {file}:{n}: `{span}` is not {what}; fix the citation"));
        }
    }
    errs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scan::scan;

    fn source(rel: &str, krate: &str, verified: bool, src: &str) -> Source {
        let in_src = rel.split_once("/src/").map_or("", |(_, r)| r);
        let test = rel.contains("/tests/");
        Source {
            rel: rel.to_string(),
            krate: krate.to_string(),
            verified,
            module: module_of(in_src),
            scan: scan(src, verified, false, test).unwrap(),
            text: src.to_string(),
        }
    }

    /// A verified store, glue that calls it, and a test.
    fn sources() -> Vec<Source> {
        let lib = "mod codec; pub mod pool; pub use codec::*;";
        let codec = r#"verus! {
            pub fn decode(b: &[u8]) -> (r: u8) requires b@.len() > 0 ensures r == 0 { 0 }
        }"#;
        let pool = r#"verus! {
            pub struct Pool { frames: Vec<u8> }
            impl Pool {
                pub closed spec fn wf(&self) -> bool { true }
                pub fn new() -> (r: Pool) ensures r.wf() { Pool { frames: Vec::new() } }
                pub fn get(&mut self) requires old(self).wf() ensures final(self).wf() { }
                pub fn len(&self) -> (r: usize) requires self.wf() ensures r == 0 { proof { self.lemma_len(); } 0 }
                pub proof fn lemma_len(&self) requires self.wf() ensures true { }
            }
        }"#;
        let glue =
            "fn load(p: &mut Pool) {\n    p.get();\n    p.get();\n}\nfn size(p: &Pool) -> usize {\n    p.len()\n}\n\
                    fn fits(p: &Pool) -> bool {\n    true\n}\n\
                    fn take(p: &Pool) -> usize {\n    if !fits(p) {\n        return 0;\n    }\n    p.len()\n}\n";
        let test = "#[test]\nfn pool_works() {}\n";
        vec![
            source("crates/store/src/lib.rs", "clank_store", true, lib),
            source("crates/store/src/codec.rs", "clank_store", true, codec),
            source("crates/store/src/pool.rs", "clank_store", true, pool),
            source("crates/clank/src/pages.rs", "clank", false, glue),
            source("crates/clank/tests/pool.rs", "clank", false, test),
        ]
    }

    fn hit(path: &str, line: usize) -> Hit {
        Hit { path: path.to_string(), file: String::from("crates/clank/src/pages.rs"), line }
    }

    /// Clippy's report of the glue in [`sources`].
    fn clippy() -> Clippy {
        let unresolved = [SENTINEL, "clank_store::codec::decode"].map(String::from).into_iter().collect();
        let hits = vec![
            hit("clank_store::pool::Pool::get", 2),
            hit("clank_store::pool::Pool::get", 3),
            hit("clank_store::pool::Pool::len", 6),
            hit("clank_store::pool::Pool::len", 15),
        ];
        Clippy { hits, unresolved }
    }

    const DESIGN: &str = "## Top-level theorems\n\n1. **Durability.** Text.\n\n\
        | Theorem | Stated in Verus |\n|---|---|\n| 1. Durability | no: composed in prose |\n\n## Trust ledger\n";

    const LIST: &str = "# comment
requires | clank_store::pool::Pool::get | old(self).wf()
requires | clank_store::pool::Pool::len | self.wf()
call | crates/clank/src/pages.rs | load | clank_store::pool::Pool::get | invariant Pool::wf
call | crates/clank/src/pages.rs | load | clank_store::pool::Pool::get | invariant Pool::wf (twice)
call | crates/clank/src/pages.rs | size | clank_store::pool::Pool::len | invariant Pool::wf; test pool_works
call | crates/clank/src/pages.rs | take | clank_store::pool::Pool::len | check fits (take returns 0 first)
statement | Durability | open | the composition
theorem | Durability | the disk works | design Trust ledger (a comment); check fits before Pool::len in crates/clank/src/pages.rs take
";

    /// The theorem line of [`LIST`].
    const THEOREM: &str = "theorem | Durability | the disk works | design Trust ledger (a comment); \
        check fits before Pool::len in crates/clank/src/pages.rs take\n";

    #[test]
    fn glue_impls_of_verified_traits_are_listed() {
        let store = r#"verus! {
            pub trait Pages {
                fn store(&self) -> u8;
                fn load(&self, k: u8) -> (r: u8) ensures r == k;
                proof fn lemma(&self) ensures true;
            }
            pub trait Meter { fn charge(&self) -> bool; }
            impl Pages for Mem { fn store(&self) -> u8 { 0 } fn load(&self, k: u8) -> (r: u8) { k } proof fn lemma(&self) { } }
        }"#;
        let glue = "impl<T> clank_store::Pages for Cache<T> {\n}\nimpl Meter for Budget {}\nimpl Cache<u8> {}\n";
        let renamed = "use clank_store::Pages as P;\nfn f(x: u8) -> u64 { x as u64 }\n";
        let test = "impl Pages for Fake {}\n";
        let mut srcs = vec![
            source("crates/store/src/pages.rs", "clank_store", true, store),
            source("crates/clank/src/pages.rs", "clank", false, glue),
            source("crates/clank/tests/fake.rs", "clank", false, test),
        ];
        let (got, renames) = impl_obligations(&srcs);
        let key = (String::from("crates/clank/src/pages.rs"), String::from("Cache"), String::from("Pages::load"));
        assert_eq!(got.into_iter().collect::<Vec<_>>(), vec![(key, 1)]);
        assert!(renames.is_empty());
        srcs.push(source("crates/clank/src/other.rs", "clank", false, renamed));
        let (_, renames) = impl_obligations(&srcs);
        assert_eq!(renames.len(), 1, "{renames:?}");
        assert!(renames[0].starts_with("crates/clank/src/other.rs:1:"), "{renames:?}");

        let design = "## Top-level theorems\n\n## Trust ledger\n";
        let srcs = &srcs[..3];
        let line = "impl | crates/clank/src/pages.rs | Cache | Pages::load | design Trust ledger\n";
        assert!(check(srcs, &[], &clippy(), line, design).iter().all(|e| !e.contains("Pages")));
        let missing = check(srcs, &[], &clippy(), "", design);
        assert!(missing.iter().any(|e| e.contains("add `impl | crates/clank/src/pages.rs | Cache | Pages::load")));
        let stale = line.replace("Pages::load", "Pages::store");
        let errs = check(srcs, &[], &clippy(), &stale, design);
        assert!(errs.iter().any(|e| e.contains("remove the line")), "{errs:?}");
    }

    #[test]
    fn module_paths() {
        assert_eq!(module_of("lib.rs"), Vec::<String>::new());
        assert_eq!(module_of("leaf/mod.rs"), vec!["leaf"]);
        assert_eq!(module_of("leaf/codec.rs"), vec!["leaf", "codec"]);
    }

    #[test]
    fn callees_are_public_exec_functions_with_requires() {
        let c = callees(&sources());
        let got: Vec<(&str, Vec<&str>)> =
            c.iter().map(|c| (c.id.as_str(), c.paths.iter().map(String::as_str).collect())).collect();
        assert_eq!(
            got,
            vec![
                // A private module is named through its parent's re-export.
                ("clank_store::codec::decode", vec!["clank_store::codec::decode", "clank_store::decode"]),
                ("clank_store::pool::Pool::get", vec!["clank_store::pool::Pool::get"]),
                ("clank_store::pool::Pool::len", vec!["clank_store::pool::Pool::len"]),
            ]
        );
        assert_eq!(c[0].clause, "b@.len() > 0");
        assert!(clippy_config(&c).contains(&format!("path = \"{SENTINEL}\"")));
    }

    #[test]
    fn reads_clippy_messages() {
        let out = [
            r#"{"reason":"compiler-artifact"}"#,
            r#"{"reason":"compiler-message","message":{"message":"`clank_spec::x` does not refer to a reachable function","code":null,"spans":[]}}"#,
            r#"{"reason":"compiler-message","message":{"message":"use of a disallowed method `a::f`","code":{"code":"clippy::disallowed_methods"},"spans":[{"file_name":"x.rs","line_start":3,"is_primary":false},{"file_name":"crates/clank/src/pages.rs","line_start":7,"is_primary":true}]}}"#,
            r#"{"reason":"compiler-message","message":{"message":"this lint expectation is unfulfilled","code":{"code":"unfulfilled_lint_expectations"},"spans":[]}}"#,
            "not json",
        ]
        .join("\n");
        let c = parse_clippy(out.as_bytes());
        assert_eq!(c.hits, vec![Hit { path: "a::f".into(), file: "crates/clank/src/pages.rs".into(), line: 7 }]);
        assert_eq!(c.unresolved, ["clank_spec::x".to_string()].into_iter().collect());
    }

    #[test]
    fn finds_top_level_theorems() {
        let d = "## Top-level theorems\n1. **Durability.** a\n   2. **No.** b\n2. **Query results.** c\n## Other\n3. **Not one.** d\n";
        assert_eq!(theorems(d), vec!["Durability", "Query results"]);
    }

    #[test]
    fn a_matching_list_passes() {
        let s = sources();
        assert_eq!(check(&s, &callees(&s), &clippy(), LIST, DESIGN), Vec::<String>::new());
    }

    #[test]
    fn a_list_that_differs_from_the_code_fails() {
        let s = sources();
        let c = callees(&s);
        let errs = |list: &str| check(&s, &c, &clippy(), list, DESIGN);
        // A call the list misses.
        let short = LIST.replace(
            "call | crates/clank/src/pages.rs | load | clank_store::pool::Pool::get | invariant Pool::wf (twice)\n",
            "",
        );
        let e = errs(&short);
        assert_eq!(e.len(), 1, "{e:?}");
        assert!(e[0].contains("pages.rs:2,3: `load` calls `clank_store::pool::Pool::get` 2 time(s)"), "{e:?}");
        // A call the code does not make, a stale clause, a missing theorem.
        let long =
            format!("{LIST}call | crates/clank/src/pages.rs | size | clank_store::pool::Pool::get | check fits\n")
                .replace("| self.wf()", "| self.wf() && true")
                .replace(THEOREM, "")
                .replace("statement | Durability | open | the composition\n", "");
        let e = errs(&long);
        assert_eq!(e.len(), 4, "{e:?}");
        assert!(e[0].contains("the `requires` of `clank_store::pool::Pool::len` is now `self.wf()`"), "{e:?}");
        assert!(e[1].contains("lists `crates/clank/src/pages.rs | size | clank_store::pool::Pool::get` 1 time(s)"));
        assert!(e[2].contains("`Durability` has no `statement` line"), "{e:?}");
        assert!(e[3].contains("`Durability` has no hypotheses"), "{e:?}");
        // A callee clippy cannot name, and clippy output that is not read.
        let mut blind = clippy();
        blind.unresolved = ["clank_store::pool::Pool::len".to_string()].into_iter().collect();
        let e = check(&s, &c, &blind, LIST, DESIGN);
        assert_eq!(e.len(), 2, "{e:?}");
        assert!(e[0].contains(SENTINEL) && e[1].contains("clippy cannot name `clank_store::pool::Pool::len`"));
    }

    #[test]
    fn covers_must_name_what_exists() {
        let s = sources();
        let errs = |cover: &str| cover_errors(&s, DESIGN, cover, &Guard::Claim);
        let ok = "test pool_works; check fits before len in crates/clank/src/pages.rs take; \
                  ensures Pool::get (comment); ensures decode; invariant Pool::wf; design Trust ledger";
        assert_eq!(errs(ok), Vec::<String>::new());
        for bad in [
            "test load",
            "check nothing before len in crates/clank/src/pages.rs take",
            "ensures Pool::lemma_len",
            "invariant wf",
            "design Nowhere",
            "trust me",
        ] {
            assert_eq!(errs(bad).len(), 1, "{bad}");
        }
    }

    /// A `call` guard for the calls to `Pool::len` in `func` of the glue.
    fn len_in(func: &str, lines: Vec<usize>) -> Guard {
        let (file, callee) = (String::from("crates/clank/src/pages.rs"), String::from("clank_store::pool::Pool::len"));
        Guard::Call { file, func: func.to_string(), callee, lines }
    }

    #[test]
    fn a_check_must_run_before_the_call() {
        let s = sources();
        let errs = |cover: &str, g: &Guard| cover_errors(&s, DESIGN, cover, g);
        assert_eq!(errs("check fits", &len_in("take", vec![15])), Vec::<String>::new());
        // `size` calls `len` with no check before it.
        let e = errs("check fits", &len_in("size", vec![6]));
        assert!(e.len() == 1 && e[0].contains("pages.rs: `len` at line 6 can run before `fits` passes"), "{e:?}");
        // A line with no call of its own names one.
        let claim = |c: &str| errs(c, &Guard::Claim);
        assert!(claim("check fits before Pool::len in crates/clank/src/pages.rs take").is_empty());
        assert!(claim("check fits before len in crates/clank/src/pages.rs size")[0].contains("line 6 can run before"));
        assert!(claim("check fits")[0].contains("write `check NAME before CALLEE in FILE FUNCTION`"));
        assert!(claim("check fits before len in crates/clank/src/gone.rs take")[0].contains("is not a source file"));
        let named = errs("check fits before len in crates/clank/src/pages.rs take", &len_in("take", vec![15]));
        assert!(named[0].contains("on a `call` line, write `check NAME`"), "{named:?}");
        // An `impl` line has no call; a call in a macro has no place for one.
        assert!(errs("check fits", &Guard::Impl { body: true })[0].contains("no call for a check"));
        assert!(errs("check fits", &len_in("m!", vec![15]))[0].contains("in the macro `m!`"));
        // Through the list.
        let c = callees(&s);
        let bad = LIST.replace(
            "| size | clank_store::pool::Pool::len | invariant Pool::wf; test pool_works",
            "| size | clank_store::pool::Pool::len | check fits",
        );
        let e = check(&s, &c, &clippy(), &bad, DESIGN);
        assert!(
            e.len() == 1 && e[0].contains("hypotheses.txt:6: `check fits`: crates/clank/src/pages.rs: `len` at line 6"),
            "{e:?}"
        );
        // The check's return type says how it passes: `true`, or `Ok` or
        // `Some` of anything but a `bool`.
        assert!(errs("check load", &len_in("take", vec![15]))[0].contains("returns neither a `bool`"));
        let mut s = sources();
        s.push(source("crates/clank/src/more.rs", "clank", false, "fn fits() -> Result<(), E> {\n    Ok(())\n}\n"));
        let e = cover_errors(&s, DESIGN, "check fits", &len_in("take", vec![15]));
        assert!(e[0].contains("the functions named `fits` return different types"), "{e:?}");
        s.push(source("crates/clank/src/most.rs", "clank", false, "fn ok() -> Option<bool> {\n    None\n}\n"));
        assert!(cover_errors(&s, DESIGN, "check ok", &len_in("take", vec![15]))[0].contains("returns neither"));
    }

    #[test]
    fn grouped_tests_use_the_suite_and_cannot_disappear() {
        let mut s = sources();
        let concurrency = "crates/clank/tests/concurrency.rs";
        s.push(source(concurrency, "clank", false, "#[test] fn spawns() {}"));
        s.push(source(SUITE, "clank", false, "mod common;\nmod pool;"));
        check_suite(&s).unwrap();
        assert_eq!(test_target(&s, concurrency).unwrap().1.as_deref(), Some("concurrency"));
        assert_eq!(test_target(&s, "crates/clank/tests/pool.rs").unwrap().1.as_deref(), Some("integration"));
        s.push(source("crates/clank/tests/new.rs", "clank", false, "#[test] fn new() {}"));
        assert!(check_suite(&s).unwrap_err().contains("mod new;"));
        s.pop();
        s.push(source("crates/clank/tests/new/main.rs", "clank", false, "#[test] fn hidden() {}"));
        assert!(check_suite(&s).unwrap_err().contains("new/main.rs"));
    }

    #[test]
    fn a_test_must_run_and_be_one() {
        let mut s = sources();
        let more = "#[test]\n#[ignore]\nfn slow() {}\n#[test]\nfn twice() {}\nfn helper() {}\n";
        s.push(source("crates/clank/tests/more.rs", "clank", false, more));
        s.push(source("crates/clank/tests/other.rs", "clank", false, "#[test]\nfn twice() {}\n"));
        s.push(source("crates/clank/tests/common/mod.rs", "clank", false, "#[test]\nfn nested() {}\n"));
        let lib = "#[cfg(test)]\nmod tests {\n    #[test]\n    fn in_lib() {}\n}\n";
        s.push(source("crates/clank/src/lib.rs", "clank", false, lib));
        let errs = |cover: &str, g: &Guard| cover_errors(&s, DESIGN, cover, g);
        let call = len_in("size", vec![6]);
        for g in [&call, &Guard::Impl { body: true }, &Guard::Claim] {
            assert_eq!(errs("test pool_works; test in_lib", g), Vec::<String>::new());
            assert!(errs("test slow", g)[0].contains("`slow` is `#[ignore]`d"));
            assert!(errs("test helper", g)[0].contains("`helper` is not a `#[test]` function"));
        }
        // The coverage step runs the test of a `call` or `impl` line, so it
        // must name one test, in a target cargo can build.
        assert!(errs("test twice; test nested", &Guard::Claim).is_empty());
        for kind in ["theorem | Durability | reads", "lemma | read"] {
            for name in ["nested", "twice", "gone", "slow"] {
                let list = format!("{kind} | test {name}");
                assert!(!trust_sites(&s, &list).1.is_empty());
            }
            let (checks, errors) = trust_sites(&s, &format!("{kind} | test in_lib"));
            assert!(errors.is_empty());
            assert_eq!(checks.len(), 1);
            assert!(checks[0].sites.is_empty());
            assert_eq!(checks[0].test, "in_lib");
        }
        // The test of a capability (capabilities.rs) is a claim's test.
        assert_eq!(test_runs(&s, "pool_works"), None);
        assert_eq!(test_runs(&s, "twice"), None);
        assert!(test_runs(&s, "slow").is_some_and(|e| e.contains("`slow` is `#[ignore]`d")));
        assert!(test_runs(&s, "helper").is_some_and(|e| e.contains("`helper` is not a `#[test]` function")));
        let e = errs("test twice; test nested", &call);
        assert!(e.len() == 2 && e[0].contains("2 tests are named `twice`"), "{e:?}");
        assert!(e[1].contains("cannot run a test in crates/clank/tests/common/mod.rs"), "{e:?}");
        assert!(errs("test pool_works", &Guard::Impl { body: false })[0].contains("does not define the method"));
        assert_eq!(test_target(&s, "crates/clank/src/sql/query.rs"), Some((String::from("crates/clank"), None)));
        assert_eq!(test_target(&s, "crates/tool/src/util.rs"), None);
        assert_eq!(test_target(&s, "crates/clank/src/bin/x.rs"), None);
    }

    #[test]
    fn trust_markers_need_a_claim_and_an_executed_line() {
        let mut s = sources();
        let file = "crates/clank/src/driver.rs";
        let code = "fn read() {\n    fail(); // trust-site:read.eof\n}\n";
        s.push(source(file, "clank", false, code));
        let list = "theorem | Durability | complete reads | exercise pool_works at read.eof";
        let o = obligations(&s, &callees(&s), &clippy(), list).unwrap();
        assert_eq!(o[0].file, file);
        assert_eq!(o[0].sites, vec![(2, 2)]);
        for bad in [String::new(), list.replace("read.eof", "missing"), list.replace("pool_works", "gone")] {
            assert!(!trust_sites(&s, &bad).1.is_empty());
        }
        s.push(source("crates/clank/src/other.rs", "clank", false, code));
        assert!(trust_sites(&s, list).1.iter().any(|e| e.contains("duplicate")));
    }

    #[test]
    fn obligations_name_the_test_and_the_lines() {
        let s = sources();
        let c = callees(&s);
        let o = obligations(&s, &c, &clippy(), LIST).unwrap();
        let want = Obligation {
            at: 6,
            test: String::from("pool_works"),
            krate: String::from("crates/clank"),
            target: Some(String::from("pool")),
            file: String::from("crates/clank/src/pages.rs"),
            sites: vec![(6, 6)],
        };
        assert_eq!(o, vec![want]);
        let gone = LIST.replace("test pool_works", "test gone");
        assert!(obligations(&s, &c, &clippy(), &gone).unwrap_err()[0].contains("hypotheses.txt:6: `test gone`"));
        // The method of a glue `impl`: its lines.
        let store = "verus! { pub trait Pages { fn load(&self, k: u8) -> (r: u8) ensures r == k; } }";
        let glue = "struct Cache;\nimpl Pages for Cache {\n    fn load(&self, k: u8) -> u8 {\n        k\n    }\n}\n";
        let s = vec![
            source("crates/store/src/pages.rs", "clank_store", true, store),
            source("crates/clank/src/pages.rs", "clank", false, glue),
            source("crates/clank/tests/pool.rs", "clank", false, "#[test]\nfn pool_works() {}\n"),
        ];
        let line = "impl | crates/clank/src/pages.rs | Cache | Pages::load | test pool_works; design Trust ledger\n";
        let o = obligations(&s, &[], &Clippy::default(), line).unwrap();
        assert_eq!(o.iter().map(|o| (o.at, o.sites.clone())).collect::<Vec<_>>(), vec![(1, vec![(3, 5)])]);
    }

    #[test]
    fn counts_the_covers_no_rule_checks() {
        let count = |list: &str| unchecked(list).into_iter().collect::<Vec<_>>();
        let pair = |d: u64, t: u64| vec![(String::from(UNCHECKED[0]), d), (String::from(UNCHECKED[1]), t)];
        assert_eq!(count(LIST), pair(1, 0));
        let more = "lemma | x | design A; test t\ntheorem | T | h | test t; test u (why); ensures f\n\
                    call | f | g | h | test t; design B\nimpl | f | T | M::m | test t\n# design C\n";
        assert_eq!(count(more), pair(2, 3));
    }

    #[test]
    fn an_invariant_needs_a_closed_type() {
        let pool = r#"verus! {
            #[derive(Default)]
            pub struct Pool { pub frames: Vec<u8> }
            impl Pool {
                pub closed spec fn wf(&self) -> bool { true }
                pub fn new() -> (r: Self) ensures r.size() == 0 { }
                pub fn get(&mut self) ensures final(self).size() == 0 { }
                pub fn len(&self) -> (r: usize) ensures r == 0 { 0 }
            }
            pub fn take(p: &mut Pool, q: &Pool) ensures true { }
        }"#;
        let s = vec![source("crates/store/src/pool.rs", "clank_store", true, pool)];
        let e = invariant_errors(&s, "Pool", "wf");
        assert_eq!(e.len(), 5, "{e:?}");
        assert!(e[0].contains("derives `Default`"));
        assert!(e[1].contains("`Pool::frames`") && e[1].contains("is public"));
        assert!(e[2].contains("`Pool::new`") && e[2].contains("does not mention `.wf()`"));
        assert!(e[3].contains("`Pool::get`") && e[3].contains("`final(self).wf()`"));
        assert!(e[4].contains("`take`") && e[4].contains("`final(p).wf()`"));
        assert_eq!(invariant_errors(&s, "Pool", "inv").len(), 6);
        assert!(invariant_errors(&s, "Leaf", "wf")[0].contains("not a struct"));
        assert!(invariant_errors(&sources(), "Pool", "wf").is_empty());
    }

    /// Lemmas with a `requires`: one an exec function calls, one only a
    /// loose lemma calls, two that only call each other, and one a
    /// `statement` line names.
    fn lemma_sources() -> Vec<Source> {
        let lemmas = r#"verus! {
            pub fn run() ensures true { proof { lemma_used(1); } }
            pub proof fn lemma_used(x: u8) requires x > 0 ensures true { }
            pub proof fn lemma_top(x: u8) requires x > 1 ensures true { lemma_inner(x); lemma_top(x); }
            pub proof fn lemma_inner(x: u8) requires x > 1 ensures true { }
            pub proof fn lemma_ping(x: u8) requires x > 2 ensures true { lemma_pong(x); }
            pub proof fn lemma_pong(x: u8) requires x > 2 ensures true { lemma_ping(x); }
            pub proof fn theorem_main(x: u8) requires x > 3 ensures true { }
            spec fn helper(x: u8) -> bool recommends x > 0 { true }
        }"#;
        vec![source("crates/store/src/lemmas.rs", "clank_store", true, lemmas)]
    }

    /// [`lemma_sources`] with a witness of `theorem_main` and a function
    /// that does not call it.
    fn witness_sources() -> Vec<Source> {
        let w = r#"verus! {
            pub proof fn witness_main() { theorem_main(4); }
            pub proof fn witness_none() { lemma_used(1); }
        }"#;
        let mut s = lemma_sources();
        s.push(source("crates/store/src/witness.rs", "clank_store", true, w));
        s
    }

    #[test]
    fn finds_lemmas_no_verified_code_reaches() {
        let s = lemma_sources();
        let ids = |roots: &[&str]| -> Vec<String> {
            let roots = roots.iter().map(|r| r.to_string()).collect();
            unreached_lemmas(&s, &roots).into_iter().map(|l| l.id).collect()
        };
        let all =
            ["clank_store::lemmas::lemma_top", "clank_store::lemmas::lemma_ping", "clank_store::lemmas::lemma_pong"];
        assert_eq!(ids(&["theorem_main"]), all);
        let mut more = vec!["clank_store::lemmas::theorem_main"];
        more.splice(0..0, all);
        assert_eq!(ids(&[]), more);
        let l = &unreached_lemmas(&s, &BTreeSet::new())[0];
        assert_eq!((l.clause.as_str(), l.at.as_str()), ("x > 1", "crates/store/src/lemmas.rs:4"));
    }

    #[test]
    fn unreached_lemmas_and_statements_must_be_listed() {
        let s = witness_sources();
        let design = "## Top-level theorems\n\n1. **Durability.** a\n\n| T | S |\n|---|---|\n| 1. Durability | yes: `theorem_main` |\n\n## Trust ledger\n";
        let list = "requires | clank_store::lemmas::lemma_top | x > 1
lemma | clank_store::lemmas::lemma_top | design Trust ledger
requires | clank_store::lemmas::lemma_ping | x > 2
lemma | clank_store::lemmas::lemma_ping | design Trust ledger
requires | clank_store::lemmas::lemma_pong | x > 2
lemma | clank_store::lemmas::lemma_pong | design Trust ledger
statement | Durability | clank_store::lemmas::theorem_main | x > 3
witness | Durability | clank_store::witness::witness_main | x = 4
theorem | Durability | x is large | design Trust ledger
";
        let mut c = clippy();
        c.hits.clear();
        let errs = |list: &str, design: &str| check(&s, &[], &c, list, design);
        assert_eq!(errs(list, design), Vec::<String>::new());
        // An unlisted lemma, a lemma line for a reached lemma, a stale statement.
        let e = errs(&list.replace("lemma | clank_store::lemmas::lemma_ping | design Trust ledger\n", ""), design);
        assert!(e.len() == 1 && e[0].contains("add `lemma | clank_store::lemmas::lemma_ping"), "{e:?}");
        let e = errs(&format!("{list}lemma | clank_store::lemmas::lemma_used | design Trust ledger\n"), design);
        assert!(e.len() == 1 && e[0].contains("`clank_store::lemmas::lemma_used` is not a proof function"), "{e:?}");
        let e = errs(&list.replace("| x > 3", "| x > 4"), design);
        assert!(e.len() == 1 && e[0].contains("the `requires` of `clank_store::lemmas::theorem_main`"), "{e:?}");
        // The status table must agree with the statement.
        let e = errs(list, &design.replace("yes: `theorem_main`", "no: open"));
        assert!(e.len() == 1 && e[0].contains("starts with `yes` and cites `theorem_main`"), "{e:?}");
        let open = list.replace("clank_store::lemmas::theorem_main | x > 3", "open | the proof");
        let e = errs(&open, design);
        assert!(e.iter().any(|e| e.contains("says it is open, so the cell starts with `no`")), "{e:?}");
        assert!(e.iter().any(|e| e.contains("`Durability` is open; its witness comes with")), "{e:?}");
        // Without the witness, `theorem_main` is no longer a root, so it is
        // an unreached lemma too.
        let open = open.replace("witness | Durability | clank_store::witness::witness_main | x = 4\n", "");
        let e = check(&lemma_sources(), &[], &c, &open, design);
        assert!(e.iter().any(|e| e.contains("add `lemma | clank_store::lemmas::theorem_main")), "{e:?}");
    }

    #[test]
    fn a_stated_theorem_needs_a_witness() {
        let s = witness_sources();
        let design = "## Top-level theorems\n\n1. **Durability.** a\n\n| T | S |\n|---|---|\n| 1. Durability | yes: `theorem_main` |\n\n## Trust ledger\n";
        let base = "requires | clank_store::lemmas::lemma_top | x > 1
lemma | clank_store::lemmas::lemma_top | design Trust ledger
requires | clank_store::lemmas::lemma_ping | x > 2
lemma | clank_store::lemmas::lemma_ping | design Trust ledger
requires | clank_store::lemmas::lemma_pong | x > 2
lemma | clank_store::lemmas::lemma_pong | design Trust ledger
statement | Durability | clank_store::lemmas::theorem_main | x > 3
theorem | Durability | x is large | design Trust ledger
";
        let mut c = clippy();
        c.hits.clear();
        let errs = |w: &str| check(&s, &[], &c, &format!("{base}{w}"), design);
        let e = errs("");
        assert!(e.len() == 1 && e[0].contains("no `witness` line names verified code that calls it"), "{e:?}");
        assert_eq!(errs("witness | Durability | clank_store::witness::witness_main | x = 4\n"), Vec::<String>::new());
        // A witness with a `requires` is also a lemma that nothing reaches.
        let mut bad = witness_sources();
        let w = "verus! { pub proof fn witness_bad(x: u8) requires x > 3 { theorem_main(x); } }";
        bad.push(source("crates/store/src/bad.rs", "clank_store", true, w));
        let line = "witness | Durability | clank_store::bad::witness_bad | any x\n";
        let e = check(&bad, &[], &c, &format!("{base}{line}"), design);
        assert!(
            e.iter()
                .any(|e| e.contains("`clank_store::bad::witness_bad` (crates/store/src/bad.rs:1) has a `requires`")),
            "{e:?}"
        );
        let e = errs("witness | Durability | clank_store::witness::witness_none | nothing\n");
        assert!(e.len() == 1 && e[0].contains("does not call `theorem_main`"), "{e:?}");
        let e = errs("witness | Durability | clank_store::witness::witness_gone | nothing\n");
        assert!(e.len() == 1 && e[0].contains("is not a function of a verified crate"), "{e:?}");
        let two = "witness | Durability | clank_store::witness::witness_main | x = 4\n";
        let e = errs(&format!("{two}{two}"));
        assert!(e.len() == 1 && e[0].contains("more than one `witness` line"), "{e:?}");
    }

    #[test]
    fn the_readme_block_counts_hypotheses_by_cover() {
        let design = "## Top-level theorems\n\n1. **Durability.** a\n2. **Resources.** b\n## Trust ledger\n";
        let list = "statement | Durability | clank_store::lemmas::theorem_main | x > 3
statement | Resources | open | the bound
theorem | Durability | a | ensures f
theorem | Durability | b | invariant T::wf; test t
theorem | Durability | c | check g
theorem | Durability | d | check g; design X
theorem | Durability | e | test t
theorem | Durability | f | ensures f; exercise actual_path at caller.branch
theorem | Durability | g | ensures f; check g
theorem | Resources | f (open) | design X
";
        let b = readme_block(list, design);
        assert!(b.starts_with(README_BEGIN) && b.ends_with(README_END), "{b}");
        assert!(b.contains("| Durability | `theorem_main` | 1 | 2 | 4 | 0 |"), "{b}");
        assert!(b.contains("| Resources | not yet: the bound | 0 | 0 | 0 | 1 |"), "{b}");
        assert!(readme_errors(list, design, &format!("# R\n\n{b}\n\nmore\n")).is_empty());
        let stale = b.replace("| 1 | 2 |", "| 1 | 1 |");
        assert_eq!(readme_errors(list, design, &stale).len(), 1);
        assert_eq!(readme_errors(list, design, "no block").len(), 1);
    }

    #[test]
    fn checks_cited_lemmas_and_paths() {
        let s = sources();
        let d = "`Pool::lemma_len` `pool::Pool::get()` `clank_store::decode` `lemma_gone` `Pool::nothing` \
                 `Vec` `x` `a + b`\n```\n`lemma_in_code`\n```\n`Pool::frames`\n";
        let e = citations(&s, "DESIGN.md", d);
        assert_eq!(e.len(), 2, "{e:?}");
        assert!(e[0].contains("DESIGN.md:1: `lemma_gone` is not a lemma"));
        assert!(e[1].contains("DESIGN.md:1: `Pool::nothing` is not a function, field or module"));
    }
}
