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
use crate::scan::{Def, FileScan};
use std::collections::{BTreeMap, BTreeSet};

/// A configured path that must be reported as unresolvable.
pub const SENTINEL: &str = "clank_spec::xtask_sentinel_not_a_function";
/// The list.
const LIST: &str = "checks/hypotheses.txt";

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

/// What a cover names; each must exist.
///
/// * `test NAME`: a test function;
/// * `check NAME`: a function that checks the precondition at run time;
/// * `ensures NAME`: a verified function whose `ensures` gives the
///   argument the property;
/// * `invariant TYPE::PRED`: `PRED` holds of every `TYPE` the glue holds
///   ([`invariant_errors`]);
/// * `design HEADING`: a DESIGN.md section that argues it.
///
/// Items are separated by `;`, and each may end with a comment in
/// parentheses.
fn cover_errors(sources: &[Source], design: &str, cover: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let fns = || sources.iter().flat_map(|s| s.scan.defs.iter().map(move |d| (s, d))).filter(|(_, d)| d.kind == "fn");
    for item in cover.split(';').map(str::trim) {
        let item = item.split_once(" (").map_or(item, |(a, _)| a).trim();
        let (kind, target) = item.split_once(' ').unwrap_or((item, ""));
        let target = target.trim();
        let (owner, name) = match target.rsplit_once("::") {
            Some((o, n)) => (Some(o), n),
            None => (None, target),
        };
        let owned = |d: &Def| d.name == name && owner.is_none_or(|o| d.owner.as_deref() == Some(o));
        let ok = match kind {
            "test" => fns().any(|(s, d)| owned(d) && (d.test || s.rel.contains("/tests/"))),
            "check" => fns().any(|(_, d)| owned(d) && !d.test),
            "ensures" => fns().any(|(s, d)| owned(d) && s.verified && !d.ghost && d.ensures),
            "invariant" => {
                let bad = owner.map(|o| invariant_errors(sources, o, name));
                errs.extend(bad.iter().flatten().map(|e| format!("`{item}`: {e}")));
                bad.is_some_and(|b| b.is_empty())
            },
            "design" => design.lines().any(|l| l.starts_with('#') && l.trim_start_matches('#').trim() == target),
            _ => {
                errs.push(format!(
                    "`{item}`: a cover is `test`, `check`, `ensures`, `invariant` or `design`, then a name"
                ));
                continue;
            },
        };
        if !ok && kind != "invariant" {
            let what = match kind {
                "test" => "a test function",
                "check" => "a function",
                "ensures" => "a verified exec function with an `ensures`",
                _ => "a DESIGN.md heading",
            };
            errs.push(format!("`{item}`: `{target}` is not {what}"));
        }
    }
    errs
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
    let mut errs = Vec::new();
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

    let mut listed: BTreeMap<(String, String, String), Vec<usize>> = BTreeMap::new();
    let mut requires: BTreeMap<String, usize> = BTreeMap::new();
    let mut stated: BTreeSet<String> = BTreeSet::new();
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
        let (cover, f) = match kind.as_str() {
            "requires" => {
                let f = fields(line, 3);
                let [_, callee, text] = f.as_slice() else {
                    fail(format!("{LIST}:{n}: expected `requires | callee | clause`"));
                    continue;
                };
                if requires.insert(callee.clone(), n).is_some() {
                    fail(format!("{LIST}:{n}: `{callee}` is listed twice"));
                }
                match clause.get(callee.as_str()) {
                    Some(_) if !called.contains(callee.as_str()) => {
                        fail(format!("{LIST}:{n}: the glue no longer calls `{callee}`; remove the line"));
                    },
                    Some(code) if squash(code) != squash(text) => fail(format!(
                        "{LIST}:{n}: the `requires` of `{callee}` is now `{code}`; check each of its `call` lines, then update the line"
                    )),
                    Some(_) => {},
                    None => fail(format!(
                        "{LIST}:{n}: `{callee}` is not a public exec function with a `requires` in a verified crate"
                    )),
                }
                continue;
            },
            "call" => {
                let f = fields(line, 5);
                let [_, file, func, callee, cover] = f.as_slice() else {
                    fail(format!("{LIST}:{n}: expected `call | file | function | callee | covered by`"));
                    continue;
                };
                listed.entry((file.clone(), func.clone(), callee.clone())).or_default().push(n);
                (cover.clone(), f.clone())
            },
            "impl" => {
                let f = fields(line, 5);
                let [_, file, ty, method, cover] = f.as_slice() else {
                    fail(format!("{LIST}:{n}: expected `impl | file | type | Trait::method | covered by`"));
                    continue;
                };
                let key = (file.clone(), ty.clone(), method.clone());
                if !impls.contains_key(&key) {
                    fail(format!(
                        "{LIST}:{n}: the glue has no `impl` of `{method}` for `{ty}` in {file} with an `ensures` to meet; remove the line"
                    ));
                }
                if !impls_listed.insert(key) {
                    fail(format!("{LIST}:{n}: listed twice"));
                }
                (cover.clone(), f.clone())
            },
            "theorem" => {
                let f = fields(line, 4);
                let [_, name, _, cover] = f.as_slice() else {
                    fail(format!("{LIST}:{n}: expected `theorem | name | hypothesis | covered by`"));
                    continue;
                };
                if !theorems.contains(name) {
                    fail(format!("{LIST}:{n}: `{name}` is not a top-level theorem in DESIGN.md ({theorems:?})"));
                }
                stated.insert(name.clone());
                (cover.clone(), f.clone())
            },
            _ => {
                fail(format!("{LIST}:{n}: a line starts with `requires`, `call`, `impl` or `theorem`"));
                continue;
            },
        };
        if cover.is_empty() || f.iter().any(String::is_empty) {
            fail(format!("{LIST}:{n}: a field is empty"));
        }
        for e in cover_errors(sources, design, &cover) {
            fail(format!("{LIST}:{n}: {e}"));
        }
    }
    for ((file, func, callee), lines) in &found {
        let have = listed.get(&(file.clone(), func.clone(), callee.clone())).map_or(0, Vec::len);
        if lines.len() > have {
            let at: Vec<String> = lines.iter().map(usize::to_string).collect();
            fail(format!(
                "{file}:{}: `{func}` calls `{callee}` {} time(s), {LIST} lists {have}; Verus does not check its `requires` here, \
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
                "{LIST}:{}: lists `{file} | {func} | {callee}` {} time(s), the code has {have}; update the list",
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
    for t in &theorems {
        if !stated.contains(t) {
            fail(format!(
                "DESIGN.md's top-level theorem `{t}` has no hypotheses; add `theorem | {t} | <hypothesis> | <what covers it>`"
            ));
        }
    }
    errs
}

/// A backticked identifier path in DESIGN.md: `name`, `Type::name`,
/// `module::name`, with an optional `()`.
fn cited(design: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut fenced = false;
    for (n, l) in design.lines().enumerate() {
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

/// Each lemma, theorem and function name DESIGN.md cites exists.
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
pub fn citations(sources: &[Source], design: &str) -> Vec<String> {
    let mut errs = Vec::new();
    let mut seen = BTreeSet::new();
    for (n, span) in cited(design) {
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
            errs.push(format!("citations: DESIGN.md:{n}: `{span}` is not {what}; fix the citation"));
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
                pub fn len(&self) -> (r: usize) requires self.wf() ensures r == 0 { 0 }
                pub proof fn lemma_len(&self) requires self.wf() ensures true { }
            }
        }"#;
        let glue =
            "fn load(p: &mut Pool) {\n    p.get();\n    p.get();\n}\nfn size(p: &Pool) -> usize {\n    p.len()\n}\n";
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
        ];
        Clippy { hits, unresolved }
    }

    const DESIGN: &str = "## Top-level theorems\n\n1. **Durability.** Text.\n\n## Trust ledger\n";

    const LIST: &str = "# comment
requires | clank_store::pool::Pool::get | old(self).wf()
requires | clank_store::pool::Pool::len | self.wf()
call | crates/clank/src/pages.rs | load | clank_store::pool::Pool::get | invariant Pool::wf
call | crates/clank/src/pages.rs | load | clank_store::pool::Pool::get | invariant Pool::wf (twice)
call | crates/clank/src/pages.rs | size | clank_store::pool::Pool::len | invariant Pool::wf; test pool_works
theorem | Durability | the disk works | design Trust ledger (a comment); check load
";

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
            format!("{LIST}call | crates/clank/src/pages.rs | size | clank_store::pool::Pool::get | check load\n")
                .replace("| self.wf()", "| self.wf() && true")
                .replace("theorem | Durability | the disk works | design Trust ledger (a comment); check load\n", "");
        let e = errs(&long);
        assert_eq!(e.len(), 3, "{e:?}");
        assert!(e[0].contains("the `requires` of `clank_store::pool::Pool::len` is now `self.wf()`"), "{e:?}");
        assert!(e[1].contains("lists `crates/clank/src/pages.rs | size | clank_store::pool::Pool::get` 1 time(s)"));
        assert!(e[2].contains("`Durability` has no hypotheses"), "{e:?}");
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
        let errs = |cover: &str| cover_errors(&s, DESIGN, cover);
        let ok = "test pool_works; check load; ensures Pool::get (comment); ensures decode; invariant Pool::wf; design Trust ledger";
        assert_eq!(errs(ok), Vec::<String>::new());
        for bad in ["test load", "check nothing", "ensures Pool::lemma_len", "design Nowhere", "trust me"] {
            assert_eq!(errs(bad).len(), 1, "{bad}");
        }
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

    #[test]
    fn checks_cited_lemmas_and_paths() {
        let s = sources();
        let d = "`Pool::lemma_len` `pool::Pool::get()` `clank_store::decode` `lemma_gone` `Pool::nothing` \
                 `Vec` `x` `a + b`\n```\n`lemma_in_code`\n```\n`Pool::frames`\n";
        let e = citations(&s, d);
        assert_eq!(e.len(), 2, "{e:?}");
        assert!(e[0].contains("DESIGN.md:1: `lemma_gone` is not a lemma"));
        assert!(e[1].contains("DESIGN.md:1: `Pool::nothing` is not a function, field or module"));
    }
}
