//! The counters column of `checks/waits.txt`.
//!
//! Every blocking call in the database has a failure exit: what ends the
//! wait when the database fails or a lane dies. The last column of each line
//! of `checks/waits.txt` names the simulator counters (`clank::sim`) that
//! the failure exit counts. The simulation test asserts that each counter in
//! its `MUST_REACH` list is above zero in the default seeds. So this rule
//! makes each failure exit one that the test reaches. It fails when:
//!
//! * a line names no counter, or a counter that does not start with `wait.`;
//! * a counter is not a string literal in the line's file (stale);
//! * a counter is not in `MUST_REACH` (not asserted);
//! * a `wait.` entry of `MUST_REACH` is named by no line (stale);
//! * two lines, or one line twice, name the same counter.
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::collections::{BTreeMap, BTreeSet};

/// The simulation test, which holds `MUST_REACH`.
pub const TEST: &str = "crates/clank/tests/sim.rs";
/// The prefix of a wait's counter.
const PREFIX: &str = "wait.";

/// One line of `checks/waits.txt`.
pub struct Line {
    /// Its line number in the list.
    pub n: usize,
    pub file: String,
    pub counters: Vec<String>,
}

/// The entries of `const MUST_REACH: &[&str] = &[..];` in `src`.
pub fn must_reach(src: &str) -> Result<Vec<String>, String> {
    let ts: TokenStream = src.parse().map_err(|e| format!("{TEST}: does not tokenize: {e:?}"))?;
    let mut it = ts.into_iter();
    while let Some(t) = it.next() {
        if !matches!(&t, TokenTree::Ident(i) if i == "MUST_REACH") {
            continue;
        }
        // Skip the type (`&[&str]`, a bracket group too) up to `=`.
        for t in it.by_ref() {
            if matches!(&t, TokenTree::Punct(p) if p.as_char() == '=') {
                break;
            }
        }
        for t in it.by_ref() {
            match t {
                TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket => return strings(g.stream()),
                TokenTree::Punct(p) if p.as_char() == '&' => {},
                _ => break,
            }
        }
        return Err(format!("{TEST}: MUST_REACH is not `&[\"..\", ..]`"));
    }
    Err(format!("{TEST}: no `const MUST_REACH: &[&str]`"))
}

/// The string literals of a list, without quotes.
fn strings(ts: TokenStream) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for t in ts {
        match t {
            TokenTree::Literal(l) => match unquote(&l.to_string()) {
                Some(s) => out.push(s),
                None => return Err(format!("{TEST}: MUST_REACH entry {l} is not a plain string")),
            },
            TokenTree::Punct(p) if p.as_char() == ',' => {},
            other => return Err(format!("{TEST}: MUST_REACH has `{other}`, not a string")),
        }
    }
    Ok(out)
}

/// The text of a plain string literal (no escapes, not raw).
fn unquote(lit: &str) -> Option<String> {
    let s = lit.strip_prefix('"')?.strip_suffix('"')?;
    (!s.contains(['"', '\\'])).then(|| s.to_string())
}

/// Every plain string literal in `src`, comments excluded.
fn literals(src: &str) -> BTreeSet<String> {
    fn walk(ts: TokenStream, out: &mut BTreeSet<String>) {
        for t in ts {
            match t {
                TokenTree::Group(g) => walk(g.stream(), out),
                TokenTree::Literal(l) => {
                    out.extend(unquote(&l.to_string()));
                },
                _ => {},
            }
        }
    }
    let mut out = BTreeSet::new();
    if let Ok(ts) = src.parse::<TokenStream>() {
        walk(ts, &mut out);
    }
    out
}

/// Check the counters of `lines` against the sources of their files
/// (`sources`, by path) and the test's `MUST_REACH` (`must`). Returns one
/// message per problem.
pub fn check(lines: &[Line], sources: &BTreeMap<String, String>, must: &[String]) -> Vec<String> {
    let mut errs = Vec::new();
    let must: BTreeSet<&str> = must.iter().map(String::as_str).collect();
    let mut lits: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut named: BTreeMap<&str, usize> = BTreeMap::new();
    for l in lines {
        let at = format!("checks/waits.txt:{}", l.n);
        if l.counters.is_empty() {
            errs.push(format!("{at}: names no counter; name the `{PREFIX}*` counter its failure exit counts"));
        }
        let file_lits =
            lits.entry(&l.file).or_insert_with(|| sources.get(&l.file).map_or_else(BTreeSet::new, |s| literals(s)));
        for c in &l.counters {
            if !c.starts_with(PREFIX) {
                errs.push(format!("{at}: counter `{c}` does not start with `{PREFIX}`"));
            }
            if !file_lits.contains(c) {
                errs.push(format!("{at}: counter `{c}` is not counted in {} (stale)", l.file));
            }
            if !must.contains(c.as_str()) {
                errs.push(format!("{at}: counter `{c}` is not in MUST_REACH in {TEST}, so no test asserts it"));
            }
            if let Some(first) = named.insert(c, l.n) {
                errs.push(format!("{at}: counter `{c}` is also named at line {first}"));
            }
        }
    }
    for m in must.iter().filter(|m| m.starts_with(PREFIX)) {
        if !named.contains_key(m) {
            errs.push(format!("{TEST}: MUST_REACH has `{m}`, which no line of checks/waits.txt names (stale)"));
        }
    }
    errs
}

#[cfg(test)]
mod tests {
    use super::*;

    fn line(n: usize, counters: &[&str]) -> Line {
        Line { n, file: "a.rs".into(), counters: counters.iter().map(|c| c.to_string()).collect() }
    }

    fn sources(src: &str) -> BTreeMap<String, String> {
        BTreeMap::from([("a.rs".to_string(), src.to_string())])
    }

    fn strs(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn parses_must_reach() {
        let src = r#"
            // const MUST_REACH: &[&str] = &["commented"];
            const OTHER: &[&str] = &["x"];
            const MUST_REACH: &[&str] = &[
                "wait.a", // a comment
                "b",
            ];
        "#;
        assert_eq!(must_reach(src).unwrap(), strs(&["wait.a", "b"]));
        assert!(must_reach("const X: u8 = 0;").is_err());
        assert!(must_reach("const MUST_REACH: &[&str] = &[\"a\", 1];").is_err());
        assert!(must_reach("const MUST_REACH: &[&str] = A;").is_err());
    }

    #[test]
    fn accepts_counted_and_asserted_counters() {
        let src = r#"fn f() { count("wait.a"); count("wait.b"); }"#;
        let lines = [line(1, &["wait.a"]), line(2, &["wait.b"])];
        assert_eq!(check(&lines, &sources(src), &strs(&["wait.a", "wait.b", "other"])), Vec::<String>::new());
    }

    #[test]
    fn rejects_missing_and_stale_entries() {
        // In a comment only: not counted.
        let src = r#"fn f() { count("wait.a"); /* "wait.c" */ count("x.d"); }"#;
        let lines = [line(1, &[]), line(2, &["wait.a", "wait.c"]), line(3, &["x.d", "wait.a"])];
        let errs = check(&lines, &sources(src), &strs(&["wait.a", "wait.c", "wait.gone"]));
        let want = [
            "checks/waits.txt:1: names no counter",
            "checks/waits.txt:2: counter `wait.c` is not counted in a.rs",
            "checks/waits.txt:3: counter `x.d` does not start with `wait.`",
            "checks/waits.txt:3: counter `x.d` is not in MUST_REACH",
            "checks/waits.txt:3: counter `wait.a` is also named at line 2",
            "MUST_REACH has `wait.gone`, which no line",
        ];
        assert_eq!(errs.len(), want.len(), "{errs:#?}");
        for (e, w) in errs.iter().zip(want) {
            assert!(e.contains(w), "{e:?} does not contain {w:?}");
        }
    }
}
