//! `checks/capabilities.txt`: the basic capabilities of an in-process SQL
//! database, each with the `#[test]` that shows it or, marked `missing`,
//! the item in `backlog/` that adds it. The lint fails when a named test
//! does not exist or does not run, when a named item has no file, and when
//! the count of `missing` lines rises above `checks/missing.txt`
//! (`--bless` writes a lower count; a rise is a hand edit).
//!
//! A `missing` line may name rows: workloads that ClankDB cannot run
//! without the capability. The scoreboard (bench.rs) shows each as a row
//! marked unsupported, and checks that the ClickBench rows name exactly the
//! queries that `results.json` records as unsupported.
use crate::{backlog, hyp, Cx};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const LIST: &str = "capabilities.txt";
const COUNT: &str = "missing.txt";
/// The start of a row that names ClickBench queries: `ClickBench Q3, Q4`.
const CLICKBENCH: &str = "ClickBench ";
/// ClickBench's queries are Q1 to this.
const CLICKBENCH_QUERIES: u64 = 43;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Status {
    /// The `#[test]` function that shows the capability.
    Test(String),
    /// The item, `backlog/<slug>.md`, that adds it.
    Missing(String),
}

/// One line of `checks/capabilities.txt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Line {
    /// The line number.
    pub n: usize,
    /// The capability.
    pub name: String,
    pub status: Status,
    /// The workloads that ClankDB cannot run without the capability.
    pub rows: Vec<String>,
}

/// A test name: `name` or `Type::name`.
fn test_name_ok(t: &str) -> bool {
    t.split("::").all(|s| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
}

/// The lines of `text` (the file `checks/capabilities.txt`), and what is
/// wrong with its form.
pub fn parse(text: &str) -> (Vec<Line>, Vec<String>) {
    let mut lines = Vec::new();
    let mut errs = Vec::new();
    let mut names = BTreeSet::new();
    for (i, l) in text.lines().enumerate() {
        let n = i + 1;
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let at = format!("checks/{LIST}:{n}");
        let fields: Vec<&str> = l.split('|').map(str::trim).collect();
        let (name, status, rows) = match fields.as_slice() {
            [name, status] => (*name, *status, None),
            [name, status, rows] => (*name, *status, Some(*rows)),
            _ => {
                errs.push(format!(
                    "{at}: expected `capability | test NAME` or `capability | missing ITEM`, \
                     with `| ROW; ROW` after a `missing` line's item"
                ));
                continue;
            },
        };
        if name.is_empty() {
            errs.push(format!("{at}: the capability is empty"));
        } else if !names.insert(name) {
            errs.push(format!("{at}: `{name}` is listed twice"));
        }
        let status = match status.split_once(' ') {
            Some(("test", t)) if test_name_ok(t) => Status::Test(t.to_string()),
            Some(("missing", m)) if backlog::slug_ok(m) => Status::Missing(m.to_string()),
            _ => {
                errs.push(format!(
                    "{at}: `{status}` is neither `test NAME` (a test function) nor `missing ITEM` (a file name in `backlog/`)"
                ));
                continue;
            },
        };
        let rows: Vec<String> = rows.map(|r| r.split(';').map(|r| r.trim().to_string()).collect()).unwrap_or_default();
        if !rows.is_empty() && matches!(status, Status::Test(_)) {
            errs.push(format!("{at}: a `test` line names no unsupported rows; only a `missing` line does"));
        }
        for r in &rows {
            match clickbench(r) {
                _ if r.is_empty() => errs.push(format!("{at}: a row is empty")),
                Some(Err(e)) => errs.push(format!("{at}: {e}")),
                _ => {},
            }
        }
        lines.push(Line { n, name: name.to_string(), status, rows });
    }
    (lines, errs)
}

/// The ClickBench queries that `row` names, if it starts with `ClickBench `.
pub fn clickbench(row: &str) -> Option<Result<Vec<u64>, String>> {
    let list = row.strip_prefix(CLICKBENCH)?;
    let mut qs = Vec::new();
    for q in list.split(", ") {
        match q.strip_prefix('Q').filter(|n| n.chars().all(|c| c.is_ascii_digit())).and_then(|n| n.parse().ok()) {
            Some(n) if (1..=CLICKBENCH_QUERIES).contains(&n) && !qs.contains(&n) => qs.push(n),
            _ => {
                return Some(Err(format!(
                    "`{row}`: `{q}` is not one of the ClickBench queries Q1 to Q{CLICKBENCH_QUERIES}, \
                     named once and separated by `, `"
                )));
            },
        }
    }
    Some(Ok(qs))
}

/// What the lines claim and the workspace does not hold: a named test that
/// does not run (`test_runs` says why; `None` when it runs), or a named
/// item with no file in `backlog/` (`items`).
pub fn check(lines: &[Line], test_runs: impl Fn(&str) -> Option<String>, items: &BTreeSet<String>) -> Vec<String> {
    let mut errs = Vec::new();
    for l in lines {
        let at = format!("checks/{LIST}:{}", l.n);
        match &l.status {
            Status::Test(t) => {
                if let Some(e) = test_runs(t) {
                    errs.push(format!("{at}: {e}"));
                }
            },
            Status::Missing(m) if !items.contains(m) => {
                errs.push(format!("{at}: `missing {m}` names no item: there is no file `backlog/{m}.md`"));
            },
            Status::Missing(_) => {},
        }
    }
    errs
}

/// The count of `missing` lines.
pub fn missing(lines: &[Line]) -> u64 {
    lines.iter().filter(|l| matches!(l.status, Status::Missing(_))).map(|_| 1).sum()
}

/// `checks/capabilities.txt`, parsed, and what is wrong with its form.
pub fn read(root: &Path) -> (Vec<Line>, Vec<String>) {
    match std::fs::read_to_string(root.join("checks").join(LIST)) {
        Ok(text) => parse(&text),
        Err(e) => (Vec::new(), vec![format!("checks/{LIST}: {e}")]),
    }
}

/// The lint rule, with the workspace's sources (for the tests).
pub fn lint(cx: &mut Cx, sources: &[hyp::Source], bless: bool) {
    eprintln!("xtask: capabilities");
    let (lines, mut errs) = read(&cx.root);
    let items: BTreeSet<String> = cx.backlog_files().into_iter().map(|(slug, _)| slug).collect();
    errs.extend(check(&lines, |t| hyp::test_runs(sources, t), &items));
    for e in errs {
        cx.fail(e);
    }
    ratchet(cx, missing(&lines), bless);
}

/// `checks/missing.txt`: the count of `missing` lines may only go down.
fn ratchet(cx: &mut Cx, missing: u64, bless: bool) {
    let header = "# The count of `missing` lines in checks/capabilities.txt. It may only go down:\n\
                  # `cargo xtask lint --bless` writes a lower count, and a rise is a hand edit.\n";
    let have = BTreeMap::from([("missing".to_string(), missing)]);
    cx.ratchet_list(COUNT, header, &have, bless, |_, w, n| {
        format!(
            "the `missing` lines of checks/{LIST} went up from {w} to {n}; a capability that is missing \
             raises this count by hand, in a reviewed commit"
        )
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST_TEXT: &str = "# A comment.\n\
                             \n\
                             crash safety | test crash_recovery\n\
                             indexes | missing keys | TPC-C lookup; ClickBench Q3, Q40\n\
                             joins | missing joins\n";

    #[test]
    fn parses_the_three_forms() {
        let (lines, errs) = parse(LIST_TEXT);
        assert!(errs.is_empty(), "{errs:?}");
        assert_eq!(
            lines,
            vec![
                Line { n: 3, name: "crash safety".into(), status: Status::Test("crash_recovery".into()), rows: vec![] },
                Line {
                    n: 4,
                    name: "indexes".into(),
                    status: Status::Missing("keys".into()),
                    rows: vec!["TPC-C lookup".into(), "ClickBench Q3, Q40".into()],
                },
                Line { n: 5, name: "joins".into(), status: Status::Missing("joins".into()), rows: vec![] },
            ]
        );
        assert_eq!(missing(&lines), 2);
        assert_eq!(clickbench("ClickBench Q3, Q40"), Some(Ok(vec![3, 40])));
        assert_eq!(clickbench("TPC-C lookup"), None);
    }

    #[test]
    fn rejects_bad_lines() {
        let text = "only a name\n\
                    a | test\n\
                    b | tested foo\n\
                    c | missing Not_A_Slug\n\
                    d | test foo bar\n\
                    e | test foo | a row\n\
                    f | missing x | ClickBench Q0\n\
                    g | missing x | ClickBench Q44\n\
                    h | missing x | ClickBench Q3,Q4\n\
                    i | missing x | ClickBench Q3, Q3\n\
                    j | missing x | a;;b\n\
                    j | missing x\n\
                    | missing x\n\
                    k | missing x | a | b\n";
        let (lines, errs) = parse(text);
        let want = [
            ":1: expected",
            ":2: `test` is neither",
            ":3: `tested foo` is neither",
            ":4: `missing Not_A_Slug` is neither",
            ":5: `test foo bar` is neither",
            ":6: a `test` line names no unsupported rows",
            ":7: `ClickBench Q0`: `Q0` is not one of",
            ":8: `ClickBench Q44`: `Q44` is not one of",
            ":9: `ClickBench Q3,Q4`: `Q3,Q4` is not one of",
            ":10: `ClickBench Q3, Q3`: `Q3` is not one of",
            ":11: a row is empty",
            ":12: `j` is listed twice",
            ":13: the capability is empty",
            ":14: expected",
        ];
        assert_eq!(errs.len(), want.len(), "{errs:#?}");
        for (e, w) in errs.iter().zip(want) {
            assert!(e.starts_with("checks/capabilities.txt") && e.contains(w), "{e} lacks {w}");
        }
        // The lines with a good status are kept, to be checked further.
        assert_eq!(lines.len(), 8);
    }

    #[test]
    fn fails_on_a_test_that_does_not_run_and_an_item_with_no_file() {
        let (lines, errs) = parse(LIST_TEXT);
        assert!(errs.is_empty(), "{errs:?}");
        let items: BTreeSet<String> = ["keys".to_string()].into();
        let runs = |t: &str| (t != "crash_recovery").then(|| "does not run".to_string());
        assert_eq!(
            check(&lines, runs, &items),
            vec!["checks/capabilities.txt:5: `missing joins` names no item: there is no file `backlog/joins.md`"]
        );
        let none = |_: &str| Some("`crash_recovery` is not a `#[test]` function".to_string());
        let items: BTreeSet<String> = ["keys".to_string(), "joins".to_string()].into();
        assert_eq!(
            check(&lines, none, &items),
            vec!["checks/capabilities.txt:3: `crash_recovery` is not a `#[test]` function"]
        );
    }

    #[test]
    fn the_missing_count_only_goes_down() {
        let root = std::env::temp_dir().join(format!("clank-xtask-capabilities-{}", std::process::id()));
        let checks = root.join("checks");
        std::fs::create_dir_all(&checks).unwrap();
        let file = checks.join(COUNT);
        let run = |missing: u64, bless: bool| {
            let mut cx = Cx { root: root.clone(), errors: Vec::new() };
            ratchet(&mut cx, missing, bless);
            cx.errors
        };
        std::fs::write(&file, "# Header.\nmissing | 3\n").unwrap();
        assert_eq!(run(3, false), Vec::<String>::new());
        assert_eq!(run(3, true), Vec::<String>::new());
        let up = run(4, true);
        assert!(up.len() == 1 && up[0].contains("went up from 3 to 4"), "{up:?}");
        let down = run(2, false);
        assert!(down.len() == 1 && down[0].contains("went down"), "{down:?}");
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "# Header.\nmissing | 3\n");
        assert_eq!(run(2, true), Vec::<String>::new());
        let blessed = std::fs::read_to_string(&file).unwrap();
        assert!(blessed.starts_with("# The count of `missing` lines") && blessed.ends_with("\nmissing | 2\n"));
        assert_eq!(run(2, false), Vec::<String>::new());
        std::fs::remove_dir_all(&root).unwrap();
    }
}
