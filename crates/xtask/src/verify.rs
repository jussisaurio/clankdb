//! `cargo xtask verify`: Verus on each crate in `checks/verified.txt`, in
//! the gate image (`gate.rs`), with
//! `cargo verus verify -p ... -- -V spinoff-all --output-json --time-expanded`.
//! A crate passes when its report says success with no errors and its
//! verified count equals its line.
//!
//! Why the image. Z3 measures its work in resource units, and Verus stops
//! a function's proof at a limit (`--rlimit 10`, 30M units, by default).
//! One Z3 binary counts the same for the same input on every machine, but
//! Z3 builds for other architectures count differently: proofs here counted
//! up to four times as much on x86-64 as on arm64, and failed there. So the
//! run that decides is the one in the image, on linux/arm64 everywhere
//! (macOS on arm64 counts the same as it, which keeps `cargo verus verify`
//! in a crate directory a faithful preview).
//!
//! Why `spinoff-all`. Without it, the functions of a module share one Z3
//! process, and a function's count depends on what that process did
//! before: an edit to one proof's body moved later proofs' counts in the
//! module by up to 98%. With it, each function has a process of its own,
//! and its count depends only on its module's definitions and its own
//! body. A new definition in a module still moves every count in it (it
//! changes what Verus gives Z3; one rose 2.2x).
//!
//! The reports give each function's count. The xtask prints the heaviest
//! functions of each crate as a share of the default limit and writes all
//! of them to `target/verify/rlimit.txt`. Report elapsed time separately
//! when Verus supplies it. No time measurement is a pass criterion.
use crate::{gate, Cx};
use serde_json::Value;

/// The default limit in Z3 resource units: Verus's `--rlimit 10` times its
/// 3,000,000 units per step.
const LIMIT: u64 = 30_000_000;
/// How many of each crate's heaviest functions the run prints.
const SHOW: usize = 3;

/// What one crate's report says.
#[derive(Debug, PartialEq)]
pub struct Report {
    pub success: bool,
    pub verified: u64,
    pub errors: u64,
    pub timing: Option<String>,
    /// `(rlimit count, function)`, heaviest first.
    pub functions: Vec<(u64, String)>,
}

/// The JSON reports in Verus's standard output (one per crate it verified,
/// dependencies first), skipping anything else.
fn reports(stdout: &str) -> Vec<Value> {
    let mut out = Vec::new();
    let mut rest = stdout;
    while let Some(i) = rest.find('{') {
        rest = rest.get(i..).unwrap_or_default();
        let mut it = serde_json::Deserializer::from_str(rest).into_iter::<Value>();
        match it.next() {
            Some(Ok(v)) => {
                if v.get("verification-results").is_some() {
                    out.push(v);
                }
                rest = rest.get(it.byte_offset()..).unwrap_or_default();
            },
            _ => rest = rest.get(1..).unwrap_or_default(),
        }
    }
    out
}

/// Identify a crate by its own functions. Verus names implementations of
/// local traits on standard library types under the receiver's crate
/// (for example `alloc::vec::Vec::as_values`). These are neutral evidence.
/// Require a positive local match and reject any unrelated crate.
fn parse(reports: &[Value], krate: &str) -> Result<Report, String> {
    let prefix = format!("{}::", krate.replace('-', "_"));
    let mut matched = None;
    for r in reports {
        let functions: Option<Vec<(u64, String)>> = r
            .pointer("/times-ms/smt/smt-run-module-times")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|m| m.get("function-breakdown")?.as_array())
            .flatten()
            .map(|f| Some((f.get("rlimit")?.as_u64()?, f.get("function")?.as_str()?.to_string())))
            .collect();
        let Some(mut functions) = functions else { continue };
        if !functions.iter().any(|(_, f)| f.starts_with(&prefix))
            || functions.iter().any(|(_, f)| {
                !f.starts_with(&prefix) && !matches!(f.split_once("::"), Some(("alloc" | "core" | "std", _)))
            })
        {
            continue;
        }
        functions.sort_by(|a, b| b.cmp(a));
        let res = r.get("verification-results").ok_or("no verification-results")?;
        let num = |k: &str| res.get(k).and_then(Value::as_u64).ok_or(format!("no `{k}` in verification-results"));
        let whole = res.get("is-verifying-entire-crate").and_then(Value::as_bool) == Some(true);
        if matched.is_some() {
            return Err(format!("multiple reports for {krate}"));
        }
        matched = Some(Report {
            success: whole && res.get("success").and_then(Value::as_bool) == Some(true),
            verified: num("verified")?,
            errors: num("errors")?,
            timing: timing(r),
            functions,
        });
    }
    if let Some(report) = matched {
        return Ok(report);
    }
    let namespaces: std::collections::BTreeSet<_> = reports
        .iter()
        .filter_map(|r| r.pointer("/times-ms/smt/smt-run-module-times")?.as_array())
        .flatten()
        .filter_map(|m| m.get("function-breakdown")?.as_array())
        .flatten()
        .filter_map(|f| f.get("function")?.as_str()?.split("::").next())
        .collect();
    Err(format!(
        "no unambiguous report for {krate} among {} reports, observed namespaces {namespaces:?}",
        reports.len()
    ))
}

/// Verus rust_verify/src/main.rs emits elapsed time for the crate and
/// a duration per verification bucket. Several buckets can share a
/// module and can run concurrently. The sum represents cumulative work.
fn timing(report: &Value) -> Option<String> {
    let times = report.get("times-ms")?;
    let mut parts = Vec::new();
    if let Some(ms) = times.get("total").and_then(Value::as_u64) {
        parts.push(format!("Verus {ms} ms elapsed"));
    }
    if let Some(ms) = times.pointer("/verification/total").and_then(Value::as_u64) {
        parts.push(format!("verification {ms} ms elapsed"));
    }
    let mut modules = std::collections::BTreeMap::new();
    if let Some(buckets) = times.get("total-verify-module-times").and_then(Value::as_array) {
        for bucket in buckets {
            let Some(name) = bucket.get("module").and_then(Value::as_str) else { continue };
            let Some(ms) = bucket.get("time").and_then(Value::as_u64) else { continue };
            *modules.entry(if name.is_empty() { "<root>" } else { name }).or_insert(0_u128) += u128::from(ms);
        }
    }
    if !modules.is_empty() {
        let mut work: Vec<_> = modules.into_iter().collect();
        work.sort_by_key(|(_, ms)| std::cmp::Reverse(*ms));
        let top: Vec<_> = work.iter().take(SHOW).map(|(name, ms)| format!("{name} {ms} ms")).collect();
        parts.push(format!("module work {}", top.join(", ")));
    }
    (!parts.is_empty()).then(|| parts.join(", "))
}

fn short(n: u64) -> String {
    format!("{:.1}M", n as f64 / 1e6)
}

/// Short feedback loop for editing a proof. Always separate from the
/// full gate. Dependencies are compiled without reproving them here.
pub fn focus(cx: &mut Cx, name: &str, modules: &[String]) {
    let crates = cx.verified();
    if !crates.iter().any(|v| v.name == name) {
        return cx.fail(format!("focus: unknown verified crate {name}"));
    }
    let Some(user) = gate::build(cx) else { return };
    // Verus sets VERUS_Z3_PATH in its child process and records the exact
    // value in dep-info, even for vstd. Without it in Cargo's environment
    // every focus run invalidates the entire graph. Leave the full gate alone.
    let env = [
        ("CARGO_TARGET_DIR", "/work/target/focus"),
        ("PATH", "/opt/verus:/opt/cargo/bin:/usr/bin:/bin"),
        ("VERUS_Z3_PATH", "/opt/verus/./z3"),
    ];
    // Keep only third-party dependencies warm. The pinned cargo-verus
    // appends verus-partial and uses mtime fingerprints, which can accept
    // stale local proofs or imports after restoring backdated source files.
    let mut clean = gate::run(&cx.root, &user, true, "", &env);
    clean.args(["cargo", "clean", "--locked", "--target-dir", "/work/target/focus/verus-partial"]);
    for v in crates {
        clean.args(["-p", &v.name]);
    }
    cx.run("refresh local focus inputs", clean);
    if !cx.errors.is_empty() {
        return;
    }
    let mut c = gate::run(&cx.root, &user, true, "", &env);
    c.args(["cargo", "verus", "focus", "--locked", "-p", name, "--", "-V", "spinoff-all"]);
    for m in modules {
        c.args(["--verify-module", m]);
    }
    cx.run("partial proof feedback only", c);
}

pub fn run(cx: &mut Cx) {
    let Some(user) = gate::build(cx) else { return };
    in_image(cx, &user);
}

pub fn in_image(cx: &mut Cx, user: &str) {
    let root = cx.root.clone();

    // One Cargo graph verifies shared dependencies once. Still require an
    // independent, complete report for every listed crate.
    let crates = cx.verified();
    if crates.is_empty() {
        return cx.fail("verify: empty checks/verified.txt".into());
    }
    let env = [("CARGO_TARGET_DIR", "/work/target/verify"), ("PATH", "/opt/verus:/opt/cargo/bin:/usr/bin:/bin")];
    let mut c = gate::run(&root, user, true, "", &env);
    c.args(["cargo", "verus", "verify", "--locked"]);
    for v in &crates {
        c.args(["-p", &v.name]);
    }
    c.args(["--", "-V", "spinoff-all", "--output-json", "--time-expanded"]);
    eprintln!("xtask: verify {} crates in the gate image", crates.len());
    let revision = gate::output(std::process::Command::new("git").current_dir(&root).args(["rev-parse", "HEAD"]))
        .unwrap_or_else(|_| "unknown".into());
    let out = match c.output() {
        Ok(o) => o,
        Err(e) => return cx.fail(format!("verify: could not run docker: {e}")),
    };
    let table = if out.status.success() {
        check_reports(cx, &out.stdout, crates)
    } else {
        eprintln!("{}", String::from_utf8_lossy(&out.stderr));
        cx.fail(format!("verify: cargo verus failed ({})", out.status));
        String::new()
    };
    let dir = root.join("target/verify");
    if !cx.errors.is_empty() {
        let save = || -> std::io::Result<()> {
            let path = dir.join("last-failure");
            std::fs::create_dir_all(&path)?;
            std::fs::write(path.join("stderr.txt"), &out.stderr)?;
            std::fs::write(path.join("run.txt"), format!("HEAD {}\n{c:?}\n{}\n", revision.trim(), out.status))?;
            std::fs::write(path.join("stdout.json"), &out.stdout)
        };
        match save() {
            Ok(()) => {
                eprintln!("xtask: diagnose with cargo xtask verify-replay target/verify/last-failure/stdout.json")
            },
            Err(e) => eprintln!("xtask: could not save verifier diagnostics: {e}"),
        }
        return;
    }
    let _ = std::fs::create_dir_all(&dir);
    let _ = std::fs::write(dir.join("rlimit.txt"), table);
}

/// Diagnostic only. No gate reads saved reports or accepts a replay as verification.
pub fn replay(cx: &mut Cx, path: &str, name: Option<&String>) {
    let mut crates = cx.verified();
    if let Some(name) = name {
        crates.retain(|v| v.name == *name);
    }
    if crates.is_empty() {
        return cx.fail("verify-replay: no matching verified crate".into());
    }
    eprintln!("xtask: diagnostic replay of {path}, no proofs run");
    match std::fs::read(path) {
        Ok(stdout) => {
            check_reports(cx, &stdout, crates);
        },
        Err(e) => cx.fail(format!("verify-replay: {path}: {e}")),
    }
}

fn check_reports(cx: &mut Cx, stdout: &[u8], crates: Vec<crate::Verified>) -> String {
    let mut table =
        String::from("# Z3 resource count of each verified function (default limit 30M), heaviest first.\n");
    let reports = reports(&String::from_utf8_lossy(stdout));
    for v in crates {
        match parse(&reports, &v.name) {
            Ok(r) if r.success && r.errors == 0 => {
                if r.verified != v.count {
                    cx.fail(format!(
                        "verify: {} has {} verified items, checks/verified.txt says {}; update it and DESIGN.md",
                        v.name, r.verified, v.count
                    ));
                }
                let top: Vec<String> = r
                    .functions
                    .iter()
                    .take(SHOW)
                    .map(|(n, f)| {
                        format!("{} {} ({}%)", f.rsplit("::").next().unwrap_or(f), short(*n), n * 100 / LIMIT)
                    })
                    .collect();
                eprintln!("xtask:   {}: {} verified; heaviest: {}", v.name, r.verified, top.join(", "));
                if let Some(timing) = &r.timing {
                    eprintln!("xtask:   {}: {timing}", v.name);
                }
                for (n, f) in &r.functions {
                    table.push_str(&format!("{n:>11} {f}\n"));
                }
            },
            Ok(_) => cx.fail(format!("verify: {} failed or was only partially verified", v.name)),
            Err(e) => cx.fail(format!("verify: {e}")),
        }
    }
    table
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEP: &str = r#"{"verification-results": {"success": true, "verified": 9, "errors": 0,
        "is-verifying-entire-crate": true}, "times-ms": {"smt": {"smt-run-module-times": [
        {"module": "a", "function-breakdown": [{"function": "dep::a::f", "rlimit": 5}]}]}}}"#;
    const OWN: &str = r#"{"verification-results": {"success": true, "verified": 2, "errors": 0,
        "is-verifying-entire-crate": true}, "times-ms": {"smt": {"smt-run-module-times": [
        {"module": "m", "function-breakdown": [{"function": "my_crate::m::f", "rlimit": 7},
        {"function": "my_crate::m::g", "rlimit": 30}]}]}}}"#;

    #[test]
    fn picks_the_crates_own_report() {
        let out = format!("{DEP}\nnoise {{ not json\n{OWN}\n{DEP}\n");
        let all = reports(&out);
        assert!(parse(&all, "dep").is_err()); // Two reports for this crate.
        assert_eq!(parse(&reports(DEP), "dep").unwrap().verified, 9);
        let r = parse(&all, "my-crate").unwrap();
        assert_eq!((r.success, r.verified, r.errors), (true, 2, 0));
        assert_eq!(r.functions, [(30, "my_crate::m::g".to_string()), (7, "my_crate::m::f".to_string())]);
        assert!(parse(&reports(DEP), "my-crate").is_err());
        assert!(parse(&[], "my-crate").is_err());
    }

    #[test]
    fn report_identity_requires_local_evidence_even_with_standard_receivers() {
        assert!(parse(&reports(&format!("{OWN}\n{OWN}")), "my-crate").is_err());
        let malformed = OWN.replace("my_crate::m::f", "dep::m::f").replace(", \"rlimit\": 7", "");
        assert!(parse(&reports(&malformed), "my-crate").is_err());
        let mixed = OWN.replace("my_crate::m::f", "alloc::vec::Vec::as_values");
        let r = parse(&reports(&mixed), "my-crate").unwrap();
        assert!(r.functions.contains(&(7, "alloc::vec::Vec::as_values".to_string())));
        assert!(parse(&reports(&mixed), "dep").is_err());
        let foreign = mixed.replace("my_crate::m::g", "core::option::Option::g");
        assert!(parse(&reports(&foreign), "my-crate").is_err());
        let unrelated = OWN.replace("my_crate::m::f", "my_crate_other::m::f");
        assert!(parse(&reports(&unrelated), "my-crate").is_err());
    }

    #[test]
    fn timing_is_optional_and_belongs_to_the_selected_report() {
        let mut all = reports(&format!("{OWN}\n{DEP}"));
        assert_eq!(parse(&all, "my-crate").unwrap().timing, None);
        let times = &mut all[0]["times-ms"];
        times["total"] = serde_json::json!(40);
        times["verification"] = serde_json::json!({"total": 35});
        times["total-verify-module-times"] = serde_json::json!([
            {"module": "a", "time": 21}, {"module": "b", "time": 28},
            {"module": "a", "time": 10}, {"module": "", "time": 7},
            {"module": "c", "time": 6}, {"module": "bad", "time": null}
        ]);
        assert_eq!(
            parse(&all, "my-crate").unwrap().timing.as_deref(),
            Some("Verus 40 ms elapsed, verification 35 ms elapsed, module work a 31 ms, b 28 ms, <root> 7 ms"),
        );
        assert_eq!(parse(&all, "dep").unwrap().timing, None);
        all[0]["times-ms"]["total"] = serde_json::json!("unavailable");
        all[0]["times-ms"]["total-verify-module-times"] = Value::Null;
        assert_eq!(parse(&all, "my-crate").unwrap().timing.as_deref(), Some("verification 35 ms elapsed"));
    }

    #[test]
    fn a_partial_run_is_not_a_success() {
        let partial = OWN.replace(r#""is-verifying-entire-crate": true"#, r#""is-verifying-entire-crate": false"#);
        assert!(!parse(&reports(&partial), "my-crate").unwrap().success);
    }
}
