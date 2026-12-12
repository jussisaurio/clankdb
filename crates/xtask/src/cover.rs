//! The coverage step of the hypotheses rule, in `cargo xtask test` (and
//! `cargo xtask covers`): each `test` item of a `call` or `impl` line in
//! `checks/hypotheses.txt` must run the guarded call or the glue's method
//! (`hyp::obligations`). An `exercise` item must run the marked production line.
//!
//! Plain theorem and lemma tests must pass alone with no line requirement.
//! The step builds the named tests' targets with `-C instrument-coverage`
//! in `target/covers`, runs each test alone (`--exact`, one thread, without
//! the `CLANK_*` variables of a deep run), merges its profile with
//! `llvm-profdata`, and reads the lines it ran from `llvm-cov export
//! -format=lcov`. A test passes when it passes alone and runs a line of
//! each site: the line of each guarded call, or a line of the method.
//!
//! It is not in `cargo xtask lint` because it needs a second build of the
//! tests, with instrumentation (about 50 s from cold, against seconds for
//! the lint's own rules). Limits: a line counts as run when any code on it
//! ran, so a call that shares its line with code that ran before it (an
//! early `?` on the same line) may count without running.
use crate::hyp::{Obligation, LIST_PATH};
use crate::Cx;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The lines that ran (a count above zero), by source file, from an LCOV
/// report.
pub fn ran_lines(lcov: &str) -> BTreeMap<String, BTreeSet<usize>> {
    let mut out: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut file: Option<&str> = None;
    for l in lcov.lines().map(str::trim) {
        if let Some(f) = l.strip_prefix("SF:") {
            file = Some(f);
        } else if l == "end_of_record" {
            file = None;
        } else if let (Some(f), Some(da)) = (file, l.strip_prefix("DA:")) {
            let mut parts = da.split(',');
            let line = parts.next().and_then(|x| x.parse::<usize>().ok());
            let count = parts.next().and_then(|x| x.parse::<u64>().ok());
            if let (Some(line), Some(1..)) = (line, count) {
                out.entry(f.to_string()).or_default().insert(line);
            }
        }
    }
    out
}

/// The full name of the one test whose last path segment is `name`, from
/// a test binary's `--list --format terse` output.
pub fn pick(listing: &str, name: &str) -> Result<String, String> {
    let found: Vec<&str> = listing
        .lines()
        .filter_map(|l| l.trim().strip_suffix(": test"))
        .filter(|p| p.rsplit("::").next() == Some(name))
        .collect();
    match found.as_slice() {
        [one] => Ok((*one).to_string()),
        [] => Err(String::from("the test binary does not list it")),
        more => Err(format!("the test binary lists {} tests of that name: {}", more.len(), more.join(", "))),
    }
}

/// The sites (line ranges) with no line in `ran`.
pub fn missed(sites: &[(usize, usize)], ran: Option<&BTreeSet<usize>>) -> Vec<(usize, usize)> {
    sites.iter().copied().filter(|&(a, b)| !ran.is_some_and(|r| r.range(a..=b).next().is_some())).collect()
}

/// The test executables in cargo's JSON messages, by the source file of
/// their crate root.
pub fn executables(stdout: &[u8]) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for line in stdout.split(|b| *b == b'\n') {
        let Ok(m) = serde_json::from_slice::<serde_json::Value>(line) else { continue };
        if m["reason"] != "compiler-artifact" || m["profile"]["test"] != true {
            continue;
        }
        if let (Some(src), Some(exe)) = (m["target"]["src_path"].as_str(), m["executable"].as_str()) {
            out.insert(src.to_string(), exe.to_string());
        }
    }
    out
}

struct Tools {
    profdata: PathBuf,
    cov: PathBuf,
}

/// `llvm-profdata` and `llvm-cov` of the pinned toolchain. CI adds the
/// `llvm-tools` component here: `rust-toolchain.toml` does not list it,
/// because the offline image of `cargo xtask verify` could not fetch it.
fn tools(cx: &mut Cx) -> Option<Tools> {
    let rustc = |args: &[&str]| -> Option<String> {
        let o = Command::new("rustc").args(args).current_dir(&cx.root).output().ok()?;
        o.status.success().then(|| String::from_utf8_lossy(&o.stdout).into_owned())
    };
    let sysroot = rustc(&["--print", "sysroot"])?;
    let host = rustc(&["-vV"])?.lines().find_map(|l| l.strip_prefix("host: ")).map(str::to_string)?;
    let bin = Path::new(sysroot.trim()).join("lib/rustlib").join(host.trim()).join("bin");
    let tools = Tools { profdata: bin.join("llvm-profdata"), cov: bin.join("llvm-cov") };
    let found = |t: &Tools| t.profdata.exists() && t.cov.exists();
    if !found(&tools) {
        let mut add = Command::new("rustup");
        add.args(["component", "add", "llvm-tools"]).current_dir(&cx.root);
        cx.run("rustup component add llvm-tools", add);
    }
    if found(&tools) {
        Some(tools)
    } else {
        cx.fail(format!("covers: no llvm-profdata and llvm-cov in {}", bin.display()));
        None
    }
}

// Build scripts and test enumeration are instrumented but provide no
// evidence. Discard their profiles. Only an isolated test writes data
// for llvm-profdata, including any children it launches.
const DISCARD: &str = if cfg!(windows) { "NUL" } else { "/dev/null" };

/// Run the coverage step for `obligations`.
pub fn run(cx: &mut Cx, obligations: &[Obligation]) {
    if obligations.is_empty() {
        return;
    }
    let Some(tools) = tools(cx) else { return };
    let dir = cx.root.join("target/covers");
    let mut targets: BTreeMap<&str, BTreeSet<Option<&str>>> = BTreeMap::new();
    for o in obligations {
        targets.entry(o.krate.as_str()).or_default().insert(o.target.as_deref());
    }
    let mut exes = BTreeMap::new();
    for (krate, ts) in &targets {
        let mut cmd = cx.cargo();
        cmd.args(["test", "--release", "--locked", "--no-run", "--message-format=json", "--manifest-path"]);
        cmd.arg(cx.root.join(krate).join("Cargo.toml"));
        for t in ts {
            match t {
                Some(name) => cmd.args(["--test", name]),
                None => cmd.arg("--lib"),
            };
        }
        // Instrumented tests witness source lines. Keep release cfg and
        // overflow checks, but skip whole-program optimization here. The
        // concurrent workspace tests still use the actual release profile.
        cmd.env("CARGO_TARGET_DIR", &dir)
            .env("CARGO_PROFILE_RELEASE_LTO", "off")
            .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "16")
            .env("CARGO_PROFILE_RELEASE_OPT_LEVEL", "1")
            .env("CARGO_PROFILE_RELEASE_DEBUG", "0")
            .env("RUSTFLAGS", "-C instrument-coverage")
            .env("LLVM_PROFILE_FILE", DISCARD);
        eprintln!("xtask: covers: build the tests of {krate} with coverage");
        match cmd.stderr(Stdio::inherit()).output() {
            Ok(o) if o.status.success() => exes.extend(executables(&o.stdout)),
            _ => return cx.fail(format!("covers: cannot build the tests of {krate} with coverage")),
        }
    }
    // A single isolated run can witness several sites, including sites
    // in different files. Never share profiles across binaries or tests.
    let mut listings = BTreeMap::new();
    let mut profiles = BTreeMap::new();
    for (id, o) in obligations.iter().enumerate() {
        let src = match &o.target {
            Some(t) => cx.root.join(&o.krate).join("tests").join(format!("{t}.rs")),
            None => cx.root.join(&o.krate).join("src/lib.rs"),
        };
        let at = format!("covers: {LIST_PATH}:{}: `test {}`", o.at, o.test);
        let Some(exe) = exes.get(src.to_string_lossy().as_ref()) else {
            cx.fail(format!("{at}: cargo built no test binary for {}", src.display()));
            continue;
        };
        let listing = listings.entry(exe).or_insert_with(|| list_tests(cx, Path::new(exe), o));
        let data = profiles.entry((exe, &o.test)).or_insert_with(|| {
            let name = pick(listing.as_ref().map_err(Clone::clone)?, &o.test)?;
            run_one(cx, &tools, Path::new(exe), o, id, &name)
        });
        let result = match data {
            Ok(_) if o.sites.is_empty() => {
                eprintln!("xtask: {at}: passed alone (no guarded line)");
                continue;
            },
            Ok(path) => check_sites(cx, &tools, Path::new(exe), o, path),
            Err(e) => Err(e.clone()),
        };
        match result {
            Ok(()) => eprintln!("xtask: {at}: runs {}", o.file),
            Err(e) => cx.fail(format!("{at}: {e}")),
        }
    }
}

fn list_tests(cx: &Cx, exe: &Path, o: &Obligation) -> Result<String, String> {
    let output = Command::new(exe)
        .args(["--list", "--format", "terse"])
        .current_dir(cx.root.join(&o.krate))
        .env("LLVM_PROFILE_FILE", DISCARD)
        .output()
        .map_err(|e| format!("cannot list the tests: {e}"))?;
    if !output.status.success() {
        return Err(format!("cannot list the tests: {}", String::from_utf8_lossy(&output.stderr)));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Run one test alone and return its merged profile.
fn run_one(cx: &Cx, tools: &Tools, exe: &Path, o: &Obligation, id: usize, name: &str) -> Result<PathBuf, String> {
    let cwd = cx.root.join(&o.krate);
    let prof = cx.root.join("target/covers/profiles").join(id.to_string());
    if let Err(e) = std::fs::remove_dir_all(&prof) {
        if e.kind() != std::io::ErrorKind::NotFound {
            return Err(format!("cannot remove old profiles from {}: {e}", prof.display()));
        }
    }
    std::fs::create_dir_all(&prof).map_err(|e| format!("{}: {e}", prof.display()))?;
    let mut cmd = Command::new(exe);
    cmd.args(["--exact", name, "--test-threads", "1"])
        .current_dir(&cwd)
        .env("LLVM_PROFILE_FILE", prof.join("%p-%m.profraw"));
    for (k, _) in std::env::vars_os() {
        if k.to_string_lossy().starts_with("CLANK_") {
            cmd.env_remove(k);
        }
    }
    let out = cmd.output().map_err(|e| format!("cannot run the test: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() || !text.contains("test result: ok. 1 passed;") {
        return Err(format!("`{name}` did not pass alone:\n{text}{}", String::from_utf8_lossy(&out.stderr)));
    }
    let mut raws: Vec<PathBuf> = std::fs::read_dir(&prof)
        .map_err(|e| format!("{}: {e}", prof.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "profraw"))
        .collect();
    raws.sort();
    let data = prof.join("merged.profdata");
    let merged = Command::new(&tools.profdata).args(["merge", "-sparse"]).args(&raws).arg("-o").arg(&data).status();
    if !merged.is_ok_and(|s| s.success()) {
        return Err(format!("llvm-profdata could not merge the profiles in {}", prof.display()));
    }
    Ok(data)
}

fn check_sites(cx: &Cx, tools: &Tools, exe: &Path, o: &Obligation, data: &Path) -> Result<(), String> {
    let name = &o.test;
    let file = cx.root.join(&o.file);
    let lcov = Command::new(&tools.cov)
        .args(["export", "-format=lcov", "-instr-profile"])
        .arg(data)
        .arg(exe)
        .arg(&file)
        .output()
        .map_err(|e| format!("cannot run llvm-cov: {e}"))?;
    if !lcov.status.success() {
        return Err(format!("llvm-cov failed: {}", String::from_utf8_lossy(&lcov.stderr)));
    }
    let ran = ran_lines(&String::from_utf8_lossy(&lcov.stdout));
    let gaps = missed(&o.sites, ran.get(file.to_string_lossy().as_ref()));
    if gaps.is_empty() {
        return Ok(());
    }
    let at: Vec<String> = gaps.iter().map(|&(a, b)| if a == b { a.to_string() } else { format!("{a}-{b}") }).collect();
    Err(format!("`{name}` passed alone but did not run {}:{}; name a test that runs it", o.file, at.join(",")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_lines_that_ran() {
        let lcov = "SF:/r/a.rs\nFN:1,f\nDA:1,3\nDA:2,0\nDA:4,18446744073709551615\nend_of_record\n\
                    SF:/r/b.rs\nDA:7,1,abc\nend_of_record\nDA:9,1\n";
        let ran = ran_lines(lcov);
        assert_eq!(ran.get("/r/a.rs").map(|s| s.iter().copied().collect()), Some(vec![1, 4]));
        assert_eq!(ran.get("/r/b.rs").map(|s| s.iter().copied().collect()), Some(vec![7]));
        assert_eq!(ran.len(), 2);
    }

    #[test]
    fn picks_one_test_by_its_last_segment() {
        let listing = "crash_recovery: test\nmodel::crash_recovery: test\nhelpers::recovery: bench\nrecovery: test\n";
        assert_eq!(pick(listing, "recovery"), Ok(String::from("recovery")));
        assert!(pick(listing, "crash_recovery").unwrap_err().contains("lists 2 tests"));
        assert!(pick(listing, "gone").unwrap_err().contains("does not list it"));
    }

    #[test]
    fn a_site_needs_a_line_that_ran() {
        let ran: BTreeSet<usize> = [3, 10].into_iter().collect();
        assert_eq!(missed(&[(3, 3), (5, 9), (8, 12)], Some(&ran)), vec![(5, 9)]);
        assert_eq!(missed(&[(3, 3)], None), vec![(3, 3)]);
    }

    #[test]
    fn finds_test_executables() {
        let out = [
            r#"{"reason":"compiler-artifact","profile":{"test":false},"target":{"src_path":"/r/src/lib.rs"},"executable":null}"#,
            r#"{"reason":"compiler-artifact","profile":{"test":true},"target":{"src_path":"/r/tests/crash.rs"},"executable":"/t/crash-1"}"#,
            r#"{"reason":"build-finished","success":true}"#,
        ]
        .join("\n");
        let got = executables(out.as_bytes());
        assert_eq!(got.into_iter().collect::<Vec<_>>(), vec![("/r/tests/crash.rs".into(), "/t/crash-1".into())]);
    }
}
