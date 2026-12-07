//! `cargo xtask perf [--bless]`: the performance gate.
//!
//! Each workload of `clank-bench perf` (the bench's `perf` module) runs at
//! a small fixed size, on one thread, with fixed seeds, under Callgrind in
//! the image `crates/bench/Dockerfile` defines. Callgrind counts only the
//! workload's region function (`--toggle-collect`), so the setup is not
//! counted. Two counts per workload:
//!
//! * instructions: Callgrind's `Ir` total;
//! * allocations: the calls into glibc's allocation entries (`ALLOCATORS`)
//!   from code outside them, so `realloc` calling itself counts once.
//!
//! `checks/perf.txt` holds the counts. The gate fails when an instruction
//! count rises more than `TOLERANCE_PERMILLE` above its line, or an
//! allocation count rises at all. `--bless` writes the decreases (and adds
//! or removes the lines of new or removed workloads); a rise is a hand edit
//! of the file. Every measured count is also written to
//! `target/perf/counts.txt`, in the file's format.
//!
//! The counts repeat exactly from run to run in this image: the program is
//! deterministic once `fixed-random.so` fixes the hash seeds, and
//! `glibc.cpu.name=generic` keeps glibc from choosing CPU-specific string
//! routines. The tolerance covers what can still differ between machines
//! that run the same image (Valgrind passes some CPU details through).
//!
//! `cargo xtask lint` checks only that `checks/perf.txt` names exactly the
//! bench's workloads; it does not need Docker.
use crate::Cx;
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const IMAGE: &str = "clank-perf";
const PLATFORM: &str = "linux/arm64";
const DOCKERFILE: &str = "crates/bench/Dockerfile";
/// The bench's source file that lists the workloads.
const WORKLOADS_SRC: &str = "crates/bench/src/bin/clank-bench/perf.rs";
/// Inside the container: the build directory and the Callgrind outputs.
const BUILD: &str = "/work/target/perf/build";
const BIN: &str = "/work/target/perf/build/release/clank-bench";
const OUT: &str = "target/perf/out";

/// An instruction count may rise this many parts per thousand above its
/// line in `checks/perf.txt` (1%). Runs in one image repeat exactly, so
/// this is not noise allowance: it is the slack for a machine whose CPU
/// differs from the one that recorded the counts, and the most that rises
/// can add up to before someone records a new baseline.
const TOLERANCE_PERMILLE: u64 = 10;

/// glibc's allocation entry points.
const ALLOCATORS: [&str; 8] =
    ["malloc", "calloc", "realloc", "posix_memalign", "aligned_alloc", "memalign", "valloc", "pvalloc"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub instructions: u64,
    pub allocations: u64,
}

/// The function name without Callgrind's recursion suffix (`malloc'2`).
fn base(name: &str) -> &str {
    match name.rsplit_once('\'') {
        Some((b, n)) if !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()) => b,
        _ => name,
    }
}

/// The counts of one Callgrind output file (format: valgrind's
/// docs/callgrind-format; names may be compressed as `(id) name`, then
/// `(id)`).
pub fn parse_callgrind(text: &str) -> Result<Counts, String> {
    let mut names: BTreeMap<&str, &str> = BTreeMap::new();
    let mut caller = "";
    let mut callee = "";
    let mut instructions = None;
    let mut allocations = 0u64;
    for line in text.lines() {
        if let Some(v) = line.strip_prefix("summary:") {
            instructions = v.split_whitespace().next().and_then(|n| n.parse::<u64>().ok());
            continue;
        }
        let (is_call, spec) = match (line.strip_prefix("fn="), line.strip_prefix("cfn=")) {
            (Some(s), _) => (false, s),
            (_, Some(s)) => (true, s),
            _ => {
                if let Some(c) = line.strip_prefix("calls=") {
                    if ALLOCATORS.contains(&base(callee)) && !ALLOCATORS.contains(&base(caller)) {
                        let n = c.split_whitespace().next().and_then(|n| n.parse::<u64>().ok());
                        allocations += n.ok_or_else(|| format!("bad line `{line}`"))?;
                    }
                }
                continue;
            },
        };
        let name = match spec.strip_prefix('(').and_then(|s| s.split_once(')')) {
            Some((id, rest)) => {
                let rest = rest.trim_start();
                if !rest.is_empty() {
                    names.insert(id, rest);
                }
                *names.get(id).ok_or_else(|| format!("undefined name `({id})`"))?
            },
            None => spec,
        };
        if is_call {
            callee = name;
        } else {
            caller = name;
        }
    }
    let instructions = instructions.ok_or("no `summary:` line")?;
    Ok(Counts { instructions, allocations })
}

/// `checks/perf.txt`: `workload | instructions | allocations`.
fn read_perf(root: &Path) -> BTreeMap<String, Counts> {
    let mut out = BTreeMap::new();
    for (n, f) in crate::read_list(root, "perf.txt") {
        let num = |s: &str| s.replace('_', "").parse::<u64>().ok();
        match f.as_slice() {
            [w, i, a] => match (num(i), num(a)) {
                (Some(instructions), Some(allocations)) => {
                    out.insert(w.clone(), Counts { instructions, allocations });
                },
                _ => panic!("checks/perf.txt:{n}: bad count"),
            },
            _ => panic!("checks/perf.txt:{n}: expected `workload | instructions | allocations`"),
        }
    }
    out
}

/// The text of `checks/perf.txt` with these counts: the comment header of
/// the current file, then one line per workload.
fn render(header: &str, counts: &[(String, Counts)]) -> String {
    let mut s = header.to_string();
    let w = counts.iter().map(|(n, _)| n.len()).max().unwrap_or(0);
    for (name, c) in counts {
        s.push_str(&format!("{name:<w$} | {:>13} | {:>9}\n", group(c.instructions, '_'), group(c.allocations, '_')));
    }
    s
}

/// 1234567 as `1_234_567` (with `sep` `_`).
pub fn group(n: u64, sep: char) -> String {
    let d = n.to_string();
    let mut out = String::new();
    for (i, ch) in d.chars().enumerate() {
        if i > 0 && (d.len() - i).is_multiple_of(3) {
            out.push(sep);
        }
        out.push(ch);
    }
    out
}

fn header(root: &Path) -> String {
    let text = std::fs::read_to_string(root.join("checks/perf.txt")).unwrap_or_default();
    text.lines()
        .take_while(|l| l.trim().is_empty() || l.trim_start().starts_with('#'))
        .map(|l| format!("{l}\n"))
        .collect()
}

/// The workload names in the bench's `WORKLOADS` table, read from source.
fn source_workloads(root: &Path) -> Vec<String> {
    let src = std::fs::read_to_string(root.join(WORKLOADS_SRC)).unwrap_or_default();
    src.lines()
        .filter_map(|l| {
            let rest = l.trim().strip_prefix("(\"")?;
            let (name, rest) = rest.split_once('"')?;
            rest.trim_start().starts_with(", \"clank_bench::perf::region_").then(|| name.to_string())
        })
        .collect()
}

/// The lint rule: `checks/perf.txt` lists exactly the bench's workloads.
pub fn lint(cx: &mut Cx) {
    let listed: Vec<String> = read_perf(&cx.root).into_keys().collect();
    let mut code = source_workloads(&cx.root);
    if code.is_empty() {
        return cx.fail(format!("perf: found no workloads in {WORKLOADS_SRC}"));
    }
    code.sort();
    if listed != code {
        cx.fail(format!(
            "perf: checks/perf.txt lists {listed:?}, the bench's workloads are {code:?}; \
             run `cargo xtask perf --bless` to record the counts of a new workload"
        ));
    }
}

fn output(cmd: &mut Command) -> Result<String, String> {
    let o = cmd.output().map_err(|e| format!("could not run: {e}"))?;
    if o.status.success() {
        Ok(String::from_utf8_lossy(&o.stdout).into_owned())
    } else {
        Err(format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)))
    }
}

/// `docker run` in the perf image with the workspace at `/work`, as the
/// calling user. Only the build (`network`) reaches the network.
fn docker_run(root: &Path, user: &str, network: bool) -> Command {
    let mut c = Command::new("docker");
    c.args(["run", "--rm", "--platform", PLATFORM, "--user", user]);
    if !network {
        c.args(["--network", "none"]);
    }
    c.arg("-v").arg(format!("{}:/work", root.display()));
    c.args(["-w", "/work", "-e", "CARGO_HOME=/work/target/perf/cargo", IMAGE]);
    c
}

fn toolchain(root: &Path) -> String {
    let text = std::fs::read_to_string(root.join("rust-toolchain.toml")).expect("rust-toolchain.toml");
    text.lines()
        .find_map(|l| {
            l.trim().strip_prefix("channel")?.trim().strip_prefix('=')?.trim().strip_prefix('"')?.split('"').next()
        })
        .expect("rust-toolchain.toml: no channel")
        .to_string()
}

pub fn run(cx: &mut Cx, bless: bool) {
    let root = cx.root.clone();
    let mut build = Command::new("docker");
    build.args(["build", "--platform", PLATFORM, "-t", IMAGE, "--build-arg"]);
    build.arg(format!("TOOLCHAIN={}", toolchain(&root))).args(["-f", DOCKERFILE, "crates/bench"]).current_dir(&root);
    cx.run("docker build (the perf image)", build);
    if !cx.errors.is_empty() {
        return;
    }
    let id = |flag: &str| output(Command::new("id").arg(flag)).map(|s| s.trim().to_string()).unwrap_or("0".into());
    let user = format!("{}:{}", id("-u"), id("-g"));
    // The build fetches crates; the measured runs have no network.
    let mut build = docker_run(&root, &user, true);
    build.args(["cargo", "build", "--release", "--locked", "-p", "clank-bench", "--target-dir", BUILD]);
    cx.run("cargo build -p clank-bench (in the perf image)", build);
    if !cx.errors.is_empty() {
        return;
    }
    let list = match output(docker_run(&root, &user, false).args([BIN, "perf", "--list"])) {
        Ok(s) => s,
        Err(e) => return cx.fail(format!("perf: clank-bench perf --list failed: {e}")),
    };
    let out_dir = root.join(OUT);
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::create_dir_all(&out_dir).expect("create target/perf/out");
    let mut measured = Vec::new();
    for line in list.lines() {
        let Some((name, region)) = line.split_once(' ') else { continue };
        eprintln!("xtask: perf {name}");
        let mut c = docker_run(&root, &user, false);
        c.args(["env", "-i", "PATH=/usr/bin:/bin", "LD_PRELOAD=/opt/clank-perf/fixed-random.so"]);
        c.args(["GLIBC_TUNABLES=glibc.cpu.name=generic", "valgrind", "--tool=callgrind", "--collect-atstart=no"]);
        c.arg(format!("--toggle-collect={region}"));
        c.arg(format!("--callgrind-out-file=/work/{OUT}/{name}.cg"));
        c.args([BIN, "perf", name]);
        if let Err(e) = output(&mut c) {
            cx.fail(format!("perf: {name} failed under Callgrind:\n{e}"));
            continue;
        }
        let file = out_dir.join(format!("{name}.cg"));
        let text = std::fs::read_to_string(&file).unwrap_or_default();
        match parse_callgrind(&text) {
            Ok(c) if c.instructions == 0 => cx.fail(format!(
                "perf: {name}: Callgrind counted nothing; is `{region}` a function of its own \
                 (#[inline(never)], not folded with an identical one)?"
            )),
            Ok(c) => measured.push((name.to_string(), c)),
            Err(e) => cx.fail(format!("perf: {}: {e}", file.display())),
        }
    }
    if !cx.errors.is_empty() {
        return;
    }
    let head = header(&root);
    std::fs::write(root.join("target/perf/counts.txt"), render(&head, &measured)).expect("write counts.txt");
    let base = read_perf(&root);
    compare(cx, &base, &measured, bless, &head);
}

fn compare(cx: &mut Cx, base: &BTreeMap<String, Counts>, measured: &[(String, Counts)], bless: bool, head: &str) {
    let pct = |new: u64, old: u64| (new as f64 - old as f64) / (old.max(1) as f64) * 100.0;
    eprintln!("\n{:<10} {:>15} {:>9} {:>11} {:>9}", "workload", "instructions", "change", "allocations", "change");
    let mut next = Vec::new();
    let mut lower = false;
    for (name, now) in measured {
        let Some(old) = base.get(name) else {
            eprintln!("{name:<10} {:>15} {:>9} {:>11} {:>9}", now.instructions, "new", now.allocations, "new");
            if !bless {
                cx.fail(format!("perf: {name} has no line in checks/perf.txt (`cargo xtask perf --bless` adds it)"));
            }
            next.push((name.clone(), *now));
            continue;
        };
        eprintln!(
            "{name:<10} {:>15} {:>+8.3}% {:>11} {:>+8.3}%",
            now.instructions,
            pct(now.instructions, old.instructions),
            now.allocations,
            pct(now.allocations, old.allocations)
        );
        let limit = old.instructions + old.instructions * TOLERANCE_PERMILLE / 1000;
        if now.instructions > limit {
            cx.fail(format!(
                "perf: {name}: {} instructions, above checks/perf.txt's {} by more than {}% \
                 (if the rise is intended, edit the line by hand)",
                now.instructions,
                old.instructions,
                TOLERANCE_PERMILLE as f64 / 10.0
            ));
        }
        if now.allocations > old.allocations {
            cx.fail(format!(
                "perf: {name}: {} allocations, above checks/perf.txt's {} \
                 (if the rise is intended, edit the line by hand)",
                now.allocations, old.allocations
            ));
        }
        lower |= now.instructions < old.instructions || now.allocations < old.allocations;
        next.push((
            name.clone(),
            Counts {
                instructions: now.instructions.min(old.instructions),
                allocations: now.allocations.min(old.allocations),
            },
        ));
    }
    let gone: Vec<&String> = base.keys().filter(|k| !measured.iter().any(|(n, _)| n == *k)).collect();
    if !gone.is_empty() && !bless {
        cx.fail(format!(
            "perf: checks/perf.txt lists {gone:?}, which the bench no longer runs (`--bless` removes them)"
        ));
    }
    if bless {
        let path = cx.root.join("checks/perf.txt");
        let text = render(head, &next);
        if std::fs::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
            std::fs::write(&path, text).expect("write checks/perf.txt");
            eprintln!("xtask: wrote checks/perf.txt");
        }
    } else if lower {
        eprintln!("xtask: some counts went down; `cargo xtask perf --bless` records them");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_compressed_names_and_skips_calls_inside_the_allocator() {
        let text = "events: Ir\nsummary: 1000\nfn=(1) main\n1 10\ncfn=(2) malloc\ncalls=3 0\n1 30\n\
                    fn=(2)\ncfn=(2)\ncalls=5 0\n1 5\nfn=(3) realloc'2\ncfn=(4) malloc'2\ncalls=7 0\n1 1\n\
                    fn=(1)\ncfn=(4)\ncalls=2 0\n1 2\ncfn=(5) free\ncalls=9 0\n1 9\n";
        assert_eq!(parse_callgrind(text), Ok(Counts { instructions: 1000, allocations: 5 }));
    }

    #[test]
    fn groups_digits() {
        assert_eq!(group(1_234_567, '_'), "1_234_567");
        assert_eq!(group(123, '_'), "123");
        assert_eq!(group(1000, ' '), "1 000");
    }
}
