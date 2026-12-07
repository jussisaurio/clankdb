//! The pinned image both gates run in (`crates/bench/Dockerfile`):
//! `cargo xtask verify` and `cargo xtask perf`. The image is linux/arm64
//! on every machine, because Z3's resource counts, and so whether a proof
//! fits its limit, differ between architectures, and so do instruction
//! counts.
use crate::Cx;
use std::path::Path;
use std::process::Command;

const IMAGE: &str = "clank-gate";
const PLATFORM: &str = "linux/arm64";
const DOCKERFILE: &str = "crates/bench/Dockerfile";

/// The standard output of a command that must succeed; else its standard
/// output and error.
pub fn output(cmd: &mut Command) -> Result<String, String> {
    let o = cmd.output().map_err(|e| format!("could not run: {e}"))?;
    if o.status.success() {
        Ok(String::from_utf8_lossy(&o.stdout).into_owned())
    } else {
        Err(format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)))
    }
}

/// Builds the image and returns the `uid:gid` to run it as (the calling
/// user, so the files it writes under `target/` are theirs), or `None`
/// after recording the failure.
pub fn build(cx: &mut Cx) -> Option<String> {
    let mut build = Command::new("docker");
    build.args(["build", "--platform", PLATFORM, "-t", IMAGE, "--build-arg"]);
    build.arg(format!("TOOLCHAIN={}", toolchain(&cx.root))).args(["-f", DOCKERFILE, "crates/bench"]);
    build.current_dir(&cx.root);
    cx.run("docker build (the gate image)", build);
    if !cx.errors.is_empty() {
        return None;
    }
    let id = |flag: &str| output(Command::new("id").arg(flag)).map(|s| s.trim().to_string()).unwrap_or("0".into());
    Some(format!("{}:{}", id("-u"), id("-g")))
}

/// `docker run` in the image with the workspace at `/work`, in `/work/dir`,
/// as `user`. Only a run that fetches crates needs `network`.
pub fn run(root: &Path, user: &str, network: bool, dir: &str, env: &[(&str, &str)]) -> Command {
    let mut c = Command::new("docker");
    c.args(["run", "--rm", "--platform", PLATFORM, "--user", user]);
    if !network {
        c.args(["--network", "none"]);
    }
    c.arg("-v").arg(format!("{}:/work", root.display()));
    c.arg("-w").arg(format!("/work/{dir}").trim_end_matches('/'));
    c.args(["-e", "CARGO_HOME=/work/target/gate/cargo"]);
    for (k, v) in env {
        c.arg("-e").arg(format!("{k}={v}"));
    }
    c.arg(IMAGE);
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
