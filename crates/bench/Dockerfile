# The one image the performance gate counts instructions in: `cargo xtask
# perf` builds it locally and the CI perf job builds the same file. Every
# input that changes a count is pinned: the base image (and its glibc, whose
# malloc the counts include) by digest; Valgrind and libc6-dev by exact
# version, so apt cannot upgrade glibc (a version that leaves the archive
# fails the build instead of changing the counts); and the Rust toolchain by
# `rust-toolchain.toml`, whose channel the xtask passes in as TOOLCHAIN and
# installs here, so a run never downloads a compiler. CI uses an arm64
# runner, the architecture of Docker on Apple silicon. fixed-random.c makes
# the hash seeds of the measured program fixed (see that file).
FROM ubuntu@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391

RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      valgrind=1:3.22.0-0ubuntu3 libc6-dev=2.39-0ubuntu8.12 gcc ca-certificates curl \
 && rm -rf /var/lib/apt/lists/*

ENV RUSTUP_HOME=/opt/rustup \
    PATH=/opt/cargo/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
ARG RUSTUP=1.28.2
ARG TOOLCHAIN
RUN test -n "$TOOLCHAIN" \
 && arch="$(uname -m)" \
 && case "$arch" in \
      aarch64) sum=e3853c5a252fca15252d07cb23a1bdd9377a8c6f3efa01531109281ae47f841c ;; \
      x86_64) sum=20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c ;; \
      *) echo "unsupported architecture $arch" >&2; exit 1 ;; \
    esac \
 && curl -sSfL -o /tmp/rustup-init \
      "https://static.rust-lang.org/rustup/archive/$RUSTUP/$arch-unknown-linux-gnu/rustup-init" \
 && echo "$sum /tmp/rustup-init" | sha256sum -c - \
 && chmod +x /tmp/rustup-init \
 && CARGO_HOME=/opt/cargo /tmp/rustup-init -y --no-modify-path --profile minimal \
      --default-toolchain "$TOOLCHAIN" --component rustfmt,clippy \
 && rm /tmp/rustup-init \
 && chmod -R a+rX /opt/rustup /opt/cargo

COPY fixed-random.c /opt/clank-perf/fixed-random.c
RUN gcc -O2 -shared -fPIC -o /opt/clank-perf/fixed-random.so /opt/clank-perf/fixed-random.c
