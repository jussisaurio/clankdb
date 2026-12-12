# The one image both gates run in: `cargo xtask perf` counts instructions
# here and `cargo xtask verify` runs Verus here, locally (Docker on Apple
# silicon is linux/arm64) and in CI on arm64 runners. Every input that
# changes a result is pinned: the base image (and its glibc, whose malloc
# the counts include) by digest; Valgrind and libc6-dev by exact version, so
# apt cannot upgrade glibc. A dated Ubuntu archive keeps those versions
# available after the live archive rotates them out. Rust is pinned by
# `rust-toolchain.toml`, whose channel the xtask passes in as TOOLCHAIN and
# installs here, so a run never downloads a compiler; and the Verus release
# (with its Z3) by version and checksum. The platform is pinned too, because
# Z3's resource counts differ between architectures: the same proof can
# count four times as much on x86-64 as on arm64 (DESIGN.md, "Verification").
# fixed-random.c makes the hash seeds of the measured program fixed (see that
# file).

# Verus, unpacked in a stage of its own and copied in last, so the layers
# the perf counts depend on stay as they are.
FROM ubuntu@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391 AS verus
ARG VERUS=0.2026.11.29.f823b28
ARG VERUS_SHA256=04d4734090552428266cf1b15435f0b604603c4b9ec02dbb1dd1120e62bc3e09
RUN test "$(uname -m)" = aarch64 \
 && apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl unzip \
 && curl -sSfL -o /tmp/verus.zip \
      "https://github.com/verus-lang/verus/releases/download/release/$VERUS/verus-$VERUS-arm64-linux.zip" \
 && echo "$VERUS_SHA256 /tmp/verus.zip" | sha256sum -c - \
 && unzip -q /tmp/verus.zip -d /opt \
 && mv /opt/verus-arm64-linux /opt/verus \
 && chmod -R a+rX /opt/verus

FROM ubuntu@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391

# Bootstrap HTTPS from the download stage. Keep Ubuntu signature checks.
COPY --from=verus /etc/ssl/certs/ca-certificates.crt /etc/ssl/certs/ca-certificates.crt
ARG UBUNTU_SNAPSHOT=20261208T002224Z
RUN sed -i "s|http://ports.ubuntu.com/ubuntu-ports/|https://snapshot.ubuntu.com/ubuntu/$UBUNTU_SNAPSHOT/|g" /etc/apt/sources.list.d/ubuntu.sources \
 && apt-get update --error-on=any \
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

COPY --from=verus /opt/verus /opt/verus
