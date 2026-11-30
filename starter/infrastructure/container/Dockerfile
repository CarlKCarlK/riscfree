# syntax=docker/dockerfile:1
#
# The riscfree starter's prebuilt environment: the pinned Rust and Lean
# toolchains, `just`, QEMU, and the starter's Lean build (Mathlib, the Sail
# model, Pico FV, `proof/Riscfree/`, and the `popcount128` proof), built from
# this checkout. Build it from the repository root:
#
#     docker build -f infrastructure/container/Dockerfile -t riscfree-starter .
#
# A reader's checkout is mounted at run time. `riscfree-prepare` copies the
# prebuilt `.lake` into it on first use, and Lake's traces then decide what
# may be reused. docs/assurance.md explains what this means for trust.

# Ubuntu 24.04, pinned by the digest of its multi-architecture index.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b AS tools
ARG DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
    && apt-get install -y --no-install-recommends git curl ca-certificates build-essential \
        python3 binutils time qemu-system-misc \
    && rm -rf /var/lib/apt/lists/*
# The toolchains live under /opt, owned by root and readable by every user, so
# the container can run as any user ID (`docker run --user`, or the ID that Dev
# Containers chooses) without changing them. Cargo keeps its per-user state in
# $HOME/.cargo, which `riscfree-prepare` makes sure is writable.
ENV RUSTUP_HOME=/opt/rustup ELAN_HOME=/opt/elan PATH=/opt/cargo/bin:/opt/elan/bin:$PATH
WORKDIR /opt/riscfree-starter/build
COPY rust-toolchain.toml lean-toolchain ./
RUN export CARGO_HOME=/opt/cargo \
    && curl -fsSL https://sh.rustup.rs | sh -s -- -y --default-toolchain none --profile minimal --no-modify-path \
    && curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none --no-modify-path \
    && rustup toolchain install --profile minimal --no-self-update \
    && cargo install just --locked --version 1.58.0 \
    && elan toolchain install "$(cat lean-toolchain)" \
    && rm -rf /opt/cargo/registry /opt/cargo/git \
    && chmod -R a+rX /opt

# Build the starter's Lean code exactly as `just setup` does.
FROM tools AS build
COPY . .
RUN just fetch-proof-deps && just build-proofs \
    && mkdir /opt/riscfree-starter/split \
    && mv .lake/packages/mathlib /opt/riscfree-starter/split/mathlib \
    && chmod -R a+rX /opt/riscfree-starter

# The final image: the tools, plus the built `.lake` in separate layers (Mathlib,
# the other packages, and this project's build) so no single layer is too large
# to push or pull reliably.
FROM tools
LABEL org.opencontainers.image.source="https://github.com/CarlKCarlK/riscfree-starter" \
      org.opencontainers.image.description="Prebuilt environment for the riscfree starter: verify compiled Rust with Lean and the Sail RISC-V model" \
      org.opencontainers.image.licenses="MIT OR Apache-2.0"
COPY --from=build /opt/riscfree-starter/split/mathlib /opt/riscfree-starter/lake/packages/mathlib
COPY --from=build /opt/riscfree-starter/build/.lake/packages /opt/riscfree-starter/lake/packages
COPY --from=build /opt/riscfree-starter/build/.lake/build /opt/riscfree-starter/lake/build
COPY --from=build /opt/riscfree-starter/build/infrastructure/RISCFREE_EXPORT.toml /opt/riscfree-starter/RISCFREE_EXPORT.toml
COPY --chmod=755 infrastructure/container/riscfree-prepare /usr/local/bin/riscfree-prepare
# `ubuntu` (uid 1000) is the default user, as on most single-user Linux hosts;
# `docker run --user "$(id -u):$(id -g)"` runs as the host user instead.
USER ubuntu
WORKDIR /workspace
ENTRYPOINT ["/usr/local/bin/riscfree-prepare"]
CMD ["bash"]
