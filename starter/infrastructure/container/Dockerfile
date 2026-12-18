# syntax=docker/dockerfile:1
#
# The riscfree starter's prebuilt environment: the pinned Rust and Lean
# toolchains, `just`, QEMU, and the starter's Lean build (Mathlib, the Sail
# model, Pico FV, `proof/Riscfree/`, and the `popcount128` proof), built from
# this checkout. Build it from the repository root:
#
#     docker build -f infrastructure/container/Dockerfile -t riscfree-starter .
#
# A reader's checkout is mounted at run time. `riscfree-prepare` links the
# prebuilt `.lake/packages` directly from this image (using container
# copy-on-write if modified) and copies only the starter's `.lake/build` into
# the checkout on first use. Lake's traces then decide what may be reused.
# docs/assurance.md explains what this means for trust.

# Ubuntu 24.04, pinned by the digest of its multi-architecture index.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b AS tools
ARG DEBIAN_FRONTEND=noninteractive
# `bubblewrap` lets coding agents that sandbox their commands with it (such as
# Codex) run in the container; the image includes no agent itself.
RUN apt-get update \
    && apt-get install -y --no-install-recommends git curl ca-certificates build-essential \
        python3 binutils time procps util-linux qemu-system-misc bubblewrap \
    && rm -rf /var/lib/apt/lists/*
# The toolchains live under /opt, so the container can run as any user ID
# (`docker run --user`, or the ID that Dev Containers chooses). elan and rustup
# write their settings files even when only running a toolchain, so their
# directories are writable by every user; the container has a single user, so
# this grants nothing beyond it. Cargo keeps its per-user state in $HOME/.cargo,
# which `riscfree-prepare` makes sure is writable.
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
    && elan show && rustup show \
    && chmod -R a+rX /opt && chmod -R a+rwX /opt/elan /opt/rustup

# The shared infrastructure first: Mathlib's official cache, then the Sail
# model, Pico FV, and `proof/Riscfree/`, from only the files they depend on, so
# that later edits (a routine's proof, the documentation) reuse these layers.
FROM tools AS infrastructure
COPY lakefile.toml lake-manifest.json ./
RUN lake --no-ansi env true \
    && for attempt in 1 2 3; do \
         MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get Mathlib && break; \
         [ "$attempt" = 3 ] && exit 1; \
       done
COPY proof/Riscfree proof/Riscfree
RUN modules=$(find proof/Riscfree -name '*.lean' | sed -e 's|^proof/||' -e 's|\.lean$||' -e 's|/|.|g') \
    && lake build $modules

# Then everything else, exactly as `just setup` does; Lake reuses what is built.
# Make `.lake/packages` writable in this discarded build stage so `COPY --from=build`
# writes it once into the final image without a copy-up layer, allowing any container
# user ID to run `lake build --rehash` via container copy-on-write.
FROM infrastructure AS build
COPY . .
RUN just fetch-proof-deps && just build-proofs \
    && chmod -R a+rwX /opt/riscfree-starter/build/.lake/packages \
    && chmod -R a+rX /opt/riscfree-starter/build/.lake/build /opt/riscfree-starter/build/infrastructure

# The final image: the tools, plus the built `.lake` in two layers, the packages
# (Mathlib, the Sail model, Pico FV; under 3 GB compressed) and this project's build.
FROM tools
LABEL org.opencontainers.image.source="https://github.com/CarlKCarlK/riscfree-starter" \
      org.opencontainers.image.description="Prebuilt environment for the riscfree starter: verify compiled Rust with Lean and the Sail RISC-V model" \
      org.opencontainers.image.licenses="MIT OR Apache-2.0"
# `rustfmt` and Clippy for the pinned toolchain, which `rust-toolchain.toml` in
# this working directory selects. They are added here, not in `tools`, so that
# adding them does not rebuild the Lean layers built on `tools`. Only touch
# `/opt/rustup` here so `/opt/elan` is not copied up into a second layer.
RUN export CARGO_HOME=/opt/cargo \
    && rustup component add rustfmt clippy \
    && rustup which rustfmt && rustup which clippy-driver \
    && chmod -R a+rwX /opt/rustup
COPY --from=build /opt/riscfree-starter/build/.lake/packages /opt/riscfree-starter/lake/packages
COPY --from=build /opt/riscfree-starter/build/.lake/build /opt/riscfree-starter/lake/build
# Register only the exact prebuilt Lean dependency directories as Git safe
# directories so Lake can inspect their pinned commits under any container UID
# without disabling Git's ownership checks elsewhere.
RUN for dir in /opt/riscfree-starter/lake/packages/*; do \
      [ -d "$dir/.git" ] && git config --system --add safe.directory "$dir"; \
    done
COPY --from=build /opt/riscfree-starter/build/infrastructure/RISCFREE_EXPORT.toml /opt/riscfree-starter/RISCFREE_EXPORT.toml
COPY --chmod=755 infrastructure/container/riscfree-prepare /usr/local/bin/riscfree-prepare
# The experiment catalog and `riscfree-experiment`, which creates an experiment
# workspace in a new volume (see docs/experiments.md). Proof-free bundles are
# downloaded from the release; the image holds no solved experiment.
COPY infrastructure/experiments.json /opt/riscfree-starter/experiments.json
COPY --chmod=755 infrastructure/scripts/select_experiment.py /usr/local/bin/riscfree-experiment
# A prompt that shows you are in the container (see prompt.sh), and a
# `/workspace` that the default user owns, so a new volume mounted there (as
# the WSL Containers guide does) starts out writable.
COPY infrastructure/container/prompt.sh /etc/riscfree-prompt.sh
RUN echo '. /etc/riscfree-prompt.sh' >> /etc/bash.bashrc \
    && mkdir -p /workspace && chown ubuntu:ubuntu /workspace \
    && install -d -m 0700 -o ubuntu -g ubuntu /home/ubuntu/.codex
# `ubuntu` (uid 1000) is the default user, as on most single-user Linux hosts;
# `docker run --user "$(id -u):$(id -g)"` runs as the host user instead.
USER ubuntu
WORKDIR /workspace
ENTRYPOINT ["/usr/local/bin/riscfree-prepare"]
CMD ["bash"]
# Dev container metadata (https://containers.dev): editors that read it run as
# `ubuntu` and install Lean's and Rust's VS Code extensions. Last, so that
# changing it rebuilds no layer.
LABEL devcontainer.metadata='[{"remoteUser": "ubuntu", "customizations": {"vscode": {"extensions": ["leanprover.lean4", "rust-lang.rust-analyzer"]}}}]'
