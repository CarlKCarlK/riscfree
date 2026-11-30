# syntax=docker/dockerfile:1
#
# The riscfree starter's prebuilt environment: the pinned Rust and Lean
# toolchains, `just`, QEMU, and the shared Lean infrastructure (Mathlib, the
# Sail model, Pico FV, and `proof/Riscfree/`), built from this checkout.
# It holds no routine proof. Build it from the repository root:
#
#     docker build -f infrastructure/container/Dockerfile -t riscfree-starter .
#
# The reader's checkout is mounted at run time; `riscfree-prepare` copies the
# prebuilt `.lake` into it on first use, and Lake's traces decide what may be
# reused. TODO: pin the base image by digest before publishing.

FROM ubuntu:24.04 AS tools
ARG DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
    && apt-get install -y --no-install-recommends git curl ca-certificates build-essential \
        python3 binutils time qemu-system-misc \
    && rm -rf /var/lib/apt/lists/* \
    && install -d -o ubuntu -g ubuntu /opt/riscfree-starter
# `ubuntu` (uid 1000) is the image's own user, which matches most single-user
# Linux hosts and Dev Containers' default.
USER ubuntu
ENV PATH=/home/ubuntu/.cargo/bin:/home/ubuntu/.elan/bin:$PATH
WORKDIR /opt/riscfree-starter/build
COPY --chown=ubuntu:ubuntu rust-toolchain.toml lean-toolchain ./
RUN curl -fsSL https://sh.rustup.rs | sh -s -- -y --default-toolchain none --profile minimal --no-modify-path \
    && curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none --no-modify-path \
    && rustup toolchain install --profile minimal --no-self-update \
    && cargo install just --locked --version 1.58.0 \
    && elan toolchain install "$(cat lean-toolchain)" \
    && rm -rf /home/ubuntu/.cargo/registry

# Build the shared Lean infrastructure exactly as `just setup` does.
FROM tools AS build
COPY --chown=ubuntu:ubuntu . .
RUN just fetch-proof-deps && just build-proofs \
    && mkdir /opt/riscfree-starter/split \
    && mv .lake/packages/mathlib /opt/riscfree-starter/split/mathlib

# The final image: the tools, plus the built `.lake` in separate layers (Mathlib,
# the other packages, and this project's build) so no single layer is too large
# to push or pull reliably.
FROM tools
COPY --from=build --chown=ubuntu:ubuntu /opt/riscfree-starter/split/mathlib /opt/riscfree-starter/lake/packages/mathlib
COPY --from=build --chown=ubuntu:ubuntu /opt/riscfree-starter/build/.lake/packages /opt/riscfree-starter/lake/packages
COPY --from=build --chown=ubuntu:ubuntu /opt/riscfree-starter/build/.lake/build /opt/riscfree-starter/lake/build
COPY --from=build --chown=ubuntu:ubuntu /opt/riscfree-starter/build/infrastructure/RISCFREE_EXPORT.toml /opt/riscfree-starter/RISCFREE_EXPORT.toml
COPY --chmod=755 infrastructure/container/riscfree-prepare /usr/local/bin/riscfree-prepare
WORKDIR /workspace
ENTRYPOINT ["/usr/local/bin/riscfree-prepare"]
CMD ["bash"]
