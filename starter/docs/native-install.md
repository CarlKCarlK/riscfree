# Native installation

The prebuilt container in the [README](../README.md) is the quickest way to
start. This page installs the same pinned tools directly instead, and
builds everything from source (except Mathlib's official precompiled
cache), which [assurance.md](assurance.md) describes as the most
independent check.

The starter needs Rust, Lean, Python 3, QEMU, and a few build tools. These
instructions have been tested on x86-64 Ubuntu, including Ubuntu under WSL 2.
Other Linux distributions should work with equivalent packages. macOS and
native Windows are untested (the recipes use `bash` 4 and GNU `time`); on
Windows, use WSL 2. The steps are safe on an everyday development machine:
they install only what is missing, and change no global Rust or Lean
defaults.

1. Install the system packages (on Debian or Ubuntu):

   ```bash
   sudo apt-get update
   sudo apt-get install -y git curl ca-certificates build-essential \
       python3 binutils time procps util-linux qemu-system-misc
   ```

2. Install the Rust and Lean toolchain managers, if you do not have them:

   ```bash
   if ! command -v rustup >/dev/null; then
       curl -fsSL https://sh.rustup.rs | sh -s -- -y --default-toolchain none
   fi
   if ! command -v elan >/dev/null; then
       curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
   fi
   export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
   ```

3. Clone the repository into your Linux home directory and change into it.
   (Under WSL 2, avoid `/mnt/c`, which is much slower.) To keep your work in
   your own GitHub repository, first make a copy with GitHub's
   **Use this template** button and clone that instead.

   ```bash
   cd ~
   git clone https://github.com/CarlKCarlK/riscfree-starter.git
   cd riscfree-starter
   ```

4. From inside the repository, install the pinned Rust toolchain, and `just`
   if you do not have it. `rust-toolchain.toml` and `lean-toolchain` select
   Rust 1.100.1 (with the RV32 targets and `llvm-tools`) and Lean 4.28.0-rc1
   for this directory only, so these commands fail with "no default is
   configured" if run anywhere else.

   ```bash
   rustup toolchain install --profile minimal --no-self-update
   if ! command -v just >/dev/null; then
       cargo install just --locked --version 1.58.0
   fi
   ```

   If `just --version` reports a version older than 1.58, run the
   `cargo install` line anyway. Lean's toolchain installs itself on first use.

5. Build and check the infrastructure:

   ```bash
   just setup
   ```

   Then check everything, including the `popcount128` proof:

   ```bash
   just verify
   ```

Allow 16 GB of memory for the first `just setup`, which downloads Mathlib's
precompiled cache and builds the Sail model, Pico FV, and the shared RV32
proofs (about 30 minutes); later commands take a few minutes and need about
12 GB. Allow about 25 GB of free disk space for the toolchains, Mathlib's
downloaded cache, the compiled libraries in `.lake`, and working space.

`just kernel-check` then replays every proof through Lean's kernel, using as
many parallel replays as memory allows.
