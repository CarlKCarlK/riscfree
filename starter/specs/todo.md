# To do

- TODO Clean up the repository's top level again. It now holds `.devcontainer/`,
  `.github/`, `.dockerignore`, `.gitignore`, `AGENTS.md`, `LICENSE-APACHE`,
  `LICENSE-MIT`, `README.md`, `docs/`, `infrastructure/`, `justfile`,
  `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `proof/`,
  `src/`, `tests/`, `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, and
  `specs/`. See which can move under
  `infrastructure/` (or elsewhere) without breaking the tools that look for
  them at the root, so that readers see mainly where to start, the Rust code,
  and the proofs.
