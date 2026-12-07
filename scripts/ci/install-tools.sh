#!/usr/bin/env bash
# Install the pinned Rust toolchain and `just` on a GitHub-hosted Ubuntu
# runner, and with `--lean` also elan, which installs the pinned Lean
# toolchain on first use. Shared by riscfree's and the starter's workflows.
set -euo pipefail

lean=false
case "${1:-}" in
    "") ;;
    --lean) lean=true ;;
    *) echo "usage: $0 [--lean]" >&2; exit 2 ;;
esac

rustup toolchain install --profile minimal --no-self-update
rustc --version

archive="$RUNNER_TEMP/just-1.58.0.tar.gz"
curl -fsSL -o "$archive" https://github.com/casey/just/releases/download/1.58.0/just-1.58.0-x86_64-unknown-linux-musl.tar.gz
echo "4a5cc2f53e6f0f8c59092a6cc38291eb729d46a7dd95d3ae582008881b84931d  $archive" | sha256sum --check
tar -xzf "$archive" -C "$RUNNER_TEMP" just
echo "$RUNNER_TEMP" >> "$GITHUB_PATH"

if [[ "$lean" == true ]]; then
    curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none --no-modify-path
    echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
fi
