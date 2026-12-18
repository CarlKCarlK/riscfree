#!/usr/bin/env bash
# Run `lake build --rehash ARGUMENTS...` while holding a lock. With `-q` first,
# run `lake -q build --rehash ARGUMENTS...`.
#
# `--rehash` hashes every artifact from its bytes instead of trusting its
# `.hash` file, so no stale artifact can pass. It also rewrites each `.hash`
# file, without replacing it atomically, even with `--no-build`. Checks that
# run at the same time therefore take turns here. Worktrees that share their
# packages through a link share the lock too: it is in the package directory,
# or, if that is read-only, named after its real path in the temporary
# directory. Other Lake commands do not take it.
set -euo pipefail
mkdir -p .lake
lock=.lake/rehash.lock
if [[ -d .lake/packages ]]; then
    lock=.lake/packages/.riscfree-rehash.lock
    if ! { : >> "$lock"; } 2> /dev/null; then
        shared=$(realpath .lake/packages | sha256sum | cut -c 1-16)
        lock="${TMPDIR:-/tmp}/riscfree-rehash-$shared.lock"
    fi
fi
quiet=()
if [[ "${1:-}" == -q ]]; then quiet=(-q); shift; fi
exec flock "$lock" lake "${quiet[@]}" build --rehash "$@"
