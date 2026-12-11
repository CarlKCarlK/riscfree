#!/usr/bin/env bash
# Acceptance tests of a starter image, as a reader would use it.
#
# Usage: infrastructure/container/acceptance.sh <image> <work directory> [docker|wslc]
#
# Run from the repository root of a starter checkout with Git and the selected
# container engine. Docker uses a host checkout; WSL Containers uses a volume.
# The suite runs the container as the host user and checks that the default development user has a private, writable agent state
# directory in the image and in a mounted home. It then checks that:
#   1. `just verify` passes on a fresh clone (timed, including copying the
#      prebuilt Lean build into the clone; the image is already pulled);
#   1a. rustfmt and Clippy of the pinned toolchain work offline;
#   2. every file the container created belongs to the host user;
#   3. editing the Rust function makes `just prove` reject the linked bytes;
#   4. editing an approved definition makes `just prove` demand a new approval;
#   5. after `just reset-proof popcount128`, `just setup` and `just emulate`
#      pass and `just prove` rejects the unproved routine.
# It writes a Markdown summary to <work directory>/summary.md.
set -euo pipefail

image=$1
work=$2
engine=${3:-docker}
source=$(pwd)
rm -rf "$work"
mkdir -p "$work"
reader="$work/reader"
summary="$work/summary.md"
log="$work/log"

owner="$(id -u):$(id -g)"
case "$engine" in
    docker)
        cli=docker
        workspace=(-v "$reader:/workspace")
        ;;
    wslc)
        cli="${RISCFREE_CONTAINER_CLI:-$source/infrastructure/container/wslc.sh}"
        volume="riscfree-acceptance-$(cat /proc/sys/kernel/random/uuid)"
        workspace=(-v "$volume:/workspace" -w /workspace/riscfree-starter)
        trap '"$cli" volume rm "$volume" < /dev/null >/dev/null 2>&1 || true' EXIT
        ;;
    *) echo "acceptance: unknown container engine $engine" >&2; exit 2 ;;
esac

# Acceptance runs offline: every container has no network, so a step that
# needs a download fails here rather than passing on a connected machine.
container() {
    if [[ "$engine" == wslc ]]; then
        # The Windows CLI prints CRLF, including for Linux console output.
        "$cli" run --pull never --network none "$@" | tr -d '\r'
    else
        "$cli" run --network none "$@"
    fi
}

run() {
    container --rm --user "$owner" "${workspace[@]}" "$image" "$@"
}

reader_command() {
    if [[ "$engine" == wslc ]]; then
        run "$@"
    else
        (cd "$reader" && "$@")
    fi
}

expect_failure() {
    local reason=$1 what=$2
    shift 2
    if run "$@" > "$log" 2>&1; then
        cat "$log"
        echo "acceptance: $what was accepted, but must be rejected" >&2
        exit 1
    fi
    if ! grep -qF "$reason" "$log"; then
        cat "$log"
        echo "acceptance: $what was rejected for an unexpected reason" >&2
        exit 1
    fi
    echo "acceptance: $what was rejected as expected"
}

check_development_home='
    test "$(id -un)" = ubuntu
    test "$HOME" = /home/ubuntu
    test -d "$HOME/.codex"
    test -w "$HOME/.codex"
    test "$(stat -c "%a %u %g" "$HOME/.codex")" = "700 $(id -u) $(id -g)"
'
# Bypass startup for the baked-in directory, then use startup with a fresh mount.
container --rm --entrypoint sh "$image" -ec "$check_development_home"
container --rm --tmpfs /home/ubuntu:uid=1000,gid=1000,mode=0700 \
    "$image" sh -ec "$check_development_home"
echo "| Private agent state directory writable by the development user | yes |" >> "$summary"

# 1. A fresh clone, then verification with startup already out of the way,
# as when a reader clones inside a running container.
start=$(date +%s)
if [[ "$engine" == wslc ]]; then
    "$cli" clone-volume "$source" "$volume" "$image" "$owner"
else
    git clone -q "$source" "$reader"
fi
verify_output="$work/verify-output.log"
container --rm --user "$owner" "${workspace[@]}" --entrypoint sh "$image" -ec '
    if [ ! -w "${HOME:-/}" ]; then
        HOME=$(mktemp -d)
        export HOME
    fi
    just verify
    test -L .lake/packages
    test "$(readlink .lake/packages)" = /opt/riscfree-starter/lake/packages
    grep -Fq "Linking prebuilt Lean packages" target/checks/logs/verify.*/cache-seed.log
' 2>&1 | tee "$verify_output"
grep -Fq 'Linking prebuilt Lean packages and copying starter build (about 550 MB).' "$verify_output"
grep -Eq '^Prepared prebuilt Lean libraries in [0-9]+ s\.$' "$verify_output"
grep -Eq '^PASS QEMU tests[[:blank:]]+[0-9]+\.[0-9]{3} s$' "$verify_output"
grep -q '^verify: PASS' "$verify_output"
if grep -q ': rejected as expected$' "$verify_output"; then
    echo "acceptance: default verification printed individual negative tests" >&2
    exit 1
fi
verify_seconds=$(( $(date +%s) - start ))
echo "| Fresh clone to \`just verify\` passing (image already pulled) | $verify_seconds s |" >> "$summary"

# rustfmt and Clippy are installed for the pinned toolchain. Without a
# network, rustup cannot download them on demand, so this checks the image.
container --rm --user "$owner" "${workspace[@]}" "$image" sh -ec '
    channel=$(sed -n "s/^channel = \"\(.*\)\"$/\1/p" rust-toolchain.toml)
    for component in rustfmt clippy; do
        rustup component list --installed | grep -qx "$component-.*"
    done
    for tool in rustfmt clippy-driver; do
        case "$(rustup which "$tool")" in
            */toolchains/"$channel"-*/bin/"$tool") ;;
            *) echo "acceptance: $tool is not from the pinned toolchain $channel" >&2; exit 1 ;;
        esac
    done
    rustfmt --version
    cargo fmt --version
    cargo clippy --version
'
echo "| rustfmt and Clippy for the pinned toolchain, offline | yes |" >> "$summary"

# 2. Ownership: the container ran as the host user.
foreign=$(reader_command find . ! -user "$(id -u)" -print -quit)
if [[ -n "$foreign" ]]; then
    echo "acceptance: files not owned by the host user:" >&2
    echo "$foreign" >&2
    exit 1
fi
echo "| Created files owned by the host user (uid $(id -u)) | yes |" >> "$summary"

# 3. A changed Rust function no longer matches the proof.
reader_command sed -i 's/^    total$/    total + 1/' src/lib.rs
reader_command git diff --quiet -- src && { echo "acceptance: the Rust edit did not apply" >&2; exit 1; }
expect_failure "bytes differ from the Lean proof" "an edited Rust function" just prove
reader_command git restore -- src
echo "| Editing the Rust function invalidates its verification | yes |" >> "$summary"

# 4. A changed statement needs a new approval. Older exact revisions
# used the inline check before the shared script was added.
if [[ -f infrastructure/scripts/check_statement_edit.sh ]]; then
    run bash infrastructure/scripts/check_statement_edit.sh
else
    spec="proof/Routines/Popcount128/Spec.lean"
    approved_digest=$(run just statement-digest popcount128 Routines.Popcount128.Spec)
    reader_command sed -i 's/^def stackBudget : Nat := 64$/def stackBudget : Nat := 128/' "$spec"
    reader_command grep -qx 'def stackBudget : Nat := 128' "$spec" || { echo "acceptance: the statement edit did not apply" >&2; exit 1; }
    edited_digest=$(run just statement-digest popcount128 Routines.Popcount128.Spec)
    [[ "$edited_digest" != "$approved_digest" ]] || { echo "acceptance: the statement edit did not change the digest" >&2; exit 1; }
    expect_failure "approved statement or digest differs" "an edited statement" just prove
    reader_command git restore -- proof/Routines/Popcount128/Spec.lean
fi
echo "| Editing the statement requires a new approval | yes |" >> "$summary"

# 5. Resetting the proof leaves the infrastructure working.
run just reset-proof popcount128
run just setup > "$log" 2>&1 || { cat "$log"; exit 1; }
grep -qF 'setup: not verified yet: popcount128.' "$log"
run just emulate
expect_failure '`popcount128` is not verified yet' "the reset routine" just prove
reader_command git restore proof
echo "| After \`just reset-proof\`: setup and emulate pass, prove rejects the routine | yes |" >> "$summary"

run just prove
if [[ "$engine" == wslc ]]; then
    start=$(date +%s)
    run just verify 2>&1 | tee "$work/warm-verify-output.log"
    if grep -Eq '^(Copying|Copied|Linking|Prepared) prebuilt Lean libraries' "$work/warm-verify-output.log"; then
        echo "acceptance: a warm cache printed copy progress" >&2
        exit 1
    fi
    echo "| Warm checkout to just verify passing | $(( $(date +%s) - start )) s |" >> "$summary"
    "$cli" volume rm "$volume" < /dev/null
    trap - EXIT
fi
echo "acceptance: all checks passed"
