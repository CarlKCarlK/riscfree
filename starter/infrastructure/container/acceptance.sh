#!/usr/bin/env bash
# Acceptance tests of a starter image, as a reader would use it.
#
# Usage: infrastructure/container/acceptance.sh <image> <work directory>
#
# Run from the repository root of a starter checkout, on a host with Docker
# and Git. It clones the checkout, runs the container as the host user, and
# checks that the default development user has a private, writable agent state
# directory in the image and in a mounted home. It then checks that:
#   1. `just verify` passes on a fresh clone (timed, including copying the
#      prebuilt Lean build into the clone; the image is already pulled);
#   2. every file the container created belongs to the host user;
#   3. editing the Rust function makes `just prove` reject the linked bytes;
#   4. editing an approved premise makes `just prove` demand a new approval;
#   5. after `just reset-proof popcount128`, `just setup` and `just emulate`
#      pass and `just prove` rejects the unproved routine.
# It writes a Markdown summary to <work directory>/summary.md.
set -euo pipefail

image=$1
work=$2
source=$(pwd)
rm -rf "$work"
mkdir -p "$work"
reader="$work/reader"
summary="$work/summary.md"
log="$work/log"

run() {
    docker run --rm --user "$(id -u):$(id -g)" -v "$reader:/workspace" "$image" "$@"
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
docker run --rm --entrypoint sh "$image" -ec "$check_development_home"
docker run --rm --tmpfs /home/ubuntu:uid=1000,gid=1000,mode=0700 \
    "$image" sh -ec "$check_development_home"
echo "| Private agent state directory writable by the development user | yes |" >> "$summary"

# 1. A fresh clone, then `just verify`.
start=$(date +%s)
git clone -q "$source" "$reader"
verify_output="$work/verify-output.log"
run just verify | tee "$verify_output"
grep -q '^PASS QEMU tests$' "$verify_output"
grep -q '^verify: PASS' "$verify_output"
if grep -q ': rejected as expected$' "$verify_output"; then
    echo "acceptance: default verification printed individual negative tests" >&2
    exit 1
fi
verify_seconds=$(( $(date +%s) - start ))
echo "| Fresh clone to \`just verify\` passing (image already pulled) | $verify_seconds s |" >> "$summary"

# 2. Ownership: the container ran as the host user.
foreign=$(find "$reader" ! -user "$(id -u)" | head -n 5)
if [[ -n "$foreign" ]]; then
    echo "acceptance: files not owned by the host user:" >&2
    echo "$foreign" >&2
    exit 1
fi
echo "| Created files owned by the host user (uid $(id -u)) | yes |" >> "$summary"

# 3. A changed Rust function no longer matches the proof.
sed -i 's|    total as u8|    (total + 1) as u8|' "$reader/src/lib.rs"
git -C "$reader" diff --quiet -- src && { echo "acceptance: the Rust edit did not apply" >&2; exit 1; }
expect_failure "bytes differ from the Lean proof" "an edited Rust function" just prove
git -C "$reader" checkout -q -- src
echo "| Editing the Rust function invalidates its verification | yes |" >> "$summary"

# 4. A changed statement needs a new approval.
spec="$reader/proof/Routines/Popcount128/Spec.lean"
sed -i '/^  entry : CallEntry /a\  extra : True := trivial' "$spec"
grep -q '^  extra : True := trivial$' "$spec" || { echo "acceptance: the statement edit did not apply" >&2; exit 1; }
expect_failure "approved statement or digest differs" "an edited statement" just prove
git -C "$reader" restore -- proof/Routines/Popcount128/Spec.lean
echo "| Editing the statement requires a new approval | yes |" >> "$summary"

# 5. Resetting the proof leaves the infrastructure working.
run just reset-proof popcount128
run just setup > "$log" 2>&1 || { cat "$log"; exit 1; }
grep -qF 'setup: not verified yet: popcount128.' "$log"
run just emulate
expect_failure '`popcount128` is not verified yet' "the reset routine" just prove
git -C "$reader" restore proof
echo "| After \`just reset-proof\`: setup and emulate pass, prove rejects the routine | yes |" >> "$summary"

run just prove
echo "acceptance: all checks passed"
