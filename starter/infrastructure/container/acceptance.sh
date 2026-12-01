#!/usr/bin/env bash
# Acceptance tests of a starter image, as a reader would use it.
#
# Usage: infrastructure/container/acceptance.sh <image> <work directory>
#
# Run from the repository root of a starter checkout, on a host with Git and a
# container engine: Docker by default, or WSL Containers from a WSL distribution
# with ENGINE=wslc.exe (the clone is then mounted through its Windows path).
# It clones the checkout, runs the container as the host user, and checks that:
#   1. `just verify` passes on a fresh clone (timed, including copying the
#      prebuilt Lean build into the clone; the image is already pulled);
#   2. every file the container created belongs to the host user;
#   3. editing the Rust function makes `just prove` reject the linked bytes;
#   4. editing the approved statement makes `just prove` demand a new
#      approval, and approving it makes `just prove` pass again;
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

engine=${ENGINE:-docker}
mount_source=$reader
if [[ "$engine" == *wslc* ]]; then
    mount_source=$(wslpath -w "$reader")
fi
run() {
    "$engine" run --rm --user "$(id -u):$(id -g)" -v "$mount_source:/workspace" "$image" "$@"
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

# 1. A fresh clone, then `just verify`.
start=$(date +%s)
git clone -q "$source" "$reader"
run just verify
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
sed -i 's|for word in words {|for word in words.iter().rev() {|' "$reader/routines/src/lib.rs"
git -C "$reader" diff --quiet -- routines && { echo "acceptance: the Rust edit did not apply" >&2; exit 1; }
expect_failure "bytes differ from the Lean proof" "an edited Rust function" just prove
git -C "$reader" checkout -q -- routines
echo "| Editing the Rust function invalidates its verification | yes |" >> "$summary"

# 4. A changed statement needs a new approval; approving it restores success.
spec="$reader/proof/Routines/Popcount128/Spec.lean"
sed -i 's|^  image : CodeImage instructions base machine$|&\n  extra : True := trivial|' "$spec"
grep -q '^  extra : True := trivial$' "$spec" || { echo "acceptance: the statement edit did not apply" >&2; exit 1; }
expect_failure "changed since a reviewer approved it" "an edited statement" just prove
run just approve-statement Routines.Popcount128.Spec
run just prove
git -C "$reader" checkout -q -- proof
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
