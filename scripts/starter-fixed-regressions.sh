#!/usr/bin/env bash
# Use only in a disposable, clean standalone export with human approval.
set -euo pipefail

export_directory=${1:?pass the directory of a disposable starter export}
scratch=${2:?pass a scratch directory for regression logs}
source_directory=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
patch=$source_directory/fixtures/starter-popcount128-fixed-constants.patch
mkdir -p "$scratch"
scratch=$(cd -- "$scratch" && pwd)
cd -- "$export_directory" || exit 1

approval_path=proof/Routines/approved-statements.txt
cp "$approval_path" "$scratch/approval"
cp src/lib.rs "$scratch/original-rust"
cp tests/integration.rs "$scratch/original-tests"
active_patch=
editing_wrong=
restore() {
    if [[ -n "$active_patch" ]]; then
        git apply --reverse "$patch" || return
        active_patch=
    fi
    if [[ -n "$editing_wrong" ]]; then
        cp "$scratch/original-rust" src/lib.rs || return
        cp "$scratch/original-tests" tests/integration.rs || return
        editing_wrong=
    fi
}
trap restore EXIT

git apply --check "$patch"
git apply "$patch"
active_patch=1
just verify
cmp "$approval_path" "$scratch/approval"
restore

editing_wrong=1
sed -i '/    let mut total = 0u8;/i\    if *words == [222; 4] { return 0; }' src/lib.rs
sed -i 's/; 6] = \[/; 7] = [/; /    (\[0, 0, 0, 0\], 0),/a\    ([222; 4], 24),' tests/integration.rs
if just emulate > "$scratch/four-222.log" 2>&1; then
    printf '%s\n' 'the incorrect four-222 implementation passed QEMU' >&2
    exit 1
fi
grep -F 'popcount128([0x000000de, 0x000000de, 0x000000de, 0x000000de]) = 0' "$scratch/four-222.log"
grep -F 'right: 24' "$scratch/four-222.log"
if just prove > "$scratch/unmatched-image.log" 2>&1; then
    printf '%s\n' 'the fixed-image verifier accepted the incorrect replacement' >&2
    exit 1
fi
grep -E -e 'fixed entry address differs' -e 'fixed text range differs' -e 'presence of a constant pool' \
    -e 'bytes differ from the Lean proof' "$scratch/unmatched-image.log"
cmp "$approval_path" "$scratch/approval"
