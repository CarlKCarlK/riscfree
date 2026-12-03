#!/usr/bin/env bash
# Exercise the approval gate in a disposable, approved starter export.
set -euo pipefail

spec=proof/Routines/Popcount128/Spec.lean
record=$(just statement-digest popcount128 Routines.Popcount128.Spec)
if ! grep -qxF "$record" proof/Routines/approved-statements.txt; then
    echo "the unedited statement needs a current approval before this regression can run" >&2
    exit 1
fi

scratch=$(mktemp -d)
cp "$spec" "$scratch/original"
trap 'cp "$scratch/original" "$spec" && rm -r "$scratch"' EXIT

# Changing the reviewed budget leaves the concrete zero-byte bound valid.
grep -qxF 'def stackBudget : Nat := 64' "$spec"
sed -i 's/^def stackBudget : Nat := 64$/def stackBudget : Nat := 128/' "$spec"
edited_record=$(just statement-digest popcount128 Routines.Popcount128.Spec)
if [[ "$edited_record" == "$record" ]]; then
    echo "the specification edit did not change the digest" >&2
    exit 1
fi
if just prove > "$scratch/rejection.log" 2>&1; then
    cat "$scratch/rejection.log"
    echo "just prove accepted an edited statement" >&2
    exit 1
fi
grep -F 'approved statement or digest differs' "$scratch/rejection.log" ||
    { cat "$scratch/rejection.log"; exit 1; }
