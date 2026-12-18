#!/usr/bin/env bash
# Run in a freshly committed, disposable starter export.
set -euo pipefail

scratch=$1
mkdir -p "$scratch"
spec=proof/Routines/Popcount128/Spec.lean
contract=proof/Riscfree/RV32/CallContract.lean
approvals=proof/Routines/approved-statements.txt
test_symbol=statement_review_test
snapshots=proof/Routines/approval-snapshots/$test_symbol
[[ ! -e "$snapshots" ]]
cp "$spec" "$scratch/spec"
cp "$contract" "$scratch/contract"
cp "$approvals" "$scratch/approvals"
restore() {
    cp "$scratch/spec" "$spec"
    cp "$scratch/contract" "$contract"
    cp "$scratch/approvals" "$approvals"
    if [[ -d "$snapshots" ]]; then
        rm -f -- "$snapshots"/*.json
        rmdir -- "$snapshots"
    fi
}
trap restore EXIT

record=$(just statement-digest popcount128 Routines.Popcount128.Spec)
recorded=$(awk '$1 == "popcount128" { print $1, $2, $3 }' "$approvals")
[[ -n "$recorded" ]]
[[ "$(just statement-digest popcount128)" == "$record" ]]
[[ "$(just statement-digest popcount128 "./$spec")" == "$record" ]]
just statement "$PWD/$spec" > "$scratch/statement"
grep -F 'Routines.Popcount128.Spec' "$scratch/statement"
grep -F 'Explicit form: what an approval covers' "$scratch/statement"
grep -F 'Riscfree.RV32.CallContract' "$scratch/statement"

if just approve-statement popcount128 </dev/null > "$scratch/approval-guard" 2>&1; then
    echo 'approval unexpectedly succeeded without an interactive terminal' >&2
    exit 1
fi
grep -F 'approvals are for people' "$scratch/approval-guard"
if just statement-digest unknown_symbol > "$scratch/unknown-symbol" 2>&1; then
    echo 'a symbol absent from the registry unexpectedly resolved' >&2
    exit 1
fi
grep -F 'expected one registry entry for unknown_symbol' "$scratch/unknown-symbol"

just review-statement popcount128 > "$scratch/legacy"
if [[ "$recorded" == "$record" ]]; then
    grep -F 'The current digest matches the recorded approval.' "$scratch/legacy"
else
    grep -F 'The specification or its dependencies differ from the recorded approval.' "$scratch/legacy"
fi
if [[ ! -d proof/Routines/approval-snapshots/popcount128 ]]; then
    grep -F 'No source snapshot is available for this approval.' "$scratch/legacy"
    grep -F 'Explicit form: what an approval covers' "$scratch/legacy"
fi

# Record an approval for intentionally uncommitted sources. Commit only the
# approval and its snapshot, leaving the Git versions of the sources at 64.
printf '\n-- Shared sources at approval time\n' >> "$contract"
sed -i 's/^def stackBudget : Nat := 64$/def stackBudget : Nat := 128/' "$spec"
RISCFREE_APPROVE_IN_TEST=1 just approve-statement "$test_symbol" "$spec"
git add -- "$approvals" "$snapshots"
git -c user.name=ci -c user.email=ci@localhost commit -q -m 'Record test approval without committing its sources'
git show "HEAD:$spec" | grep -Fx 'def stackBudget : Nat := 64'
git show "HEAD:$contract" | cmp - "$scratch/contract"

just review-statement "$test_symbol" "$spec" > "$scratch/unchanged"
grep -F 'The current digest matches the recorded approval.' "$scratch/unchanged"
grep -F 'No source differences in the reviewed files.' "$scratch/unchanged"

# Exercise review after it has read the approval and before it can read
# the snapshot. Mock only the filesystem boundary, without racing a timer.
PYTHONPATH=infrastructure/scripts python3 -B - "$test_symbol" <<'PYTHON'
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys
from unittest.mock import patch

import review_statement as review

symbol = sys.argv[1]
approval_text = review.APPROVALS.read_text(encoding="utf-8")
record = review.approval_for(approval_text, symbol)
module = record.split()[1]
sources = review.review_sources(review.capture_sources(), module)
assert review.approved_sources(approval_text, record) == sources
(snapshot,) = review.snapshot_directory(symbol).glob("*.json")
contents = snapshot.read_bytes()
checksum = sha256(contents).hexdigest()
rendered = review.inspect_statement("", module, show=True)[2]


def expect_fallback(message, read_snapshot, approvals=approval_text):
    output = StringIO()
    with (patch.object(Path, "read_text", return_value=approvals),
          patch.object(Path, "read_bytes", side_effect=read_snapshot),
          redirect_stdout(output)):
        review.review_changes(record, module, rendered, sources)
    output = output.getvalue()
    assert message in output, output
    assert "Explicit form: what an approval covers" in output, output
    assert "Source changes since approval" not in output, output
    assert "No source differences" not in output, output
    print(message)


expect_fallback("No source snapshot is available", FileNotFoundError)
expect_fallback("snapshot checksum differs", [contents + b"\n"])
wrong_snapshot = json.loads(contents)
wrong_snapshot["approval"] = "unrelated specification " + "0" * 64
wrong_contents = json.dumps(wrong_snapshot).encode("utf-8")
wrong_checksum = sha256(wrong_contents).hexdigest()
expect_fallback("snapshot does not match the recorded approval", [wrong_contents],
                approval_text.replace(checksum, wrong_checksum))
PYTHON

printf '\n-- Shared contract edit after approval\n' >> "$contract"
just review-statement "$test_symbol" "$spec" > "$scratch/shared"
grep -F 'The current digest matches the recorded approval.' "$scratch/shared"
grep -Fx '+-- Shared contract edit after approval' "$scratch/shared"

sed -i 's/^def stackBudget : Nat := 128$/def stackBudget : Nat := 256/' "$spec"
just review-statement "$test_symbol" "$spec" > "$scratch/changed"
grep -Fx -- '-def stackBudget : Nat := 128' "$scratch/changed"
grep -Fx '+def stackBudget : Nat := 256' "$scratch/changed"
grep -F 'The specification or its dependencies differ' "$scratch/changed"

restore
git add -- "$approvals" "$snapshots"
git -c user.name=ci -c user.email=ci@localhost commit -q -m 'Remove test approval and its review snapshot'
git diff --exit-code HEAD --
