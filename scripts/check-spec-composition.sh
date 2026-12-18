#!/usr/bin/env bash
# Regression test for `proof/Riscfree/Spec/`, `proof/Routines/Composition/`,
# `just check-specs`, statement-review display ordering, and approval digests.
#
# Run inside a disposable starter checkout whose `.lake` is already seeded,
# passing the path to `scripts/fixtures/spec-composition`.
set -euo pipefail

fixture=$(realpath "${1:?usage: check-spec-composition.sh <fixture-dir>}")
approvals=proof/Routines/approved-statements.txt
mkdir -p target

echo "=== 1. Record the current popcount128 digest for comparison ==="
popcount_record=$(just statement-digest popcount128 Routines.Popcount128.Spec)
cp "$approvals" target/spec-composition-original-approvals
trap 'cp target/spec-composition-original-approvals "$approvals"' EXIT

echo "=== 2. Baseline just check-specs passes ==="
just check-specs

echo "=== 3. Replace src/lib.rs without reconciling obsolete registrations/approvals ==="
cat > src/lib.rs <<'RUST'
#![no_std]
#[unsafe(no_mangle)]
pub extern "C" fn cell_init(ptr: *mut u32, value: u32) {
    unsafe { ptr.write(value) }
}
#[unsafe(no_mangle)]
pub extern "C" fn cell_inc(ptr: *mut u32) -> u32 {
    unsafe {
        let next = ptr.read().wrapping_add(1);
        ptr.write(next);
        next
    }
}
RUST

cp -r "$fixture/proof/." proof/

echo "=== 4. just check-specs passes on multi-routine shared spec + composition ==="
just check-specs

bash infrastructure/scripts/lake_rehash.sh +Routines.CellCompositionProof

echo "=== 5. Statement review display order: Spec -> Riscfree.Spec.* -> Riscfree.RV32.* ==="
just statement proof/Routines/CellInit/Spec.lean > target/cell-init-statement.txt
python3 - target/cell-init-statement.txt <<'PY'
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text(encoding="utf-8")
i_spec = text.index("━━ module Routines.CellInit.Spec ━━")
i_shared = text.index("━━ module Riscfree.Spec.Cell ━━")
i_contract = text.index("━━ module Riscfree.RV32.CallContract ━━")
assert i_spec < i_shared < i_contract, (i_spec, i_shared, i_contract)
print("PASS: display order Routines.CellInit.Spec -> Riscfree.Spec.Cell -> Riscfree.RV32.CallContract")
PY

echo "=== 6. Shared Riscfree.Spec.* enters digest and invalidates on edit ==="
before_digest=$(just statement-digest cell_init proof/Routines/CellInit/Spec.lean)
RISCFREE_APPROVE_IN_TEST=1 just approve-statement cell_init proof/Routines/CellInit/Spec.lean
sed -i 's/ptr.toNat + 4 < 2 \^ 32/ptr.toNat + 8 < 2 ^ 32/' proof/Riscfree/Spec/Cell.lean
after_digest=$(just statement-digest cell_init proof/Routines/CellInit/Spec.lean)
test "$before_digest" != "$after_digest"
# Unrelated popcount128 digest must remain unchanged.
test "$(just statement-digest popcount128 Routines.Popcount128.Spec)" = "$popcount_record"
echo "PASS: shared spec edit invalidated cell_init digest without affecting popcount128"
sed -i 's/ptr.toNat + 8 < 2 \^ 32/ptr.toNat + 4 < 2 ^ 32/' proof/Riscfree/Spec/Cell.lean

echo "=== 7. Forbidden import in Riscfree.Spec.* is rejected ==="
sed -i '1i import Memory.Move' proof/Riscfree/Spec/Cell.lean
if just check-specs > target/forbidden-import.log 2>&1; then
    echo "FAIL: forbidden Memory.Move import in Riscfree.Spec.Cell was accepted" >&2
    exit 1
fi
grep -F "outside every approval closure (Memory)" target/forbidden-import.log
sed -i '1d' proof/Riscfree/Spec/Cell.lean
echo "PASS: forbidden Memory.Move import rejected"

echo "=== 8. Invalid composition claim is rejected ==="
cp "$fixture/InvalidComposition.lean" proof/Routines/Composition/InvalidCell.lean
if just check-specs > target/invalid-comp.log 2>&1; then
    echo "FAIL: invalid composition claim was accepted" >&2
    exit 1
fi
rm -f proof/Routines/Composition/InvalidCell.lean
echo "PASS: invalid composition claim rejected"

echo "=== 9. Composition with sorry is rejected by source audit ==="
sed 's/omega/sorry/' "$fixture/InvalidComposition.lean" > proof/Routines/Composition/InvalidCell.lean
if just check-specs > target/sorry-comp.log 2>&1; then
    echo "FAIL: sorry in composition was accepted" >&2
    exit 1
fi
grep -F "sorry" target/sorry-comp.log
rm -f proof/Routines/Composition/InvalidCell.lean
echo "PASS: sorry in composition rejected"

echo "=== 10. Clean check-specs passes again after removing invalid fixtures ==="
just check-specs
echo "ALL SPEC-COMPOSITION REGRESSION CHECKS PASSED"
