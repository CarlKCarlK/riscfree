#!/usr/bin/env bash
# Measure the one-time cost of the archived fixture's aligned memmove
# certificate on the compiler-helpers baseline, with its decoding switched to
# `decode_table_fast`. Stages the fixture modules into the worktree's proof/
# tree (untracked), builds each module alone in dependency order, then replays
# each one in the kernel. Stops on the first failed build, before any replay.
# Removes the staged files on exit.
#
# Usage: measure-fixture-memmove.sh <variant: fast|original> <results directory>
set -euo pipefail

variant=${1:?usage: measure-fixture-memmove.sh fast|original <results directory>}
results=${2:?usage: measure-fixture-memmove.sh fast|original <results directory>}
worktree=/home/carlk/programs/mcu/worktrees/riscfree-compiler-helpers
fixture=$worktree/starter-experiments/bounded-vec/solved/proof
cd "$worktree" || exit 1
mkdir -p "$results"

staged=(Riscfree/RV32/OutcomeCall.lean Riscfree/RV32/OutcomeTrace.lean Riscfree/RV32/CallerContext.lean)
for file in "$fixture"/Riscfree/RV32/Memmove/*.lean; do
    staged+=("Riscfree/RV32/Memmove/$(basename "$file")")
done
for path in "${staged[@]}"; do
    if [[ -e "proof/$path" ]]; then
        echo "refusing to overwrite existing proof/$path" >&2
        exit 1
    fi
done
cleanup() {
    for path in "${staged[@]}"; do rm -f -- "proof/$path"; done
    rmdir proof/Riscfree/RV32/Memmove 2>/dev/null || true
    # Remove their build outputs too, so no stale artifact outlives its source.
    find .lake/build \( -path '*Riscfree/RV32/Memmove*' -o -path '*Riscfree/RV32/CallerContext.*' \
        -o -path '*Riscfree/RV32/OutcomeTrace.*' -o -path '*Riscfree/RV32/OutcomeCall.*' \) \
        -prune -exec rm -rf -- {} +
}
trap cleanup EXIT
mkdir -p proof/Riscfree/RV32/Memmove
for path in "${staged[@]}"; do cp -- "$fixture/$path" "proof/$path"; done
if [[ "$variant" == fast ]]; then
    sed -i 's/^  decode_table part/  decode_table_fast part/' proof/Riscfree/RV32/Memmove/Decode*.lean
    grep -q decode_table_fast proof/Riscfree/RV32/Memmove/Decode0.lean
    # The fast macro needs its import.
    sed -i 's/^import Riscfree.RV32.Memmove.Tables$/import Riscfree.RV32.Memmove.Tables\nimport Riscfree.RV32.DecodeFast/' \
        proof/Riscfree/RV32/Memmove/Decode*.lean
fi
git -C "$worktree" rev-parse HEAD > "$results/revision.txt"
cp proof/Riscfree/RV32/Memmove/Decode0.lean "$results/Decode0-as-built.lean"

order=(Riscfree.RV32.OutcomeCall Riscfree.RV32.OutcomeTrace Riscfree.RV32.CallerContext
    Riscfree.RV32.Memmove.Tables Riscfree.RV32.Memmove.Decode0 Riscfree.RV32.Memmove.Decode1
    Riscfree.RV32.Memmove.Decode2 Riscfree.RV32.Memmove.Decode3 Riscfree.RV32.Memmove.Code
    Riscfree.RV32.Memmove.Overlap Riscfree.RV32.Memmove.WordLoop Riscfree.RV32.Memmove.ShortDispatch
    Riscfree.RV32.Memmove.BulkDispatch Riscfree.RV32.Memmove.Body Riscfree.RV32.Memmove.Context
    Riscfree.RV32.Memmove.Frame Riscfree.RV32.Memmove.Call)
run() { nice -n 19 ionice -c3 taskset -c 16-23 "$@"; }

# Make sure the baseline's own modules are built, so per-module times below
# measure only the staged module.
run lake build Riscfree.RV32.Trap Riscfree.RV32.Entry Riscfree.RV32.ByteCalls \
    Riscfree.RV32.LinkedCalls Riscfree.RV32.Subword Riscfree.RV32.Instructions \
    Riscfree.RV32.DecodeFast > "$results/baseline-build.log" 2>&1

for module in "${order[@]}"; do
    run /usr/bin/time -o "$results/$module.build.time" -f "built $module in %e s, user %U s, peak %M KB" \
        lake build "$module" > "$results/$module.build.log" 2>&1
    cat "$results/$module.build.time"
done
for module in "${order[@]}"; do
    run /usr/bin/time -o "$results/$module.replay.time" -f "replayed $module in %e s, user %U s, peak %M KB" \
        lake env lean --run scripts/KernelCheck.lean "$module" > "$results/$module.replay.log" 2>&1
    cat "$results/$module.replay.time"
done
echo "all ${#order[@]} modules built and replayed"
