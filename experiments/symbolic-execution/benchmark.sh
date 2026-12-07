#!/usr/bin/env bash
# Run from the riscfree research worktree with the archived starter checkout available.
set -euo pipefail

archive=$(realpath "${1:?pass the unmodified archive checkout}")
output=$(realpath -m "${2:?pass a new output directory under ~/.cache}")
logs=$(realpath -m "${3:?pass a log directory under ~/deldir}")
source=$(realpath proof/Riscfree/RV32/Symbolic.lean)
test "$(git -C "$archive" rev-parse HEAD)" = f538f3a7617be33ff3d4462f225197260b5c97d4
git -C "$archive" diff HEAD --exit-code
mkdir -p "$(dirname "$output")" "$logs"
imports=$(sed -n 's/^import /+/p' "$source")
mapfile -t imports <<< "$imports"
(cd "$archive" && lake build --rehash +Routines.Popcount128 "${imports[@]}") > "$logs/archive-imports.log" 2>&1
archive_imports=$(cd "$archive" && lake env printenv LEAN_PATH)
mkdir "$output"
python3 experiments/symbolic-execution/paired_phases.py "$archive" "$output"
# Elaborate the new symbolic layer against the same archived imports the
# benchmark will load. Do not splice an artifact with a different import closure.
mkdir -p "$output/current/Riscfree/RV32"
cp "$source" "$output/current/Riscfree/RV32/"
cp "$archive/lean-toolchain" "$output/"
export LEAN_PATH="$output:$output/current:$archive_imports"
cd "$output" || exit
lean --tstack=400000 -DwarningAsError=true --root=current \
    -o current/Riscfree/RV32/Symbolic.olean current/Riscfree/RV32/Symbolic.lean \
    > "$logs/source-imports.log" 2>&1
for trial in 1 2 3; do
    order=(ManualPhases SymbolicPhases)
    if (( trial % 2 == 0 )); then
        order=(SymbolicPhases ManualPhases)
    fi
    for variant in "${order[@]}"; do
        /usr/bin/time -f 'elapsed=%e peak_kib=%M' lean --tstack=400000 -DwarningAsError=true \
            -o "$variant.olean" "$variant.lean" > "$logs/$variant-$trial-build.log" 2>&1
        /usr/bin/time -f 'elapsed=%e peak_kib=%M' lean --tstack=400000 --run \
            "$archive/infrastructure/scripts/KernelCheck.lean" "$variant" \
            > "$logs/$variant-$trial-replay.log" 2>&1
    done
done
