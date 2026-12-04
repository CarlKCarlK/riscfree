#!/usr/bin/env bash
# Run from the riscfree research worktree with both Lake builds present.
set -euo pipefail

archive=$(realpath "${1:?pass the unmodified archive checkout built with just verify}")
output=$(realpath -m "${2:?pass a new output directory under ~/.cache}")
logs=$(realpath -m "${3:?pass a log directory under ~/deldir}")
source_artifacts=$(realpath .lake/build/lib/lean)
test -f "$source_artifacts/Riscfree/RV32/Symbolic.olean"
test -f "$archive/.lake/build/lib/lean/Routines/Popcount128.olean"
test "$(git -C "$archive" rev-parse HEAD)" = f538f3a7617be33ff3d4462f225197260b5c97d4
git -C "$archive" diff HEAD --exit-code
mkdir -p "$(dirname "$output")" "$logs"
mkdir "$output"
python3 experiments/symbolic-execution/paired_phases.py "$archive" "$output"
mkdir "$output/imports"
cp -as "$archive/.lake/build/lib/lean/." "$output/imports/"
for suffix in olean olean.server olean.private; do
    artifact="$source_artifacts/Riscfree/RV32/Symbolic.$suffix"
    if [[ -f "$artifact" ]]; then
        ln -s "$artifact" "$output/imports/Riscfree/RV32/Symbolic.$suffix"
    fi
done
cp "$archive/lean-toolchain" "$output/"
export LEAN_PATH="$output:$output/imports"
for package in "$archive"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
cd "$output" || exit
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
