#!/usr/bin/env bash
# Run from a disposable starter export with the opt-unrolled fixture applied
# and its level-2 proof built and checked. Levels 1 and 3 use that same proof.
set -euo pipefail

scratch=$(mktemp -d "${1:?pass a scratch directory}/unrolled-levels.XXXXXXXX")
cp Cargo.toml "$scratch/Cargo.toml"
trap 'cp "$scratch/Cargo.toml" Cargo.toml' EXIT
grep -qx 'opt-level = 2' "$scratch/Cargo.toml"

for level in 1 3; do
    printf 'Checking opt-level = %s against the level-2 proof\n' "$level"
    sed "s/^opt-level = 2$/opt-level = $level/" "$scratch/Cargo.toml" > Cargo.toml
    paths=$(python3 infrastructure/scripts/build_harness.py infrastructure/emulator)
    mapfile -t paths <<< "$paths"
    just emulate
    cp "${paths[0]}" "$scratch/level-$level.elf"
    cp "${paths[1]}" "$scratch/level-$level.o"
done

{
    printf 'import Routines\n'
    cat infrastructure/scripts/{StatementDigest,RoutineChecks}.lean
    for level in 1 3; do
        printf '#eval RoutineChecks.checkLinkedBytes "%s/level-%s.o" "%s/level-%s.elf"\n' \
            "$scratch" "$level" "$scratch" "$level"
    done
} | lake env lean -DwarningAsError=true --stdin
