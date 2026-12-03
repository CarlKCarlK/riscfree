#!/usr/bin/env bash
# Run from the riscfree root after building the concrete fixture code modules.
set -euo pipefail

scratch=${1:?pass a scratch directory for the fixture builds}
mkdir -p -- "$scratch"
scratch=$(realpath -- "$scratch")
scratch=$(mktemp -d "$scratch/fixtures.XXXXXXXX")
patch_directory="$PWD/scripts/fixtures"
python3 scripts/export_starter.py "$scratch/starter"

executables=()
for name in four-222 recursive original-recursive; do
    fixture="$scratch/$name"
    cp -a -- "$scratch/starter" "$fixture"
    # The export has no Git metadata. Stop Git from finding a parent
    # repository if the scratch directory is inside a checkout.
    GIT_CEILING_DIRECTORIES="$scratch" git -C "$fixture" apply \
        "$patch_directory/starter-popcount128-$name.patch"
    artifacts=$(python3 "$fixture/infrastructure/scripts/build_harness.py" \
        "$fixture/infrastructure/emulator" --offline --target-dir "$fixture/target")
    # The harness builder prints the linked executable, then routines.o.
    executables+=("${artifacts%%$'\n'*}")
done

bash scripts/check-concrete-fixtures.sh "${executables[@]}"
