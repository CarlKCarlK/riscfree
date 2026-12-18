#!/usr/bin/env bash
# Run from the riscfree root to build and check the concrete fixture modules.
set -euo pipefail

scratch=${1:?pass a scratch directory for the fixture builds}
mkdir -p -- "$scratch"
scratch=$(realpath -- "$scratch")
scratch=$(mktemp -d "$scratch/fixtures.XXXXXXXX")
bash scripts/lake_rehash.sh proof/InstructionTests/Concrete*.lean
python3 scripts/export_starter.py "$scratch/starter"
python3 scripts/seed_starter_artifacts.py "$scratch/starter"
bash scripts/check-concrete-fixtures.sh "$scratch/starter"
