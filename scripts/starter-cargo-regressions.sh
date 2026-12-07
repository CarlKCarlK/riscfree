#!/usr/bin/env bash
# Run against a disposable stock export. No Lean sources are needed.
set -euo pipefail

fixture=$(realpath "$(dirname "$0")/fixtures/starter-rust-method")
checkout=$(realpath "$1")
cd "$checkout" || exit 1

export CARGO_NET_OFFLINE=true
cp "$fixture/lib.rs" src/lib.rs
cp "$fixture/integration.rs" tests/integration.rs
just test

harness=(python3 infrastructure/scripts/build_harness.py infrastructure/emulator --target-dir target/alternate)
built=$("${harness[@]}")
test "$("${harness[@]}")" = "$built"
mapfile -t paths <<< "$built"
test "${#paths[@]}" = 2
symbol=riscfree_test_counter_add
exports=$(nm --defined-only -g "${paths[1]}")
grep -Eq " T $symbol$" <<< "$exports"

sysroot=$(rustc --print sysroot)
objdump=$(find "$sysroot/lib/rustlib" -name llvm-objdump -type f -print -quit)
disassembly=$("$objdump" -d --no-show-raw-insn "${paths[0]}")
grep -Eq "jalr?.*<$symbol>" <<< "$disassembly"

# Rebuild a different routine into the same Cargo target directory. The two
# snapshots must continue to describe separate builds and remain runnable.
sed -i 's/saturating_add(amount)/wrapping_add(amount)/' src/lib.rs
rebuilt=$("${harness[@]}")
test "$rebuilt" != "$built"
python3 infrastructure/scripts/run_harness.py "${paths[0]}"

# An archive with extra object members must fail closed.
cp "${paths[1]}" target/alternate/extra.o
ar rcs target/alternate/ambiguous.rlib "${paths[1]}" target/alternate/extra.o
PYTHONPATH=infrastructure/scripts python3 -B - <<'PY'
from pathlib import Path
from build_harness import routine_object

try:
    routine_object(Path("target/alternate/ambiguous.rlib"))
except ValueError as error:
    if "expected one object" not in str(error):
        raise
else:
    raise SystemExit("an ambiguous archive was accepted")
PY
