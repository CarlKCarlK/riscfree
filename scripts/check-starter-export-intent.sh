#!/usr/bin/env bash
# Run from a standalone starter export.
set -euo pipefail

scratch=$(realpath -m -- "${1:?pass a scratch directory}")
mkdir -p "$scratch"
compiler=$(rustup which rustc)
host_library=$("$compiler" --print target-libdir)
linker="$host_library/../bin/rust-lld"

cat > "$scratch/swap.rs" <<'RUST'
#![no_std]

// Force the compiler to emit the same kind of global Rust swap helper that
// appeared in the RawVec object. No linked entry reaches this static.
#[used]
static FORCE_SWAP: fn(&mut [u32; 4], &mut [u32; 4]) = core::mem::swap;

#[cfg(not(missing))]
#[unsafe(no_mangle)]
pub extern "C" fn popcount128(word: u32) -> u32 {
    word
}

#[cfg(extra)]
#[unsafe(export_name = "_Rintended_export")]
pub extern "C" fn intended_export(word: u32) -> u32 {
    word.wrapping_add(1)
}
RUST

compile() {
    local name=$1
    shift
    (cd -- "$scratch" && "$compiler" --edition=2024 --target=riscv32im-unknown-none-elf \
        --crate-type=lib -C opt-level=s --emit=obj="$scratch/$name.o" "$@" "$scratch/swap.rs")
}

link() {
    local name=$1 object=$2
    shift 2
    "$linker" -flavor gnu -m elf32lriscv --gc-sections -e popcount128 \
        -o "$scratch/$name.elf" "$scratch/$object.o" "$@"
}

compile swap
compile extra --cfg extra
compile missing --cfg missing
helper=$(nm --defined-only -g "$scratch/swap.o" |
    awk '$2 == "T" && $3 ~ /swap_nonoverlapping_chunks/ {print $3}')
[[ -n "$helper" ]]
link discarded swap
link retained swap --undefined "$helper"
link extra extra
link missing-entry extra --entry _Rintended_export
nm --defined-only "$scratch/discarded.elf" > "$scratch/discarded.symbols"
nm --defined-only "$scratch/retained.elf" > "$scratch/retained.symbols"
nm --defined-only "$scratch/extra.elf" > "$scratch/extra.symbols"
if grep -Fw "$helper" "$scratch/discarded.symbols"; then
    echo "swap helper survived the discarded link" >&2
    exit 1
fi
grep -Fw "$helper" "$scratch/retained.symbols"
if grep -Fw _Rintended_export "$scratch/extra.symbols"; then
    echo "stable-name fixture survived the discarded link" >&2
    exit 1
fi

# A checked jump to a linked local helper must still be resolved. Keeping it
# in the same section allows an exact four-byte displacement without a
# relocation or a linker layout assumption.
cat > "$scratch/reachable.rs" <<'RUST'
#![no_std]
core::arch::global_asm!(
    ".section .text.popcount128,\"ax\",@progbits",
    ".globl popcount128",
    ".type popcount128,@function",
    "popcount128:",
    ".word 0x0040006f", // jal zero, +4
    ".size popcount128, .-popcount128",
    ".type local_helper,@function",
    "local_helper:",
    "ret", // Return through ra.
    ".size local_helper, .-local_helper",
);
RUST
(cd -- "$scratch" && "$compiler" --edition=2024 --target=riscv32im-unknown-none-elf \
    --crate-type=lib --emit=obj="$scratch/reachable.o" "$scratch/reachable.rs")
link reachable reachable

bash infrastructure/scripts/lake_rehash.sh +Routines
{
    printf 'import Routines\n'
    cat infrastructure/scripts/StatementDigest.lean infrastructure/scripts/RoutineChecks.lean
    cat <<LEAN
#eval do
  RoutineChecks.checkObject "$scratch/swap.o" "$scratch/discarded.elf"
  RoutineChecks.expectRejection "retained Rust global" "\`$helper\` is not verified yet"
    (RoutineChecks.checkObject "$scratch/swap.o" "$scratch/retained.elf")
  RoutineChecks.expectRejection "discarded stable-name export" "\`_Rintended_export\` is not verified yet"
    (RoutineChecks.checkObject "$scratch/extra.o" "$scratch/extra.elf")
  RoutineChecks.expectRejection "missing registered export" "does not export"
    (RoutineChecks.checkObject "$scratch/missing.o" "$scratch/discarded.elf")
  RoutineChecks.expectRejection "missing linked entry" "Expected one popcount128 symbol"
    (RoutineChecks.checkLinkedBytes "$scratch/swap.o" "$scratch/missing-entry.elf")
  let routine : Routine := {
    symbol := "popcount128"
    instructions := [(0x0040006f, .JAL (4, RV32.reg 0))]
    correctness := .anonymous
    statement := .anonymous
    nonvacuity := [] }
  RoutineChecks.checkObject "$scratch/reachable.o" "$scratch/reachable.elf"
  RoutineChecks.expectRejection "reachable undeclared local helper" "neither a helper image"
    (verifyRoutine "$scratch/reachable.elf" routine)
LEAN
} | lake env lean -DwarningAsError=true --stdin
