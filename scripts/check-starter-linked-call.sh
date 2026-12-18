#!/usr/bin/env bash
# Run from the riscfree root to build and check the linked fixtures.
set -euo pipefail

scratch=${1:?pass a directory for the fixture ELFs}
mkdir -p "$scratch"
scratch=$(mktemp -d "$scratch/linked-call.XXXXXXXX")
sysroot=$(rustc --print sysroot)
host=$(rustc --version --verbose | sed -n 's/^host: //p')
linker="$sysroot/lib/rustlib/$host/bin/rust-lld"

build() {
    local name=$1
    shift
    rustc --target riscv32im-unknown-none-elf --crate-type lib --emit=obj "$@" \
        scripts/fixtures/starter-linked-call.rs -o "$scratch/$name.o"
    "$linker" -flavor gnu -m elf32lriscv --no-relax -T emulator/link.x -e caller \
        "$scratch/$name.o" -o "$scratch/$name.elf"
}
build correct
build incorrect --cfg wrong_target
build own-entry --cfg own_entry
build own-middle --cfg own_middle
build undeclared --cfg undeclared
bash scripts/lake_rehash.sh +InstructionTests.StarterLinkedCall
RISCFREE_LINKED_CALL_DIR="$scratch" lake env lean -DwarningAsError=true scripts/StarterLinkedCall.lean
