#!/usr/bin/env bash
# Check the compiler-helper resolver (`proof/Helpers/Resolve.lean`) against a
# synthetic caller linked with the pinned toolchain's own `memmove`, and
# check that it rejects each corrupted copy for the expected reason:
#   - no symbol demangles to the registered path;
#   - two symbols demangle to it;
#   - the body's symbol size differs from the pinned table;
#   - one body word differs;
#   - the trampoline reaches another address;
#   - the shim's first word is not `auipc t1`.
# Run after `build-proofs`, as `just helper-resolver` does.
# Usage: check-helper-resolver.sh [output directory]
set -euo pipefail
cd "$(dirname "$0")/.." || exit 1
out=${1:-target/linked/helpers}
mkdir -p "$out"
sysroot=$(rustc --print sysroot)
host=$(rustc -vV | sed -n 's/^host: //p')
tools=$sysroot/lib/rustlib/$host/bin
target=riscv32im-unknown-none-elf
rlibs=("$sysroot"/lib/rustlib/$target/lib/libcompiler_builtins-*.rlib)
if (( ${#rlibs[@]} != 1 )); then
    echo "expected one compiler_builtins rlib, found ${#rlibs[@]}" >&2
    exit 1
fi

# The caller: `move_words` calls `memmove` through its linked trampoline.
rustc --target "$target" --crate-type lib --emit=obj -C opt-level=3 \
    experiments/riscfree-compiler-helpers/fixtures/memmove-caller.rs -o "$out/caller.o"
"$tools/rust-lld" -flavor gnu -m elf32lriscv --no-relax -T emulator/link.x -e move_words \
    "$out/caller.o" "${rlibs[0]}" -o "$out/caller.elf"

body=$(nm --defined-only "$out/caller.elf" | awk '$3 ~ /compiler_builtins3mem7memmove$/ { print $3 }')
if [[ $(wc -w <<< "$body") != 1 ]]; then
    echo "expected one mangled memmove body in the caller, found: $body" >&2
    exit 1
fi
read -r body_address body_size < <(nm -S "$out/caller.elf" | awk -v name="$body" '$4 == name { print $1, $2 }')
text_base=$(objdump -h -j .text "$out/caller.elf" | awk '$2 == ".text" { print $4 }')
body_offset=$(printf '0x%x' $(( 0x$body_address - 0x$text_base )))

corrupt=scripts/corrupt_elf.py
"$tools/llvm-objcopy" --strip-symbol="$body" "$out/caller.elf" "$out/missing.elf"
"$tools/llvm-objcopy" --add-symbol "_RNvNtCs1_17compiler_builtins3mem7memmove=.text:$body_offset,function,local" \
    "$out/caller.elf" "$out/duplicate-unsized.elf"
python3 "$corrupt" set-size "$out/duplicate-unsized.elf" _RNvNtCs1_17compiler_builtins3mem7memmove \
    "0x$body_size" "$out/duplicate.elf"
python3 "$corrupt" set-size "$out/caller.elf" "$body" "$(printf '0x%x' $(( 0x$body_size - 4 )))" "$out/size.elf"
python3 "$corrupt" flip "$out/caller.elf" "$body" "$out/word.elf"
python3 "$corrupt" flip-at "$out/caller.elf" memmove 7 "$out/target.elf"
python3 "$corrupt" flip-at "$out/caller.elf" memmove 0 "$out/shim.elf"

{ printf 'import Helpers.Resolve\nimport Helpers.Memmove.Certificate\n'
  cat <<EOF
def memmoveEntry : IO Riscfree.Helpers.Entry := do
  let [entry] := Riscfree.Helpers.registry
    | throw (IO.userError "helper resolver: expected one registry entry")
  return entry

open Lean Riscfree.Helpers in
def expectRejected (what reason path : String) : IO Unit := do
  let failure ← try
      discard <| resolve path (← memmoveEntry)
      pure none
    catch error => pure (some (toString error))
  let some message := failure
    | throw (IO.userError s!"helper resolver: {what} was accepted, but must be rejected")
  unless (message.splitOn reason).length > 1 do
    throw (IO.userError s!"helper resolver: {what} was rejected for an unexpected reason: {message}")
  IO.println s!"helper resolver: {what}: rejected as expected"

open Lean Riscfree.Helpers in
#eval show CoreM Unit from do
  checkRegistry
  let binding ← resolve "$out/caller.elf" (← memmoveEntry)
  unless binding.hi == 0 && binding.lo == 0x278 do
    throwError "helper resolver: unexpected trampoline immediates"
  expectRejected "a missing body" "found 0" "$out/missing.elf"
  expectRejected "two bodies with the registered path" "found 2" "$out/duplicate.elf"
  expectRejected "a body symbol of the wrong size" "bytes differ from the Lean proof" "$out/size.elf"
  expectRejected "a one-word change in the body" "bytes differ from the Lean proof" "$out/word.elf"
  expectRejected "a trampoline with another target" "trampoline reaches" "$out/target.elf"
  expectRejected "a shim that is not auipc t1" "bytes differ from the Lean proof" "$out/shim.elf"
EOF
} | lake env lean -DwarningAsError=true --stdin
