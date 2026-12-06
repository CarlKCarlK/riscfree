"""Run the intentional-panic QEMU cases and require the canonical trap.

Usage: python3 infrastructure/scripts/run_panic_cases.py

Each case is a separate harness build with `BOUNDED_VEC_PANIC_CASE` set,
in its own target directory. It calls an insertion with an index past the
length, which must reach the canonical `unimp` word (0xc0001073) at the first
instruction of the linked panic handler. A case passes only when QEMU reports
that illegal-instruction trap (mcause 2) at that address and exits with the
runtime's trap status 2. Any other outcome, including a normal return, fails.
"""

import os
import re
import subprocess
import sys
from pathlib import Path

from corrupt_elf import symbol_bytes
from run_harness import runner

CRATE = Path("infrastructure/emulator")
CASES = ["u32", "pair"]
HANDLER = re.compile(r"_RNvCs[A-Za-z0-9]+_7___rustc17rust_begin_unwind")
UNIMP = bytes.fromhex("731000c0")
TRAP_STATUS = 2


def build(case: str) -> str:
    environment = dict(os.environ, BOUNDED_VEC_PANIC_CASE=case)
    target = (CRATE / "target" / f"panic-{case}").resolve()
    result = subprocess.run(
        [sys.executable, "-B", "infrastructure/scripts/build_harness.py", str(CRATE),
         "--target-dir", str(target)],
        env=environment, stdout=subprocess.PIPE, text=True, check=False)
    if result.returncode != 0:
        sys.exit(f"panic case {case}: build failed")
    return result.stdout.splitlines()[0]


def handler_address(elf: str) -> str:
    symbols = subprocess.run(["nm", "--defined-only", elf], stdout=subprocess.PIPE, text=True,
                             check=True).stdout
    handlers = []
    for line in symbols.splitlines():
        fields = line.split()
        if len(fields) == 3 and HANDLER.fullmatch(fields[2]):
            address, _, name = fields
            handlers.append((address, name))
    if len(handlers) != 1:
        sys.exit(f"{elf}: expected one linked Rust panic handler, got {handlers}")
    (address, name), = handlers
    offset, size = symbol_bytes(elf, name)
    if size < len(UNIMP) or Path(elf).read_bytes()[offset:offset + len(UNIMP)] != UNIMP:
        sys.exit(f"{elf}: the panic handler does not begin with unimp")
    return address


def main() -> int:
    command = runner()
    for case in CASES:
        elf = build(case)
        expected = f"FAIL: trap mcause=0x00000002 mepc=0x{handler_address(elf)}"
        run = subprocess.run([*command, elf], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, check=False)
        print(run.stdout, end="")
        # Older QEMU versions report zero for mtval on this trap. Check the
        # instruction in the exact ELF above in either case.
        messages = {f"{expected} mtval=0x{value}" for value in ("c0001073", "00000000")}
        if run.returncode != TRAP_STATUS or messages.isdisjoint(run.stdout.splitlines()):
            print(f"BoundedVec<{case}> expected panic FAIL: wanted `{expected}` and exit "
                  f"{TRAP_STATUS}, got exit {run.returncode}", file=sys.stderr)
            return 1
        print(f"BoundedVec<{case}> expected panic PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
