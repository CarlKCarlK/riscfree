"""Run the intentional-panic QEMU cases and require the canonical trap.

Usage: python3 infrastructure/scripts/run_panic_cases.py

Each case is a separate harness build with `BOUNDED_VEC_PANIC_CASE` set,
in its own target directory. It calls an insertion with an index past the
length, which must reach the canonical `unimp` word (0xc0001073) at the first
instruction of the linked panic handler. A case passes only when QEMU reports
that illegal-instruction trap (mcause 2) at that address and exits with the
runtime's trap status 2. Any other outcome, including a normal return, fails.
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

CRATE = Path("infrastructure/emulator")
CASES = ["u32", "pair"]
HANDLER = "_RNvCs5WqGp7zLRnA_7___rustc17rust_begin_unwind"
TRAP_STATUS = 2


def runner() -> list[str]:
    config = (CRATE / ".cargo/config.toml").read_text()
    match = re.search(r"(?m)^runner\s*=\s*(\[.*?^\])", config, flags=re.DOTALL)
    if match is None:
        sys.exit("could not find the pinned QEMU runner")
    return json.loads(re.sub(r",\s*\]$", "]", match[1]))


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
    for line in symbols.splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[2] == HANDLER:
            return fields[0]
    sys.exit(f"{elf}: no panic handler symbol {HANDLER}")


def main() -> int:
    command = runner()
    for case in CASES:
        elf = build(case)
        expected = f"FAIL: trap mcause=0x00000002 mepc=0x{handler_address(elf)} mtval=0xc0001073"
        run = subprocess.run([*command, elf], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, check=False)
        print(run.stdout, end="")
        if run.returncode != TRAP_STATUS or expected not in run.stdout.splitlines():
            print(f"BoundedVec<{case}> expected panic FAIL: wanted `{expected}` and exit "
                  f"{TRAP_STATUS}, got exit {run.returncode}", file=sys.stderr)
            return 1
        print(f"BoundedVec<{case}> expected panic PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
