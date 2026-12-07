"""Run the checked ELF using Cargo's pinned QEMU runner without rebuilding."""

import json
import re
import subprocess
import sys
from pathlib import Path


def runner() -> list[str]:
    config = Path("infrastructure/emulator/.cargo/config.toml").read_text()
    # The pinned runner array uses JSON-compatible TOML syntax. Native
    # installations can use Python 3.10, which has no standard TOML parser.
    match = re.search(r"(?m)^runner\s*=\s*(\[.*?^\])", config, flags=re.DOTALL)
    if match is None:
        sys.exit("could not find the pinned QEMU runner")
    arguments = json.loads(re.sub(r",\s*\]$", "]", match[1]))
    if (not isinstance(arguments, list) or not arguments
            or not all(isinstance(argument, str) for argument in arguments)):
        sys.exit("the pinned QEMU runner must be a nonempty string array")
    return arguments


def main() -> int:
    if len(sys.argv) != 2:
        sys.exit("usage: run_harness.py ELF")
    return subprocess.run([*runner(), sys.argv[1]], check=False).returncode


if __name__ == "__main__":
    sys.exit(main())
