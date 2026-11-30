"""Build a harness and print the paths of its executable and routines object.

Usage: python3 infrastructure/scripts/build_harness.py <crate directory> [cargo build arguments...]

Runs `cargo build --locked --release` in the crate directory and reads Cargo's
JSON messages, so the paths are those of this build: the linked executable,
then the `routines.o` that the crate's build script compiled and linked.
"""

import json
import subprocess
import sys
from pathlib import Path


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    crate = Path(sys.argv[1]).resolve()
    command = ["cargo", "build", "--locked", "--release", "--message-format=json-render-diagnostics",
               *sys.argv[2:]]
    result = subprocess.run(command, cwd=crate, stdout=subprocess.PIPE, text=True, check=False)
    if result.returncode != 0:
        return result.returncode
    executables, out_directories = [], []
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message.get("reason") == "compiler-artifact" and message.get("executable"):
            executables.append(message["executable"])
        if message.get("reason") == "build-script-executed":
            out_directories.append(message["out_dir"])
    objects = [str(Path(directory) / "routines.o") for directory in out_directories
               if (Path(directory) / "routines.o").is_file()]
    if len(executables) != 1 or len(objects) != 1:
        sys.exit(f"expected one executable and one routines.o, found {executables} and {objects}")
    print(executables[0])
    print(objects[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
