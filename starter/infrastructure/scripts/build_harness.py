"""Build the harness and print the paths to its snapshotted ELF and library object."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


TARGET = "riscv32im-unknown-none-elf"


def only(items, description):
    if len(items) != 1:
        raise ValueError(f"expected one {description}, found {items}")
    return items[0]


def build(crate, library, target_directory):
    result = subprocess.run(
        ["cargo", "build", "--locked", "--release", "--target", TARGET,
         "--target-dir", str(target_directory), "--message-format=json-render-diagnostics"],
        cwd=crate, stdout=subprocess.PIPE, text=True, check=True,
    )
    executables = []
    archives = []
    for line in result.stdout.splitlines():
        message = json.loads(line)
        if message.get("reason") != "compiler-artifact":
            continue
        manifest = Path(message["manifest_path"]).resolve()
        kinds = message["target"]["kind"]
        if manifest == crate / "Cargo.toml" and kinds == ["bin"] and message["executable"]:
            executables.append(Path(message["executable"]))
        if manifest == library / "Cargo.toml" and kinds == ["lib"]:
            archives.extend(Path(name) for name in message["filenames"] if name.endswith(".rlib"))
    archive = only(archives, "routine library archive")
    executable = only(executables, "harness executable")
    return executable.read_bytes(), routine_object(archive)


def routine_object(archive):
    members = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
    member = only([name for name in members if name.endswith(".o")], f"object in {archive}")
    contents = subprocess.check_output(["ar", "p", archive, member])
    if not contents.startswith(b"\x7fELF"):
        raise ValueError(f"{archive}({member}) is not an ELF object")
    return contents


def snapshot(root, executable, object_bytes):
    # Publish both artifacts together only after writing them. Repeated warm
    # builds reuse the snapshot when both artifacts have the same bytes.
    digest = "-".join(hashlib.sha256(data).hexdigest() for data in (executable, object_bytes))
    snapshots = root / "harness-snapshots"
    snapshots.mkdir(exist_ok=True)
    destination = snapshots / digest
    if not destination.exists():
        with TemporaryDirectory(dir=snapshots) as directory:
            files = Path(directory)
            (files / "executable").write_bytes(executable)
            (files / "executable").chmod(0o755)
            (files / "routines.o").write_bytes(object_bytes)
            files.rename(destination)
    return destination / "executable", destination / "routines.o"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("crate", type=Path)
    parser.add_argument("--target-dir", type=Path)
    arguments = parser.parse_args()
    crate = arguments.crate.resolve()
    library = crate.parents[1]
    target_directory = arguments.target_dir
    if target_directory is None:
        configured = os.environ.get("CARGO_TARGET_DIR")
        target_directory = crate / configured if configured else library / "target"
    target_directory = target_directory.resolve()
    target_directory.mkdir(parents=True, exist_ok=True)
    try:
        # Keep each managed build and its capture under the same lock.
        with (target_directory / ".riscfree-harness.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            executable, object_bytes = build(crate, library, target_directory)
            paths = snapshot(target_directory, executable, object_bytes)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"build_harness: {error}")
    print(*paths, sep="\n")


if __name__ == "__main__":
    main()
