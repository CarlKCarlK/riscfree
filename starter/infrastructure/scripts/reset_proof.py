"""Remove a routine's proof so that it can be reconstructed.

Usage: python3 infrastructure/scripts/reset_proof.py [--force] <symbol>

Run it from the project root. For the registry entry whose `symbol` is
<symbol>, with statement `Routines.<Name>.Spec`, it removes

* `proof/Routines/<Name>.lean` and the directory `proof/Routines/<Name>/`
  (the instruction table, statement, proof, and nonvacuity);
* the `import Routines.<Name>...` lines and the entry in `proof/Routines.lean`;
* the approval of `Routines.<Name>.Spec` in `proof/Routines/approved-statements.txt`
  and its saved review sources.

The Rust function and its test cases stay, so `just setup` and `just emulate`
still pass, and `just prove` fails until the routine is proved again. The
files are tracked by Git, so `git restore proof` brings them back. Unless
`--force` is given, the script refuses to run when any of these files has
uncommitted changes, so that it never deletes work Git cannot restore.
"""

import re
import shutil
import subprocess
import sys
from pathlib import Path

from review_statement import IDENTIFIER, SNAPSHOT_COMMENT, snapshot_directory

REGISTRY = Path("proof/Routines.lean")
APPROVALS = Path("proof/Routines/approved-statements.txt")
HEADER = "def registry : List FixedRoutine :="


def main() -> int:
    arguments = sys.argv[1:]
    force = "--force" in arguments
    arguments = [argument for argument in arguments if argument != "--force"]
    if len(arguments) != 1 or arguments[0].startswith("-"):
        print(__doc__, file=sys.stderr)
        return 2
    symbol = arguments[0]
    if not REGISTRY.is_file():
        sys.exit("reset-proof: run from the project root")
    text = REGISTRY.read_text(encoding="utf-8")
    start, end, entries = registry_entries(text)
    matching = [entry for entry in entries if re.search(rf'symbol\s*:=\s*"{re.escape(symbol)}"', entry)]
    if len(matching) != 1:
        sys.exit(f"reset-proof: `proof/Routines.lean` has no registry entry for `{symbol}`")
    statement = re.search(r"statement\s*:=\s*``([\w.]+)", matching[0])
    if not statement or not statement.group(1).endswith(".Spec"):
        sys.exit(f"reset-proof: the entry for `{symbol}` names no `<Name>.Spec` statement")
    name = statement.group(1).removesuffix(".Spec").removeprefix("Routines.")
    if not re.fullmatch(r"[A-Z]\w*", name):
        sys.exit(f"reset-proof: unexpected statement name {statement.group(1)}")
    module = f"Routines.{name}"
    paths = [Path(f"proof/Routines/{name}.lean"), Path(f"proof/Routines/{name}"), REGISTRY, APPROVALS]
    snapshots = snapshot_directory(symbol) if re.fullmatch(IDENTIFIER, symbol) else None
    if snapshots is not None:
        paths.append(snapshots)

    if not force:
        status = subprocess.run(["git", "status", "--porcelain", "--", *map(str, paths)],
                                capture_output=True, text=True, check=False)
        if status.returncode != 0:
            sys.exit("reset-proof: Git failed; run it in a Git checkout, or pass --force")
        if status.stdout.strip():
            sys.exit("reset-proof: these files have uncommitted changes, which `git restore` could "
                     "not bring back; commit them first, or pass --force:\n" + status.stdout.rstrip())

    remaining = [entry for entry in entries if entry is not matching[0]]
    registry = (f"{HEADER} []" if not remaining
                else f"{HEADER}\n  [ " + "\n  , ".join(remaining) + " ]")
    text = text[:start] + registry + text[end:]
    text = re.sub(rf"^import {re.escape(module)}(\.[\w.]+)?\n", "", text, flags=re.MULTILINE)
    REGISTRY.write_text(text, encoding="utf-8")

    approvals = APPROVALS.read_text(encoding="utf-8").splitlines(keepends=True)
    snapshot_reference = [*SNAPSHOT_COMMENT.split(), symbol]
    APPROVALS.write_text("".join(line for line in approvals
                                 if line.split()[:1] not in ([symbol], [f"{module}.Spec"])
                                 and line.split()[:len(snapshot_reference)] != snapshot_reference),
                         encoding="utf-8")
    if snapshots is not None:
        if snapshots.is_symlink() or snapshots.is_file():
            snapshots.unlink()
        elif snapshots.is_dir():
            shutil.rmtree(snapshots)
    for path in paths[:2]:
        if path.is_dir():
            shutil.rmtree(path)
        elif path.exists():
            path.unlink()
    print(f"reset-proof: removed the statement, proof, nonvacuity, table, registry entry, and "
          f"approval of `{symbol}` ({module}). `git restore proof` brings them back.")
    return 0


def registry_entries(text: str) -> tuple[int, int, list[str]]:
    """The span of the registry definition's value and its entries' text."""
    start = text.find(HEADER)
    if start < 0 or text.find(HEADER, start + 1) >= 0:
        sys.exit(f"reset-proof: expected one `{HEADER}` in {REGISTRY}")
    index = start + len(HEADER)
    while text[index] in " \n":
        index += 1
    if text[index] != "[":
        sys.exit(f"reset-proof: the registry in {REGISTRY} must be a literal list")
    entries, depth, entry_start = [], 0, None
    for position in range(index + 1, len(text)):
        char = text[position]
        if char == "{":
            if depth == 0:
                entry_start = position
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                entries.append(text[entry_start:position + 1])
        elif char == "]" and depth == 0:
            return start, position + 1, entries
    sys.exit(f"reset-proof: unterminated registry list in {REGISTRY}")


if __name__ == "__main__":
    sys.exit(main())
