"""Reject proof shortcuts in the Lean sources before they are built.

Usage: python3 scripts/check_proof_sources.py [--dependency-modules]

Run it from the project root.

`--dependency-modules` prints those dependency modules instead, one per line,
for the kernel replay.

Scans every `.lean` file under `proof/`, every module of each mathematical
dependency listed in `scanned-dependencies.txt` (next to this script) that
those files import directly or transitively, and `lakefile.toml`, with
comments and string
literals removed, so prose may still mention a forbidden name. Each line of
that optional file names a Lake package and its module prefix. Without the
file, no dependency is scanned. When the file lists a package, the scan fails
unless the proofs import at least one of its modules, so a renamed package or
prefix cannot silently stop the scan. The axiom
audit (`scripts/AxiomAudit.lean`) reads what the kernel recorded; this scan
also catches shortcuts that leave no axiom, such as `#exit` or code that runs
while a file is elaborated.
"""

import re
from hashlib import sha256
import sys
from pathlib import Path

# The project root is the working directory, where `just` runs its recipes.
# This script lives at `scripts/` in riscfree but at `infrastructure/scripts/`
# in the starter, so its own location does not identify the root.
ROOT = Path.cwd()
PROOF_DIRECTORY = "proof"
# The mathematical dependencies whose sources are scanned and kernel-replayed,
# listed next to this script.
SCANNED_DEPENDENCIES = Path(__file__).resolve().parent / "scanned-dependencies.txt"

FORBIDDEN = [
    (r"\bsorry\b", "`sorry` leaves a goal unproved"),
    (r"\badmit\b", "`admit` leaves a goal unproved"),
    (r"\bnative_decide\b", "`native_decide` trusts compiled code (Lean.ofReduceBool)"),
    (r"\bbv_decide\b", "`bv_decide` trusts compiled code (Lean.ofReduceBool)"),
    (r"\+native\b|\bnative\s*:=\s*true\b", "native `decide` trusts compiled code"),
    (r"\bofReduceBool\b|\bofReduceNat\b|\btrustCompiler\b", "compiler-trust axiom"),
    (r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*axiom\b", "new axiom"),
    (r"\bimplemented_by\b|@\[\s*extern\b", "compiled code replaces a definition"),
    (r"\bunsafe\b", "`unsafe` code bypasses the kernel"),
    (r"\bskipKernelTC\b|\baddDeclWithoutChecking\b", "skips kernel checking"),
    (r"^\s*#exit\b", "`#exit` skips the rest of the file"),
    (r"\bwarningAsError\s*(?::=|=)\s*false\b", "disables the warnings-as-errors build setting"),
]

FORBIDDEN_IN_LEAN = [
    (r"#eval\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|\brun_tac\b",
     "code runs during elaboration; keep checks like the linked-byte check in scripts/"),
    (r"^\s*(?:builtin_)?initialize\b", "code runs when the module loads"),
]

# Reviewed tactic and normalization implementations shipped with the starter.
# An edit to one of these sources requires a fresh review of its executable
# elaboration code before updating its hash here.
REVIEWED_ELABORATORS = {
    "proof/Riscfree/RV32/Trap.lean": "db1e37514ee41a7419b094a2f3775fada33a34680f48755f91f34e299cafed4b",
    "proof/Riscfree/RV32/Steps.lean": "719dd7fe86bacbe409cbf13efcd6a706572f2e3961335e4583810d2f24d6e04e",
    "proof/Riscfree/NormalForm.lean": "5be9af9254c6f3aa7852b979d968252b825767a6184182ba3cad69cc4c73afc9",
    "proof/Riscfree/RV32/DecodeFast.lean": "4ade8bf033cb97a3c0873a3fc01ab526d86e8f469ff97483c3a96c62897f22dd",
    "proof/Riscfree/RV32/Symbolic.lean": "9dfad2d5b29ea9d5b86045a214f6066330372249d49666d363a15966c47f13fa",
    "proof/Riscfree/RV32/Decode.lean": "32ee2741f1644e5b0b22b80ec7484fd9af8494b3a3af96f55ff32599d7913e24",
    "proof/Riscfree/RV32/Concrete.lean": "a63d7ac5ef3fdd4c1dc4564b71180a0d2827f67abb286ae86427d3e61fc6f27c",
    "proof/Riscfree/RV32/DecodeClasses.lean": "ed5004b458f6d27bd59f2ba760f2381d4609b730216ecb581e9d16542c6a90c3",
}
ELABORATOR_SYNTAX = re.compile(
    r"\b(?:elab|elab_rules|command_elab|term_elab|tactic_elab|macro_rules|"
    r"simproc|simproc_decl|builtin_simproc|builtin_simproc_decl)\b"
    r"|@\[[^\]]*\b(?:tactic|builtin_tactic)\b"
)


def unreviewed_elaborator(path: Path, code: str) -> bool:
    return (ELABORATOR_SYNTAX.search(code) is not None
            and REVIEWED_ELABORATORS.get(path.relative_to(ROOT).as_posix())
            != sha256(path.read_bytes()).hexdigest())


def strip_comments_and_strings(text: str) -> str:
    """Blank out Lean comments (nested block comments included) and string literals.

    Newlines are kept, so line numbers still match the file.
    """
    output = []
    index = 0
    depth = 0
    while index < len(text):
        char = text[index]
        pair = text[index : index + 2]
        if depth:
            if pair == "/-":
                depth += 1
                output.append("  ")
                index += 2
            elif pair == "-/":
                depth -= 1
                output.append("  ")
                index += 2
            else:
                output.append("\n" if char == "\n" else " ")
                index += 1
        elif pair == "/-":
            depth = 1
            output.append("  ")
            index += 2
        elif pair == "--":
            end = text.find("\n", index)
            end = len(text) if end == -1 else end
            output.append(" " * (end - index))
            index = end
        elif char == '"':
            end = index + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            output.append(" " * (end + 1 - index))
            index = end + 1
        elif char == "'" and re.match(r"'(?:\\.|[^\\'\n])'", text[index : index + 4]) and (
            index == 0 or not (text[index - 1].isalnum() or text[index - 1] in "_'!?")
        ):
            # A character literal, not the prime in a name such as `h'`.
            literal = re.match(r"'(?:\\.|[^\\'\n])'", text[index:]).group(0)
            output.append(" " * len(literal))
            index += len(literal)
        else:
            output.append(char)
            index += 1
    return "".join(output)


def scanned_dependencies() -> list[tuple[Path, str]]:
    """Each listed dependency's package directory and module prefix."""
    if not SCANNED_DEPENDENCIES.is_file():
        return []
    dependencies = []
    for line in SCANNED_DEPENDENCIES.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        match line.split():
            case [package, prefix]:
                dependencies.append((ROOT / ".lake" / "packages" / package, prefix))
            case _:
                raise SystemExit(f"proof source check: malformed line in {SCANNED_DEPENDENCIES}: {line}")
    return dependencies


def imported_dependency_modules(files: list[Path], directory: Path, prefix: str) -> list[str]:
    """The modules with `prefix` in `directory` that the files import, followed transitively."""
    pattern = re.compile(rf"^import\s+({re.escape(prefix)}(?:\.[\w.]+)?)\s*$", re.MULTILINE)
    pending = [name for path in files for name in pattern.findall(path.read_text(encoding="utf-8"))]
    found: set[str] = set()
    while pending:
        module = pending.pop()
        if module in found:
            continue
        found.add(module)
        path = directory / (module.replace(".", "/") + ".lean")
        if not path.is_file():
            raise SystemExit(f"proof source check: {module} is imported but {path} is missing; run `lake env true`")
        pending.extend(pattern.findall(path.read_text(encoding="utf-8")))
    if not found:
        raise SystemExit(f"proof source check: {SCANNED_DEPENDENCIES.name} lists {directory.name}, "
                         f"but no proof imports a {prefix} module")
    return sorted(found)


def main() -> int:
    # Run from anywhere else, the scan would find no proofs and pass vacuously.
    if not (ROOT / "lakefile.toml").is_file():
        raise SystemExit(f"proof source check: run from the project root; {ROOT} has no lakefile.toml")
    own_files = sorted((ROOT / PROOF_DIRECTORY).rglob("*.lean"))
    if not own_files:
        raise SystemExit(f"proof source check: no Lean files under {ROOT / PROOF_DIRECTORY}")
    dependencies = [(directory, imported_dependency_modules(own_files, directory, prefix))
                    for directory, prefix in scanned_dependencies()]
    modules = [module for _, found in dependencies for module in found]
    if sys.argv[1:] == ["--dependency-modules"]:
        print("\n".join(modules))
        return 0
    if sys.argv[1:]:
        print(__doc__, file=sys.stderr)
        return 2
    dependency_files = [directory / (module.replace(".", "/") + ".lean")
                        for directory, found in dependencies for module in found]
    files = own_files + dependency_files
    lakefile = ROOT / "lakefile.toml"
    failures = []
    for path in [*files, lakefile]:
        relative = path.relative_to(ROOT)
        text = path.read_text(encoding="utf-8")
        code = text if path == lakefile else strip_comments_and_strings(text)
        rules = FORBIDDEN if path == lakefile else FORBIDDEN + FORBIDDEN_IN_LEAN
        if path != lakefile and unreviewed_elaborator(path, code):
            failures.append(f"{relative}: unreviewed elaborator or macro rules")
        for line_number, line in enumerate(code.splitlines(), start=1):
            for pattern, reason in rules:
                if re.search(pattern, line):
                    failures.append(f"{relative}:{line_number}: {reason}: {text.splitlines()[line_number - 1].strip()}")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        print(f"proof source check: {len(failures)} forbidden shortcut(s)", file=sys.stderr)
        return 1
    print(f"proof source check: OK: {len(files)} Lean files ({len(dependency_files)} from "
          "mathematical dependencies) have no forbidden shortcuts.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
