#!/usr/bin/env python3
"""Check specifications, shared specification definitions, and formal composition statements.

Usage: python3 infrastructure/scripts/check_specs.py [--no-build] [--sequential] [module-or-path ...]

Run from the project root. With no arguments, checks all Lean files under:
- `proof/Riscfree/Spec/` (shared specification definitions)
- `proof/Routines/**/Spec.lean` (routine behavioral specifications)
- `proof/Routines/Composition/` (formal composition statements)

With `--no-build`, an artifact that is not up to date fails the check.
With `--sequential`, the closure check and the axiom audit run one after the
other instead of together.

This check is independent of machine-code proofs, `proof/Routines.lean`,
`proof/Routines/approved-statements.txt`, Cargo, and QEMU, so it works after
replacing Rust code and before reconciling routine registrations or approvals.
"""

from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryFile

sys.dont_write_bytecode = True

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import check_proof_sources  # noqa: E402

PROOF_DIR = Path("proof")
IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_]*"
LEAN_NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
SPEC_MODULE = rf"Routines(?:\.{IDENTIFIER})+\.Spec"
COMPOSITION_MODULE = rf"Routines\.Composition(?:\.{IDENTIFIER})*"


def discover_default_files() -> list[Path]:
    files: set[Path] = set()
    for directory in (PROOF_DIR / "Riscfree/Spec", PROOF_DIR / "Routines/Composition"):
        if directory.is_dir():
            files.update(directory.rglob("*.lean"))
    routines_dir = PROOF_DIR / "Routines"
    if routines_dir.is_dir():
        files.update(routines_dir.rglob("Spec.lean"))
    # No composition statement belongs here. Find it, so that the check refuses it.
    if (routines_dir / "Composition.lean").is_file():
        files.add(routines_dir / "Composition.lean")
    return sorted(files)


def resolve_target(target: str) -> tuple[str, Path]:
    if target.endswith(".lean"):
        path = Path(target).resolve()
        try:
            relative = path.relative_to(PROOF_DIR.resolve())
        except ValueError:
            sys.exit(f"check-specs: path must be under proof/: {target}")
        if not path.is_file():
            sys.exit(f"check-specs: file does not exist: {target}")
        parts = relative.with_suffix("").parts
        if any(not re.fullmatch(IDENTIFIER, part) for part in parts):
            sys.exit(f"check-specs: invalid Lean module path: {target}")
        return ".".join(parts), PROOF_DIR / relative
    if not re.fullmatch(LEAN_NAME, target):
        sys.exit(f"check-specs: expected a Lean module name or .lean path, got: {target}")
    path = PROOF_DIR.joinpath(*target.split(".")).with_suffix(".lean")
    if not path.is_file():
        sys.exit(f"check-specs: module file does not exist: {path}")
    return target, path


def path_to_module(path: Path) -> str:
    relative = path.resolve().relative_to(PROOF_DIR.resolve())
    return ".".join(relative.with_suffix("").parts)


def audit_sources(files: list[Path]) -> None:
    problems: list[str] = []
    scan_files = list(files)
    lakefile = Path("lakefile.toml")
    if lakefile.is_file():
        scan_files.append(lakefile)
    for path in scan_files:
        text = path.read_text(encoding="utf-8")
        cleaned = check_proof_sources.strip_comments_and_strings(text) if path.suffix == ".lean" else text
        rules = check_proof_sources.FORBIDDEN + (check_proof_sources.FORBIDDEN_IN_LEAN if path.suffix == ".lean" else [])
        if path.suffix == ".lean" and check_proof_sources.unreviewed_elaborator(path.resolve(), cleaned):
            problems.append(f"{path}: unreviewed elaborator or macro rules")
        for number, line in enumerate(cleaned.splitlines(), start=1):
            for pattern, reason in rules:
                if re.search(pattern, line):
                    problems.append(f"{path}:{number}: {reason}")
    if problems:
        sys.exit("check-specs: proof source audit failed:\n  " + "\n  ".join(problems))


def start_spec_closures(spec_modules: list[str], composition_modules: list[str]) -> subprocess.Popen | None:
    if not spec_modules and not composition_modules:
        return None
    imports = "\n".join(f"import {mod}" for mod in spec_modules + composition_modules)
    script = (
        imports
        + "\n"
        + (SCRIPTS_DIR / "StatementDigest.lean").read_text(encoding="utf-8")
        + "\nopen Lean.Elab.Command\n"
        + "run_cmd do\n"
        + "  let env ← getEnv\n"
        + "  let encodings ← StatementDigest.newEncodings\n"
    )
    for mod in spec_modules:
        script += (
            f'  let stmt := "{mod}".toName\n'
            "  liftCoreM do\n"
            "    StatementDigest.behaviorType env stmt\n"
            "    let specModule ← StatementDigest.moduleOf env stmt\n"
            "    StatementDigest.checkImports env specModule [specModule] {}\n"
            "    let _ ← StatementDigest.declarations env specModule [stmt, ``Riscfree.RV32.VerifiedCall] {} #[] encodings\n"
            f'  IO.println "check-specs: closure OK: {mod}"\n'
        )
    # A composition may use linked images. Any of the project's serves here:
    # only the registry, which this check does not read, says which are registered.
    for mod in composition_modules:
        script += (
            f'  liftCoreM (StatementDigest.checkCompositionClosures "{mod}".toName encodings)\n'
            f'  IO.println "check-specs: closure OK: {mod}"\n'
        )
    # A file, unlike a pipe, needs no writer while the axiom audit runs.
    with TemporaryFile("w+", encoding="utf-8") as source:
        source.write(script)
        source.seek(0)
        return subprocess.Popen(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], stdin=source)


def main() -> int:
    if not PROOF_DIR.is_dir():
        sys.exit("check-specs: run from the project root")
    arguments = [arg for arg in sys.argv[1:] if arg not in ("--no-build", "--sequential")]
    # For callers that may run only one Lean process at a time.
    sequential = "--sequential" in sys.argv[1:]
    # For callers that have built the proofs and read them at the same time.
    no_build = ["--no-build"] if "--no-build" in sys.argv[1:] else []
    if arguments:
        pairs = [resolve_target(arg) for arg in arguments]
    else:
        files = discover_default_files()
        if not files:
            sys.exit("check-specs: no specification or composition files found under proof/")
        pairs = [(path_to_module(path), path) for path in files]

    # Deduplicate preserving sorted module order.
    by_module = dict(sorted(pairs))
    modules = list(by_module.keys())
    files = list(by_module.values())
    composition_modules = [mod for mod in modules if re.fullmatch(COMPOSITION_MODULE, mod)]
    spec_modules = [mod for mod in modules
                    if re.fullmatch(SPEC_MODULE, mod) and mod not in composition_modules]

    audit_sources(files)
    print(f"check-specs: source audit OK ({len(files)} files)")

    build = subprocess.run(["bash", str(SCRIPTS_DIR / "lake_rehash.sh"), *no_build, *modules], check=False)
    if build.returncode != 0:
        return build.returncode

    # Both only read the modules just built. Wait for both before judging either.
    closures = start_spec_closures(spec_modules, composition_modules)
    if closures and sequential:
        closures.wait()
    audit = subprocess.run(
        ["lake", "env", "lean", "--run", str(SCRIPTS_DIR / "AxiomAudit.lean"), "--only", *modules],
        check=False,
    )
    closure_status = closures.wait() if closures else 0
    if audit.returncode != 0 or closure_status != 0:
        return audit.returncode or closure_status

    print(f"check-specs: PASS ({len(modules)} modules, {len(spec_modules)} behavioral specifications, "
          f"{len(composition_modules)} composition modules)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
