"""Resolve, display and compare starter specifications using Lean's approval digest."""

from difflib import unified_diff
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile


APPROVALS = Path("proof/Routines/approved-statements.txt")
SNAPSHOTS = Path("proof/Routines/approval-snapshots")
PINS = ("lean-toolchain", "lake-manifest.json")
IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_]*"
LEAN_NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
SPEC_MODULE = rf"Routines(?:\.{IDENTIFIER})+\.Spec"
RECORD_MARKER = "RISCFREE statement record: "
SNAPSHOT_COMMENT = "# review-snapshot-v1"
RETIRED_COMMENT = "# retired-approval-v1"
SHA256 = r"[0-9a-f]{64}"
APPROVAL_LOCK = Path("target/checks/statement-approval.lock")


def main():
    action, target, *arguments = sys.argv[1:]
    if action == "statement":
        print(inspect_statement("", specification_module(target), show=True)[2], end="")
        return

    symbol = target
    if not re.fullmatch(IDENTIFIER, symbol):
        sys.exit(f"invalid routine symbol: {symbol}")
    if action == "retire":
        if arguments:
            sys.exit("Usage: just retire-statement SYMBOL")
        retire_approval(symbol)
        return
    (target,) = arguments
    module = specification_module(target) if target else ""
    test_approval = os.environ.get("RISCFREE_APPROVE_IN_TEST") == "1"
    if action == "approve" and not test_approval and not (sys.stdin.isatty() and sys.stdout.isatty()):
        sys.exit("approve-statement: run this yourself, in a terminal; approvals are for people")

    sources = capture_sources() if action in ("approve", "review") else {}
    show = action == "review" or (action == "approve" and not test_approval)
    record, module, rendered = inspect_statement(symbol, module, show=show)
    if action == "digest":
        print(record)
    elif action == "review":
        require_unchanged(sources)
        review_changes(record, module, rendered, review_sources(sources, module))
    elif action == "approve":
        if not test_approval:
            print(rendered, end="")
            print(f"Digest record: {record}")
            if input(f"To approve this statement for {symbol}, type {symbol}: ") != symbol:
                sys.exit("approve-statement: not approved")
        save_approval(record, module, sources)


def specification_module(target):
    if target.endswith(".lean"):
        path = Path(target).resolve()
        try:
            relative = path.relative_to(Path("proof").resolve())
        except ValueError:
            sys.exit(f"specification path must be under proof/Routines: {target}")
        if not path.is_file() or any(not re.fullmatch(IDENTIFIER, part)
                                     for part in relative.with_suffix("").parts):
            sys.exit(f"invalid Lean specification path: {target}")
        target = ".".join(relative.with_suffix("").parts)
    if not re.fullmatch(SPEC_MODULE, target):
        sys.exit(f"expected a Routines.<Name>.Spec module or its .lean path, got: {target}")
    return target


def inspect_statement(symbol, module, *, show):
    # Explicit targets work before any certificate is registered. The
    # shorthand reads the elaborated registry that verification itself uses.
    imported = module or "Routines"
    build = subprocess.run(["lake", "build", "--rehash", imported], stdout=sys.stderr)
    if build.returncode and not module:
        sys.exit("could not build the registry; pass the specification module or .lean path explicitly")
    build.check_returncode()
    source = f"import {imported}\n" + Path("infrastructure/scripts/StatementDigest.lean").read_text()
    source += "\nopen Lean.Elab.Command\nset_option pp.fieldNotation false\n"
    if not symbol:
        source += f'run_cmd StatementDigest.printReview "{module}".toName\n'
    else:
        source += "run_cmd do\n"
        if module:
            source += f'  let statement := "{module}".toName\n'
        else:
            source += (
                f'  let entries := Routines.registry.filter (fun entry => entry.symbol == "{symbol}")\n'
                '  let [entry] := entries\n'
                f'    | throwError "expected one registry entry for {symbol}; '
                'pass the specification module or .lean path explicitly"\n'
                '  let statement := entry.statement\n'
            )
        source += (
            '  let moduleName ← liftCoreM (StatementDigest.moduleOf (← getEnv) statement)\n'
            f'  let digest ← liftCoreM (StatementDigest.compute "{symbol}" statement)\n'
        )
        if show:
            source += "  StatementDigest.printReview statement\n"
        source += f'  IO.println s!"{RECORD_MARKER}{symbol} {{statement}} {{digest}} {{moduleName}}"\n'

    lean = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          input=source, text=True, stdout=subprocess.PIPE)
    if lean.returncode:
        print(lean.stdout, file=sys.stderr, end="")
        lean.check_returncode()
    if not symbol:
        return "", module, lean.stdout
    records = [line.removeprefix(RECORD_MARKER) for line in lean.stdout.splitlines()
               if line.startswith(RECORD_MARKER)]
    if len(records) != 1:
        sys.exit(f"could not read the approval digest for {symbol}")
    fields = records[0].split()
    if (len(fields) != 4 or fields[0] != symbol or (module and fields[1] != module)
            or not re.fullmatch(SHA256, fields[2])
            or not all(re.fullmatch(LEAN_NAME, name) for name in (fields[1], fields[3]))):
        sys.exit(f"invalid approval digest record for {symbol}")
    rendered = "".join(line for line in lean.stdout.splitlines(keepends=True)
                       if not line.startswith(RECORD_MARKER))
    return " ".join(fields[:3]), fields[3], rendered


def capture_sources():
    # Read the working files, including untracked sources. Keep the exact
    # bytes of UTF-8 text, including its line endings.
    return {str(path): path.read_bytes().decode("utf-8")
            for path in sorted(Path("proof").rglob("*.lean")) + [Path(pin) for pin in PINS]}


def review_sources(sources, module):
    spec = source_path(module)
    if spec not in sources:
        sys.exit(f"could not capture the specification source: {spec}")
    return {path: text for path, text in sources.items()
            if path == spec or path.startswith("proof/Riscfree/") or path in PINS}


def require_unchanged(sources):
    if capture_sources() != sources:
        sys.exit("Lean sources or pins changed during review. Run the command again.")


def snapshot_directory(symbol):
    return SNAPSHOTS / symbol


def atomic_write(path, contents):
    with NamedTemporaryFile(dir=path.parent, delete=False) as output:
        temporary = Path(output.name)
        try:
            output.write(contents)
            output.close()
            if path.exists():
                temporary.chmod(path.stat().st_mode & 0o777)
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def save_approval(record, module, sources):
    symbol, statement, digest = record.split()
    APPROVAL_LOCK.parent.mkdir(parents=True, exist_ok=True)
    with APPROVAL_LOCK.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        require_unchanged(sources)
        lines = APPROVALS.read_text(encoding="utf-8").splitlines()
        prefix = [*SNAPSHOT_COMMENT.split(), symbol]
        lines = [line for line in lines if line.split()[:1] not in ([symbol], [statement])
                 and line.split()[:len(prefix)] != prefix]
        captured = {"approval": record, "sources": review_sources(sources, module)}
        contents = (json.dumps(captured, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
        checksum = sha256(contents).hexdigest()
        directory = snapshot_directory(symbol)
        directory.mkdir(parents=True, exist_ok=True)
        snapshot = directory / f"{checksum}.json"
        # Publish the immutable snapshot before replacing the record and its
        # pointer together. Lean ignores the snapshot comment.
        atomic_write(snapshot, contents)
        reference = f"{SNAPSHOT_COMMENT} {symbol} {digest} {checksum}"
        atomic_write(APPROVALS, ("\n".join(lines + [record, reference]) + "\n").encode("utf-8"))
        retired = [line.split() for line in lines]
        prefix = [*RETIRED_COMMENT.split(), symbol]
        retained = {f"{fields[5]}.json" for fields in retired
                    if fields[:len(prefix)] == prefix and len(fields) >= 6
                    and re.fullmatch(SHA256, fields[5])}
        retained.add(snapshot.name)
        for outdated in directory.glob("*.json"):
            if outdated.name not in retained:
                outdated.unlink()
    print(f"approved {record}")
    print(f"Saved review sources to {snapshot}. Commit it with {APPROVALS}.")


def retire_approval(symbol):
    """Remove an obsolete active approval while retaining its review snapshot."""
    if not (sys.stdin.isatty() and sys.stdout.isatty()):
        sys.exit("retire-statement: run this yourself, in a terminal")
    text = APPROVALS.read_bytes().decode("utf-8")
    recorded = approval_for(text, symbol)
    if recorded is None:
        sys.exit(f"retire-statement: no active approval for {symbol}")
    checksum = snapshot_checksum(text, recorded)
    print(f"Active approval: {recorded}")
    if checksum:
        print(f"Recorded review snapshot: {snapshot_directory(symbol) / (checksum + '.json')}")
    if input(f"To retire this approval, type {symbol}: ") != symbol:
        sys.exit("retire-statement: approval retained")

    APPROVAL_LOCK.parent.mkdir(parents=True, exist_ok=True)
    with APPROVAL_LOCK.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        text = APPROVALS.read_bytes().decode("utf-8")
        if approval_for(text, symbol) != recorded or snapshot_checksum(text, recorded) != checksum:
            sys.exit("retire-statement: approval changed during review; run the command again")
        prefix = [*SNAPSHOT_COMMENT.split(), symbol]
        lines = []
        for line in text.splitlines(keepends=True):
            if line.split()[:1] == [symbol]:
                body = line.rstrip("\r\n")
                ending = line[len(body):]
                archived = f"{RETIRED_COMMENT} {recorded}"
                if checksum:
                    archived += f" {checksum}"
                _, separator, comment = body.partition("#")
                if separator:
                    archived += f" #{comment}"
                lines.append(archived + ending)
            elif line.split()[:len(prefix)] != prefix:
                lines.append(line)
        atomic_write(APPROVALS, "".join(lines).encode("utf-8"))
    print(f"Retired the approval for {symbol}. Review and commit {APPROVALS}.")


def approval_for(text, symbol):
    records = [line.split("#", 1)[0].split() for line in text.splitlines()]
    matches = [fields for fields in records if fields[:1] == [symbol]]
    if not matches:
        return None
    if (len(matches) != 1 or len(matches[0]) != 3
            or not re.fullmatch(LEAN_NAME, matches[0][1])
            or not re.fullmatch(SHA256, matches[0][2])):
        sys.exit(f"{APPROVALS}: invalid or duplicate approval for {symbol}")
    return " ".join(matches[0])


def review_changes(record, module, rendered, current_sources):
    symbol, statement, digest = record.split()
    print(f"Current specification: {statement} ({source_path(module)})")
    print(f"Current digest: {digest}")
    try:
        approvals = APPROVALS.read_text(encoding="utf-8")
    except FileNotFoundError:
        approvals = ""
    approved = approval_for(approvals, symbol)
    if approved:
        print(f"Recorded approval: {approved}")
        if approved == record:
            print("The current digest matches the recorded approval.")
        else:
            print("The specification or its dependencies differ from the recorded approval.")
    else:
        print(f"No recorded approval for {symbol}.")

    try:
        previous_sources = approved_sources(approvals, approved)
    except (OSError, ValueError) as error:
        print(f"Saved source snapshot is inconsistent or unreadable ({error}).")
        previous_sources = None
    if previous_sources is None:
        print("No source snapshot is available for this approval. Review the complete specification below.")
        print(rendered, end="")
        return
    print("Source changes since approval (including the shared machine contract and dependency pins):")
    paths = previous_sources.keys() | current_sources.keys()
    if approved == record:
        modules = re.findall(rf"━━ module ({LEAN_NAME}) ━━", rendered)
        if modules:
            paths &= {source_path(name) for name in [module, *modules]} | set(PINS)
    changed = False
    for path in sorted(paths):
        previous = previous_sources.get(path)
        current = current_sources.get(path)
        if previous != current:
            changed = True
            diff = unified_diff((previous or "").splitlines(keepends=True),
                                (current or "").splitlines(keepends=True),
                                f"approved/{path}" if previous is not None else "/dev/null",
                                f"current/{path}" if current is not None else "/dev/null")
            for line in diff:
                if line.endswith("\n"):
                    print(line, end="")
                else:
                    print(line)
                    print("\\ No newline at end of file")
    if not changed:
        print("No source differences in the reviewed files.")
    if approved != record and not changed:
        print("Review the complete current specification and shared definitions below.")
        print(rendered, end="")


def snapshot_checksum(approvals, approved):
    symbol, _, digest = approved.split()
    prefix = [*SNAPSHOT_COMMENT.split(), symbol]
    references = [line.split()[len(prefix):] for line in approvals.splitlines()
                  if line.split()[:len(prefix)] == prefix]
    if not references:
        return None
    if (len(references) != 1 or len(references[0]) != 2 or references[0][0] != digest
            or not re.fullmatch(SHA256, references[0][1])):
        raise ValueError("snapshot reference does not match the recorded approval")
    return references[0][1]


def approved_sources(approvals, approved):
    if approved is None:
        return None
    checksum = snapshot_checksum(approvals, approved)
    if checksum is None:
        return None
    symbol = approved.split()[0]
    snapshot = snapshot_directory(symbol) / f"{checksum}.json"
    try:
        contents = snapshot.read_bytes()
    except FileNotFoundError:
        return None
    if sha256(contents).hexdigest() != checksum:
        raise ValueError(f"{snapshot}: snapshot checksum differs")
    captured = json.loads(contents)
    if not isinstance(captured, dict) or captured.get("approval") != approved:
        raise ValueError(f"{snapshot}: snapshot does not match the recorded approval")
    sources = captured.get("sources")
    if not isinstance(sources, dict) or any(not isinstance(text, str) for text in sources.values()):
        raise ValueError(f"{snapshot}: invalid snapshot source contents")
    return sources


def source_path(module):
    return f"proof/{module.replace('.', '/')}.lean"


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(f"{error.cmd[0]} failed (exit {error.returncode})")
    except (EOFError, OSError, ValueError) as error:
        sys.exit(str(error) or "no approval recorded")
