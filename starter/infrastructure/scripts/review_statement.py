"""Resolve, display and compare starter specifications using Lean's approval digest."""

from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile, TemporaryDirectory


APPROVALS = Path("proof/Routines/approved-statements.txt")
SNAPSHOTS = Path("proof/Routines/approval-snapshots")
PINS = ("lean-toolchain", "lake-manifest.json")
IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_]*"
LEAN_NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
SPEC_MODULE = rf"Routines(?:\.{IDENTIFIER})+\.Spec"
COMPOSITION_MODULES = "Routines.Composition."
SNAPSHOT_COMMENT = "# review-snapshot-v1"
RETIRED_COMMENT = "# retired-approval-v1"
SHA256 = r"[0-9a-f]{64}"
APPROVAL_LOCK = Path("target/checks/statement-approval.lock")


# Set only by the internal action `review-after-rehash`, which `review_all` runs.
TRUST_FRESH_HASHES = False


def build_command(*modules):
    # A `review_all` worker: `review_all` has just built and rehashed everything
    # that its workers read together. So the worker checks that its modules are up
    # to date against those hashes, and neither builds nor rewrites a hash. Every
    # other use rehashes.
    if TRUST_FRESH_HASHES:
        return ["lake", "build", "--no-build", *modules]
    return ["bash", "infrastructure/scripts/lake_rehash.sh", *modules]


def review_all(directory, jobs="auto"):
    """Write the review of every registered statement to its own file, several at
    once. Each is exactly what `just review-statement NAME` prints. Approves nothing."""
    limit = int(subprocess.run([sys.executable, "-B", "infrastructure/scripts/job_limit.py", jobs, "8"],
                               stdout=subprocess.PIPE, text=True, check=True).stdout)
    # Every module a worker may read: the registry, and every composition module.
    modules = ["Routines"] + [".".join(path.relative_to("proof").with_suffix("").parts)
                              for path in sorted(Path("proof/Routines/Composition").rglob("*.lean"))]
    subprocess.run(["bash", "infrastructure/scripts/lake_rehash.sh", *modules], stdout=sys.stderr, check=True)
    names = run_lean("import Routines\nopen Lean Elab Command in\nrun_cmd do\n"
                     "  let review := toJson (Routines.registry.map (·.symbol) ++\n"
                     "    Routines.compositions.map (·.name))\n")
    if not names or any(not re.fullmatch(IDENTIFIER, name) for name in names):
        sys.exit("review-all: cannot read the registered names")
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)

    def review(name):
        with (directory / f"{name}.txt").open("w") as output, (directory / f"{name}.log").open("w") as log:
            return subprocess.run([sys.executable, "-B", __file__, "review-after-rehash", name, ""],
                                  stdout=output, stderr=log).returncode

    with ThreadPoolExecutor(limit) as pool:
        statuses = list(pool.map(review, names))
    for name, status in zip(names, statuses):
        print(f"{'FAIL' if status else 'OK  '} {directory / name}.txt")
    if any(statuses):
        sys.exit("review-all: some reviews failed; see their .log files")


def main():
    global TRUST_FRESH_HASHES
    if sys.argv[1:2] == ["review-all"]:
        review_all(*sys.argv[2:])
        return
    if sys.argv[1:2] == ["review-after-rehash"]:
        # Internal: a `review_all` worker. It reviews, and does nothing else.
        TRUST_FRESH_HASHES = True
        sys.argv[1] = "review"
    action, target, *arguments = sys.argv[1:]
    if action == "statement":
        show_review(inspect_statement("", specification_module(target), show=True)[2])
        return

    symbol = target
    if not re.fullmatch(IDENTIFIER, symbol):
        sys.exit(f"invalid routine symbol or composition name: {symbol}")
    if action == "retire":
        if arguments:
            sys.exit("Usage: just retire-statement SYMBOL")
        retire_approval(symbol)
        return
    (target,) = arguments
    composition = composition_target(target)
    if composition:
        if action != "review":
            sys.exit(f"register the composition statement in proof/Routines.lean, then run "
                     f"`just {action}-statement {symbol}` without a module: its digest names the "
                     "registered linked images")
        show_review(inspect_composition(*composition))
        print(f"This composition statement is not registered as {symbol}, or was named by its "
              "module. Only a registered one has a digest to approve.")
        return
    module = specification_module(target) if target else ""
    test_approval = os.environ.get("RISCFREE_APPROVE_IN_TEST") == "1"
    if action == "approve" and not test_approval and not (sys.stdin.isatty() and sys.stdout.isatty()):
        sys.exit("approve-statement: run this yourself, in a terminal; approvals are for people")

    sources = capture_sources() if action in ("approve", "review") else {}
    record, module, review = inspect_statement(symbol, module, show=action != "digest")
    if action == "digest":
        print(record)
    elif action == "review":
        require_unchanged(sources)
        review_changes(record, module, review, review_sources(sources, module))
    elif action == "approve":
        if not test_approval:
            show_review(review)
            print(f"Digest record: {record}")
            if input(f"To approve this statement for {symbol}, type {symbol}: ") != symbol:
                sys.exit("approve-statement: not approved")
        save_approval(record, module, sources, review)


def module_name(target):
    """The module that a .lean path names, or the target itself."""
    if not target.endswith(".lean"):
        return target
    path = Path(target).resolve()
    try:
        relative = path.relative_to(Path("proof").resolve())
    except ValueError:
        sys.exit(f"specification path must be under proof/Routines: {target}")
    if not path.is_file() or any(not re.fullmatch(IDENTIFIER, part)
                                 for part in relative.with_suffix("").parts):
        sys.exit(f"invalid Lean specification path: {target}")
    return ".".join(relative.with_suffix("").parts)


def specification_module(target):
    target = module_name(target)
    if not re.fullmatch(SPEC_MODULE, target):
        sys.exit(f"expected a Routines.<Name>.Spec module, a module or statement under "
                 f"Routines.Composition, or a .lean path, got: {target}")
    return target


def composition_target(target):
    """The module, and the statement if given, when the target is a composition's."""
    name = module_name(target)
    if not (name.startswith(COMPOSITION_MODULES) and re.fullmatch(LEAN_NAME, name)):
        return None
    if Path(source_path(name)).is_file():
        return name, ""
    # A statement's namespace need not be its module, so look for its text.
    words = re.compile(rf"\bdef\s+(?:[\w.]+\.)?{re.escape(name.rsplit('.', 1)[1])}\b")
    modules = [".".join(path.relative_to("proof").with_suffix("").parts)
               for path in sorted(Path("proof/Routines/Composition").rglob("*.lean"))
               if words.search(path.read_text(encoding="utf-8"))]
    if not modules:
        sys.exit(f"no module under proof/Routines/Composition defines {name}")
    return modules, name


def inspect_composition(modules, statement):
    """The review of a composition statement that needs no registry."""
    modules = [modules] if isinstance(modules, str) else modules
    build = subprocess.run(build_command(*modules), stdout=sys.stderr)
    build.check_returncode()
    source = "".join(f"import {module}\n" for module in modules)
    source += lean_source("StatementDigest", "StatementReview")
    source += "\nopen Lean Elab Command in\nrun_cmd do\n"
    if statement:
        source += f'  let statement := "{statement}".toName\n'
    else:
        source += (
            f'  let candidates ← liftCoreM (StatementDigest.candidateStatements "{modules[0]}".toName)\n'
            '  let [statement] := candidates\n'
            f'    | throwError "{modules[0]} defines several statements, or none: name one of {{candidates}}"\n'
        )
    source += ("  let images ← liftCoreM StatementDigest.provisionalImages\n"
               "  let review ← StatementReview.compositionReview images statement\n")
    return run_lean(source)


def inspect_statement(symbol, module, *, show):
    # Explicit targets work before any certificate is registered. The
    # shorthand reads the elaborated registry that verification itself uses.
    imported = module or "Routines"
    build = subprocess.run(build_command(imported), stdout=sys.stderr)
    if build.returncode and not module:
        sys.exit("could not build the registry; pass the specification module or .lean path explicitly")
    build.check_returncode()
    source = f"import {imported}\n" + lean_source("StatementDigest", "StatementReview")
    if not module:
        # The registry also holds composition statements, whose digests name
        # the registered images as the checker reads them.
        source += lean_source("RoutineChecks")
    source += ("\nopen Lean Elab Command in\nrun_cmd do\n"
               "  let encodings ← StatementDigest.newEncodings\n")
    if not symbol:
        source += f'  let review ← StatementReview.routineReview "{module}".toName (encodings := encodings)\n'
        return "", module, run_lean(source)
    routine = "StatementReview.routineReview statement (encodings := encodings)"
    if module:
        source += (f'  let statement := "{module}".toName\n'
                   f'  let digest ← liftCoreM (StatementDigest.compute "{symbol}" statement encodings)\n')
        review = routine
    else:
        source += f'  let (statement, digest) ← liftCoreM (RoutineChecks.registered "{symbol}" encodings)\n'
        review = (f'if Routines.compositions.any (·.name == "{symbol}") then\n'
                  "      StatementReview.compositionReview (← liftCoreM RoutineChecks.linkedImages) statement (encodings := encodings)\n"
                  f"    else {routine}")
    source += "  let moduleName ← liftCoreM (StatementDigest.moduleOf (← getEnv) statement)\n"
    source += f"  let shown ← {review if show else 'pure (Json.mkObj [])'}\n"
    source += ('  let review := Json.mkObj [("statement", statement.toString), ("digest", digest),\n'
               '    ("module", moduleName.toString), ("review", shown)]\n')
    result = run_lean(source)
    statement, digest, defined = result["statement"], result["digest"], result["module"]
    if ((module and statement != module) or not re.fullmatch(SHA256, digest)
            or not all(re.fullmatch(LEAN_NAME, name) for name in (statement, defined))):
        sys.exit(f"invalid approval digest record for {symbol}")
    return f"{symbol} {statement} {digest}", defined, result["review"]


def lean_source(*names):
    return "".join(Path(f"infrastructure/scripts/{name}.lean").read_text(encoding="utf-8")
                   for name in names)


def run_lean(source):
    """The JSON value `review` that the command at the end of `source` computes."""
    with TemporaryDirectory() as directory:
        output = Path(directory) / "review.json"
        source += f"  IO.FS.writeFile {json.dumps(str(output))} review.compress\n"
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                       input=source, text=True, stdout=sys.stderr, check=True)
        return json.loads(output.read_text(encoding="utf-8"))


def show_review(review):
    """Print a whole review: the readable form with its source, then the explicit form."""
    explicit, readable, source = review["explicit"], review["readable"], review["source"]
    print("This review has two parts. The first is for reading. The second is what an approval covers.\n")
    print("════ Readable form ════")
    print("Lean's usual display, and the source (marked ┊). Both leave out arguments that Lean infers,")
    print("such as instances, and the source may mean something else than it seems to. Compare each")
    print("definition with its explicit form.")
    current = None
    for declaration in explicit["declarations"]:
        name = declaration["name"]
        if name not in readable:
            continue
        if declaration["module"] != current:
            current = declaration["module"]
            print(f"\n━━ module {current} ━━")
        print(f"\n{readable[name]}")
        for line in source.get(name, "").splitlines():
            print(f"    ┊ {line}")
    print("\n════ Explicit form: what an approval covers ════")
    print("Every declaration of this project that the statement uses, with every argument, instance and")
    print("universe. `x#2` is the variable x, bound inside two other binders.\n")
    for image in explicit["images"]:
        print(image)
    if explicit["images"]:
        print("The approval covers these names and not the code, which the check of the linked bytes covers.")
    current = None
    for declaration in explicit["declarations"]:
        section = (declaration["generated"], declaration["module"])
        if section != current:
            current = section
            made = ": made by Lean from the definitions above" if declaration["generated"] else ""
            print(f"\n━━ module {declaration['module']}{made} ━━")
        print(f"\n{declaration['text']}")
    print("\n━━ pinned dependencies ━━")
    packages = sorted({module.split(".")[0] for module in explicit["pinned"]})
    print(f"The approval also covers definitions from {', '.join(packages)}. They are not shown: the")
    print(f"dependency pins fix them, and the approval saves their hashes ({len(explicit['pinned'])} modules).")


def approved_review(review, sources):
    """What to keep of a review: what the approval covers, and its readable form."""
    pins = {path: sha256(sources[path].encode("utf-8")).hexdigest() for path in PINS}
    return {"explicit": {**review["explicit"], "pins": pins}, "readable": review["readable"]}


def compare_reviews(previous, current):
    """Print how what the approval covers changed. Returns whether the digest must
    differ, and the changes that cannot be shown."""
    old, new = previous["explicit"], current["explicit"]
    changed, unexplained = False, []
    if old["images"] != new["images"]:
        changed = True
        print_diff("\n".join(old["images"]) + "\n", "\n".join(new["images"]) + "\n", "linked images")
    for path in PINS:
        if old["pins"].get(path) != new["pins"].get(path):
            changed = True
            print(f"{path} changed. Its differences are with the sources below.")
    pins_changed = old["pins"] != new["pins"]
    before, after = ({entry["name"]: entry for entry in explicit["declarations"]} for explicit in (old, new))
    for side, explicit, by_name in (("approved", old, before), ("current", new, after)):
        if len(by_name) != len(explicit["declarations"]):
            shown = [entry["name"] for entry in explicit["declarations"]]
            repeated = sorted(name for name in by_name if shown.count(name) > 1)
            unexplained.append(f"the {side} review shows several declarations under one name: "
                               + ", ".join(repeated))
    names = list(after) + [name for name in before if name not in after]
    definitions_changed = False
    for name in names:
        was, now = before.get(name), after.get(name)
        if was and now and (was["sha256"], was["text"]) == (now["sha256"], now["text"]):
            continue
        if was and now and was["sha256"] == now["sha256"]:
            print(f"\n{name}: only names of bound variables or the display changed, which no approval covers.")
        elif was and now and was["text"] == now["text"]:
            unexplained.append(f"{name} changed, but its explicit form did not")
            continue
        else:
            changed = definitions_changed = True
            print(f"\n{name}: {'changed' if was and now else 'added' if now else 'removed'}")
            forms = [side["readable"].get(name) for side in (previous, current)]
            if forms[0] != forms[1]:
                print_diff(*(form and form + "\n" for form in forms), f"readable form of {name}")
            elif forms[0] is not None:
                print("The readable form did not change. The explicit form did:")
        print_diff(*(entry and entry["text"] + "\n" for entry in (was, now)), f"explicit form of {name}")
    modules = sorted(module for module in old["pinned"].keys() | new["pinned"].keys()
                     if old["pinned"].get(module) != new["pinned"].get(module))
    if modules:
        if pins_changed or definitions_changed:
            changed = True
            print(f"\nThe definitions used from these pinned modules differ: {', '.join(modules)}")
        else:
            unexplained.append("definitions of pinned dependencies changed, but no pin did: "
                               + ", ".join(modules))
    return changed, unexplained


def capture_sources():
    # Read the working files, including untracked sources. Keep the exact
    # bytes of UTF-8 text, including its line endings.
    return {str(path): path.read_bytes().decode("utf-8")
            for path in sorted(Path("proof").rglob("*.lean")) + [Path(pin) for pin in PINS]}


def review_sources(sources, module):
    spec = source_path(module)
    if spec not in sources:
        sys.exit(f"could not capture the specification source: {spec}")
    shared = ["proof/Riscfree/"]
    composition = module.startswith(COMPOSITION_MODULES)
    if composition:
        shared.append(source_path(COMPOSITION_MODULES).removesuffix(".lean"))
    return {path: text for path, text in sources.items()
            if path == spec or path.startswith(tuple(shared)) or path in PINS
            or (composition and Path(path).name == "Spec.lean")}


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


def save_approval(record, module, sources, review):
    symbol, statement, digest = record.split()
    APPROVAL_LOCK.parent.mkdir(parents=True, exist_ok=True)
    with APPROVAL_LOCK.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        require_unchanged(sources)
        lines = APPROVALS.read_text(encoding="utf-8").splitlines()
        prefix = [*SNAPSHOT_COMMENT.split(), symbol]
        lines = [line for line in lines if line.split()[:1] not in ([symbol], [statement])
                 and line.split()[:len(prefix)] != prefix]
        captured = {"approval": record, "review": approved_review(review, sources),
                    "sources": review_sources(sources, module)}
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


def review_changes(record, module, review, current_sources):
    """Show what changed since the approval, or the whole review if that cannot
    be shown. Exits with an error if a digest changed without a visible reason."""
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
        previous = approved_snapshot(approvals, approved)
    except (OSError, ValueError) as error:
        print(f"Saved source snapshot is inconsistent or unreadable ({error}).")
        previous = None
    if previous is None:
        print("No source snapshot is available for this approval. Review the complete specification below.")
        show_review(review)
        return
    # What the approval covers comes first. Source text can change without
    # changing it, and it can change without the source.
    previous_review = previous.get("review")
    problems = []
    if previous_review is None:
        print("This approval was recorded without its explicit form. Only the sources can be compared.")
    else:
        print("Changes in what the approval covers:")
        changed, problems = compare_reviews(previous_review, approved_review(review, current_sources))
        # The approved names are part of the digest too.
        changed = changed or approved.split()[:2] != record.split()[:2]
        if not changed and not problems:
            if approved == record:
                print("None.")
            else:
                problems.append("the digest changed, but nothing that the review shows did")
        elif approved == record:
            problems.append("the digest did not change, although what it covers did")
    print("Source changes since approval (including the shared machine contract and dependency pins):")
    previous_sources = previous["sources"]
    paths = previous_sources.keys() | current_sources.keys()
    if approved == record:
        modules = {declaration["module"] for declaration in review["explicit"]["declarations"]}
        paths &= {source_path(name) for name in {module, *modules}} | set(PINS)
    changes = [print_diff(previous_sources.get(path), current_sources.get(path), path)
               for path in sorted(paths)]
    if not any(changes):
        print("No source differences in the reviewed files.")
    if problems or (approved != record and previous_review is None):
        print("Review the complete current specification and shared definitions below.")
        show_review(review)
    if problems:
        sys.exit("review-statement: CANNOT EXPLAIN what changed since the approval:\n  "
                 + "\n  ".join(problems)
                 + "\nDo not approve on the strength of the differences shown.")


def print_diff(previous, current, name):
    """Print how a text changed, if it did. A missing one is None."""
    if previous == current:
        return False
    diff = unified_diff((previous or "").splitlines(keepends=True),
                        (current or "").splitlines(keepends=True),
                        f"approved/{name}" if previous is not None else "/dev/null",
                        f"current/{name}" if current is not None else "/dev/null")
    for line in diff:
        if line.endswith("\n"):
            print(line, end="")
        else:
            print(line)
            print("\\ No newline at end of file")
    return True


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
    snapshot = approved_snapshot(approvals, approved)
    return None if snapshot is None else snapshot["sources"]


def approved_snapshot(approvals, approved):
    """The saved sources, and the saved review where the approval recorded one."""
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
    if "review" in captured and not valid_review(captured["review"]):
        raise ValueError(f"{snapshot}: invalid snapshot review contents")
    return captured


def valid_review(review):
    """Whether a saved review has the parts that `compare_reviews` reads."""
    def texts(value):
        return isinstance(value, dict) and all(isinstance(text, str) for text in value.values())
    if not isinstance(review, dict) or not isinstance(review.get("explicit"), dict):
        return False
    explicit = review["explicit"]
    declarations, images = explicit.get("declarations"), explicit.get("images")
    return (texts(review.get("readable")) and texts(explicit.get("pins")) and texts(explicit.get("pinned"))
            and isinstance(images, list) and all(isinstance(image, str) for image in images)
            and isinstance(declarations, list)
            and all(isinstance(entry, dict)
                    and all(isinstance(entry.get(key), str) for key in ("name", "module", "sha256", "text"))
                    for entry in declarations))


def source_path(module):
    return f"proof/{module.replace('.', '/')}.lean"


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(f"{error.cmd[0]} failed (exit {error.returncode})")
    except (EOFError, OSError, ValueError) as error:
        sys.exit(str(error) or "no approval recorded")
