"""Write the standalone starter project from riscfree.

Usage: python3 scripts/export_starter.py [--allow-dirty]
           [--experiment <name> --variant proof-free|solved] <output directory>

The export combines three sources:

* the riscfree files listed in `starter/export-allowlist.txt`, copied verbatim;
* every file under `starter/` except the allowlist, with that prefix removed;
* generated files: `lake-manifest.json` (riscfree's, with the packages that
  only riscfree requires removed) and `infrastructure/RISCFREE_EXPORT.toml`,
  which records the starter's version (from `starter/VERSION`),
  riscfree's version (from riscfree's `lakefile.toml`), the riscfree commit,
  and the SHA-256 of every exported file.

File contents come from Git's `HEAD`, never from the working tree, so build
artifacts, ignored files, and uncommitted edits cannot leak into an export.
The export refuses to run if any exported path has uncommitted changes.
`--allow-dirty` reads the working tree instead (tracked and untracked files
that Git does not ignore) and records `dirty = true`; use it only while
developing the starter.

Replacing an output directory never deletes anything the export did not
write. An existing directory must be empty or hold a previous export. Then
only the files that the previous `RISCFREE_EXPORT.toml` lists are removed
(earlier exports kept it at the root rather than under `infrastructure/`),
and only if each still has its recorded contents. A `.git` directory and
every other file are left alone. The export refuses if a Git repository in
the output directory has uncommitted changes, if a listed file was edited,
or if a new file would overwrite a file the previous export did not write.

The same commit always produces the same bytes: files are written in sorted
order, only the executable bit is kept, and nothing records a time.

Before writing, the export rejects content that must not reach the starter:
riscfree's own proofs (its population counts, collections, range insertion,
and RangeSetBlaze), private paths and e-mail addresses, imports of modules the export lacks, and
unexpectedly large files.

`--experiment <name>` writes one variant of an experiment defined in
`starter-experiments/<name>/` instead of the default starter (see
`starter-experiments/README.md`). The `solved` variant is the default export
with the experiment's `remove` paths deleted and its `solved/` files added.
The `proof-free` variant is the solved one without its `solution` paths, with
the experiment's `proof-free/` files added. Before writing a proof-free variant,
the export checks that it holds no solution file, no copy of one, and no name
that only the solution files declare. The marker also records the experiment
and the variant. The experiment's `starter_version` must equal `starter/VERSION`:
an experiment is validated against one starter version and is never generated
for another.

The default export also writes `infrastructure/experiments.json`, the catalog
that the starter's `just experiment` reads. It lists each published experiment
for this starter version with the commit ID of each variant's package (see
`scripts/package_experiment.py`), computed here by committing the variant
exactly as the packager does. It omits each experiment's verdict, which
would tell a reader whether to look for a proof or a counterexample.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
OVERLAY = "starter"
ALLOWLIST = f"{OVERLAY}/export-allowlist.txt"
MARKER = "infrastructure/RISCFREE_EXPORT.toml"
# Where earlier exports wrote the marker. Replacing such an export reads its
# file list from there, and removes that marker too.
LEGACY_MARKERS = ("RISCFREE_EXPORT.toml",)
# Packages that the riscfree lakefile requires and the starter does not.
DROPPED_PACKAGES = {"range-set-blaze-vibe-validation"}
STARTER_PACKAGE = "riscfree_starter"
EXPERIMENTS = "starter-experiments"
EXPERIMENT_KEYS = {"title", "description", "starter_version", "verdict", "publish", "remove", "solution"}
SOURCE_EXAMPLES_DIR = "starter-source-examples"
SOURCE_EXAMPLES = "infrastructure/examples"
EXAMPLE_NAME = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
VARIANTS = ("proof-free", "solved")
CATALOG_VARIANTS = ("proof-free",)
FORBIDDEN_EXPORT_PATHS = ("docs/worked-counterexample.md",)
FORBIDDEN_CATALOG_EXPERIMENTS = ("bounded-vec",)
APPROVALS = "proof/Routines/approved-statements.txt"
# Review snapshots record the full text of every shared source at approval,
# which in a solved variant includes solution modules under proof/Riscfree.
# A variant keeps only the snapshots its own approvals name, and a proof-free
# variant keeps none. Verification does not read snapshots; review falls back
# to showing the full statement when one is missing.
SNAPSHOTS = "proof/Routines/approval-snapshots/"
SNAPSHOT_COMMENT = "# review-snapshot-v1 "
# Files an experiment's `solved/` overlay may not replace: they are generated or
# carry the starter's version. A proof-free overlay may not replace the approvals
# either, so both variants approve exactly the same statements.
CATALOG = "infrastructure/experiments.json"
GENERATED = {MARKER, *LEGACY_MARKERS, "lake-manifest.json", "VERSION", CATALOG}
RELEASE_ASSETS = "https://github.com/CarlKCarlK/riscfree-starter/releases/download/v{version}/"
# Packages are committed with this tag, author, and date, and without personal
# or system Git configuration, so their commit IDs are reproducible.
PACKAGE_TAG = "experiment-baseline"
PACKAGE_IDENTITY = ("riscfree export", "export@localhost")
PACKAGE_DATE = "946684800 +0000"  # 2000-01-01T00:00:00Z
MAX_FILE_BYTES = 1 << 20
MAX_APPROVAL_SNAPSHOT_BYTES = 2 << 20

# Identifiers and file names of riscfree's own proofs, which the starter does
# not ship. (The starter's `popcount128` proof is its own, in `starter/`.)
SOLUTION_PATTERNS = [
    r"PopcountSwar", r"PopcountSpec", r"popcount128SwarSailCorrect",
    r"popcount128_swar", r"popcount_swar", r"\bscanInput",
    r"RawVec", r"raw_vec", r"SortedMap", r"sorted_map", r"RangeInsert", r"range_insert",
    r"RangeSetBlaze", r"range-set-blaze", r"vec-ffi",
]
# Riscfree files whose contents must never appear in an export, by hash.
SOLUTION_FILES = [
    "proof/Popcount.lean", "proof/PopcountSpec.lean", "proof/PopcountSwar.lean",
    "src/popcount.S", "src/popcount_swar.S", "src/cases/popcount.rs",
]
PRIVATE_PATTERNS = [
    # `/home/ubuntu` is the container image's generic user, not a person's.
    (r"/home/(?!ubuntu\b)|/mnt/[a-z]/|/Users/", "an absolute local path"),
    (r"[\w.+-]+@[\w-]+\.[\w.-]*[a-z]", "an e-mail address"),
    (r"\.claude\b|\.codex\b|\bdeldir\b|\bhey attach", "a local tool or folder"),
]
# These image files create or test an empty directory for the generic user.
# Match only complete directory literals so paths to credentials still fail.
PUBLIC_CODEX_DIRECTORIES = {
    "infrastructure/container/Dockerfile": r"(?<!\S)/home/ubuntu/\.codex(?=\s|$)",
    "infrastructure/container/riscfree-prepare": r'(?<!\S)"\$HOME/\.codex"(?=\s|[);]|$)',
    "infrastructure/container/acceptance.sh": r'(?<!\S)"\$HOME/\.codex"(?=\s|[);]|$)',
}
# Module prefixes that come from the pinned toolchain and Lake packages.
EXTERNAL_MODULES = ("Lean", "Init", "Std", "Mathlib", "PicoFV", "LeanRV32D", "Sail", "LeanChecker")


class ExportError(Exception):
    pass


def main() -> int:
    arguments = sys.argv[1:]
    allow_dirty = "--allow-dirty" in arguments
    arguments = [argument for argument in arguments if argument != "--allow-dirty"]
    options = {}
    for option in ("--experiment", "--variant"):
        if option in arguments:
            index = arguments.index(option)
            if index + 1 >= len(arguments):
                print(__doc__, file=sys.stderr)
                return 2
            options[option] = arguments[index + 1]
            del arguments[index:index + 2]
    if (len(arguments) != 1 or arguments[0].startswith("-") or len(options) == 1
            or options.get("--variant", VARIANTS[0]) not in VARIANTS):
        print(__doc__, file=sys.stderr)
        return 2
    output = Path(arguments[0]).resolve()
    experiment = options.get("--experiment")
    variant = options.get("--variant")
    try:
        files, commit, dirty = collect(allow_dirty)
        project_versions = versions(files, allow_dirty)
        if experiment:
            files, _, dirty = variant_files(files, experiment, variant, allow_dirty, commit, dirty, project_versions)
        else:
            named = referenced_snapshots(files)
            files = {path: entry for path, entry in files.items()
                     if not path.startswith(SNAPSHOTS) or path in named}
            catalog_data = catalog(files, allow_dirty, commit, dirty, project_versions)
            check_catalog(catalog_data)
            example_patches, examples_dirty = source_examples(files, allow_dirty)
            dirty = dirty or examples_dirty
            files.update(example_patches)
            check_contents(files)
            check_image_references(files, project_versions[0])
            files[CATALOG] = ((json.dumps(catalog_data, indent=2) + "\n").encode(), False)
            files[MARKER] = (marker(project_versions, commit, dirty, files), False)
        write(output, files)
    except ExportError as error:
        print(f"export-starter: {error}", file=sys.stderr)
        return 1
    described = f" experiment {experiment} ({variant})" if experiment else ""
    print(f"export-starter: wrote {len(files)} files{described} from riscfree {commit[:12]}"
          f"{' (dirty)' if dirty else ''} to {output}")
    return 0


def git(*arguments: str, binary: bool = False) -> str | bytes:
    result = subprocess.run(["git", "-C", str(ROOT), *arguments], capture_output=True, check=False)
    if result.returncode != 0:
        raise ExportError(f"git {' '.join(arguments)}: {result.stderr.decode().strip()}")
    return result.stdout if binary else result.stdout.decode()


def collect(allow_dirty: bool) -> tuple[dict[str, tuple[bytes, bool]], str, bool]:
    """Map each exported path to its contents and executable bit."""
    commit = git("rev-parse", "HEAD").strip()
    tracked = {}
    for line in git("ls-tree", "-r", "-z", "HEAD").split("\0"):
        if line:
            meta, path = line.split("\t", 1)
            mode, kind, blob = meta.split()
            if kind == "blob":
                tracked[path] = (mode, blob)
    available = set(tracked)
    if allow_dirty:
        listed = git("ls-files", "-z", "--cached", "--others", "--exclude-standard").split("\0")
        available = {path for path in listed if path and (ROOT / path).is_file()}

    sources: dict[str, str] = {}  # exported path -> riscfree path

    def add(exported: str, source: str) -> None:
        if exported in sources:
            raise ExportError(f"{exported} would be exported from both {sources[exported]} and {source}")
        if exported in (MARKER, *LEGACY_MARKERS, "lake-manifest.json"):
            raise ExportError(f"{source} would replace the generated {exported}")
        sources[exported] = source

    for line in (ROOT / ALLOWLIST).read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("!"):
            excluded = line[1:]
            if excluded not in sources:
                raise ExportError(f"{ALLOWLIST}: {excluded} was not selected for export")
            del sources[excluded]
        elif " -> " in line:
            source, exported = (part.strip() for part in line.split(" -> ", 1))
            if source not in available:
                raise ExportError(f"{ALLOWLIST}: {source} is not a tracked file")
            add(exported, source)
        elif line.endswith("/**"):
            prefix = line[:-2]
            matched = sorted(path for path in available if path.startswith(prefix))
            if not matched:
                raise ExportError(f"{ALLOWLIST}: {line} matches no file")
            for path in matched:
                add(path, path)
        elif line in available:
            add(line, line)
        else:
            raise ExportError(f"{ALLOWLIST}: {line} is not a tracked file")
    for path in sorted(available):
        if path.startswith(f"{OVERLAY}/") and path != ALLOWLIST:
            add(path[len(OVERLAY) + 1:], path)

    # An untracked overlay file is not in `HEAD`, so it is missing from
    # `sources` in a committed export; count it as a change rather than drop it.
    changed = sorted({path for path in sources.values() if path_is_dirty(path)} |
                     {line[3:] for line in git("status", "--porcelain", "--untracked-files=all", "--",
                                               f"{OVERLAY}/").splitlines()})
    dirty = bool(changed)
    if changed and not allow_dirty:
        raise ExportError("uncommitted changes in exported files (commit them, or use --allow-dirty "
                          "while developing): " + ", ".join(sorted(changed)))

    files = {}
    for exported, source in sorted(sources.items()):
        if allow_dirty:
            path = ROOT / source
            if path.is_symlink():
                raise ExportError(f"{source} is a symbolic link")
            files[exported] = (path.read_bytes(), os.access(path, os.X_OK))
        else:
            mode, blob = tracked[source]
            if mode not in ("100644", "100755"):
                raise ExportError(f"{source} has Git mode {mode}; only regular files are exported")
            files[exported] = (git("cat-file", "blob", blob, binary=True), mode == "100755")
    files["lake-manifest.json"] = (manifest(allow_dirty), False)
    return files, commit, dirty


def path_is_dirty(path: str) -> bool:
    return bool(git("status", "--porcelain", "--untracked-files=all", "--", path).strip())


def manifest(allow_dirty: bool) -> bytes:
    """riscfree's Lake manifest without the packages only riscfree requires."""
    text = (ROOT / "lake-manifest.json").read_text() if allow_dirty else git("show", "HEAD:lake-manifest.json")
    data = json.loads(text)
    names = {package["name"].strip("«»") for package in data["packages"]}
    missing = DROPPED_PACKAGES - names
    if missing:
        raise ExportError(f"lake-manifest.json lacks the dropped packages {sorted(missing)}")
    data["packages"] = [package for package in data["packages"]
                        if package["name"].strip("«»") not in DROPPED_PACKAGES]
    if any(package["inherited"] is False and package["name"].strip("«»") != "pico-fv"
           for package in data["packages"]):
        raise ExportError("lake-manifest.json has a direct dependency other than pico-fv; update DROPPED_PACKAGES")
    data["name"] = STARTER_PACKAGE
    return (json.dumps(data, indent=1, ensure_ascii=False) + "\n").encode()


def versions(files: dict[str, tuple[bytes, bool]], allow_dirty: bool) -> tuple[str, str]:
    """Read the starter release version and riscfree's Lake package version."""
    if "VERSION" not in files or not re.fullmatch(rb"[0-9]+\.[0-9]+\.[0-9]+\n", files["VERSION"][0]):
        raise ExportError(f"{OVERLAY}/VERSION needs one MAJOR.MINOR.PATCH line")
    starter_version = files["VERSION"][0].decode().rstrip("\n")

    text = (ROOT / "lakefile.toml").read_text() if allow_dirty else git("show", "HEAD:lakefile.toml")
    # The package version precedes tables like `[leanOptions]`.
    # Python 3.10 lacks `tomllib`.
    top = re.split(r"^\[", text, maxsplit=1, flags=re.MULTILINE)[0]
    riscfree_versions = re.findall(r'^version\s*=\s*"(\d+\.\d+\.\d+)"\s*$', top, flags=re.MULTILINE)
    if len(riscfree_versions) != 1:
        raise ExportError('lakefile.toml needs one top-level `version = "MAJOR.MINOR.PATCH"` line')
    return starter_version, riscfree_versions[0]


def matches_active_snapshot(path: str, contents: bytes, checksum: str, approval_lines: set[bytes]) -> bool:
    """A larger review must match the active record, its pointer and its filename."""
    if not path.startswith(SNAPSHOTS) or PurePosixPath(path).stem != checksum:
        return False
    try:
        snapshot = json.loads(contents.decode("utf-8"))
    except (ValueError, RecursionError):
        return False
    if not isinstance(snapshot, dict) or not isinstance(snapshot.get("sources"), dict):
        return False
    record = snapshot.get("approval")
    if not isinstance(record, str):
        return False
    match = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_]*) [^\s#]+ ([0-9a-f]{64})", record)
    if match is None or record.encode("utf-8") not in approval_lines:
        return False
    symbol, digest = match.groups()
    return (path == f"{SNAPSHOTS}{symbol}/{checksum}.json"
            and f"{SNAPSHOT_COMMENT}{symbol} {digest} {checksum}".encode("utf-8") in approval_lines)


def check_contents(files: dict[str, tuple[bytes, bool]], exempt: frozenset[str] = frozenset()) -> None:
    """Reject solutions, private details, missing imports, and large files.

    Files in `exempt` come from an experiment, which ships its own routines, so
    the riscfree solution names do not apply to them; every other check does."""
    solution_hashes = {}
    for path in SOLUTION_FILES:
        try:
            solution_hashes[hashlib.sha256(git("show", f"HEAD:{path}", binary=True)).hexdigest()] = path
        except ExportError:
            pass  # A solution that no longer exists cannot leak.
    modules = {PurePosixPath(path[len("proof/"):-len(".lean")]).as_posix().replace("/", ".")
               for path in files if path.startswith("proof/") and path.endswith(".lean")}
    problems = []
    approval_lines = set(files.get(APPROVALS, (b"", False))[0].splitlines())
    for path, (contents, _) in files.items():
        if path in FORBIDDEN_EXPORT_PATHS:
            problems.append(f"{path}: forbidden worked-solution path in starter export")
        if not exempt and "BoundedVec" in path and path.startswith(("proof/Routines/", "proof/Riscfree/Spec/")):
            problems.append(f"{path}: BoundedVec Lean files must not leak into default starter export")
        digest = hashlib.sha256(contents).hexdigest()
        if len(contents) > MAX_FILE_BYTES:
            limit = (MAX_APPROVAL_SNAPSHOT_BYTES
                     if matches_active_snapshot(path, contents, digest, approval_lines)
                     else MAX_FILE_BYTES)
            if len(contents) > limit:
                problems.append(f"{path}: {len(contents)} bytes exceeds the {limit}-byte limit")
        if digest in solution_hashes:
            problems.append(f"{path}: identical to riscfree's {solution_hashes[digest]}")
        try:
            text = contents.decode("utf-8")
        except UnicodeDecodeError:
            problems.append(f"{path}: not UTF-8 text")
            continue
        public_directory = PUBLIC_CODEX_DIRECTORIES.get(path)
        for number, line in enumerate(text.splitlines(), start=1):
            for pattern in () if path in exempt else SOLUTION_PATTERNS:
                if re.search(pattern, line):
                    problems.append(f"{path}:{number}: names riscfree's solution ({pattern})")
            private_text = re.sub(public_directory, " ", line) if public_directory else line
            for pattern, reason in PRIVATE_PATTERNS:
                if re.search(pattern, private_text) and not path.startswith("LICENSE-"):
                    problems.append(f"{path}:{number}: contains {reason}")
            if path.endswith(".lean"):
                imported = re.match(r"import\s+([\w.]+)\s*$", line)
                if imported:
                    module = imported.group(1)
                    if module not in modules and not module.split(".")[0] in EXTERNAL_MODULES:
                        problems.append(f"{path}:{number}: imports {module}, which the export lacks")
    if problems:
        raise ExportError("rejected content:\n  " + "\n  ".join(problems))


def check_image_references(files: dict[str, tuple[bytes, bool]], version: str) -> None:
    """Every reference to the starter's image names the starter's own version."""
    wrong = []
    for path, (contents, _) in files.items():
        for match in re.finditer(r"ghcr\.io/carlkcarlk/riscfree-starter:([\w.-]+)", contents.decode("utf-8")):
            # `dev` names the development image built from `main`; a release tag
            # refuses it (see the starter's image workflow).
            if not re.fullmatch(rf"({re.escape(version)}|dev)(-amd64|-arm64)?", match.group(1)):
                wrong.append(f"{path}: {match.group(0)}")
    if wrong:
        raise ExportError(f"image references that do not name version {version} "
                          "(update them to match starter/VERSION):\n  " + "\n  ".join(wrong))


def marker(versions: tuple[str, str], commit: str, dirty: bool,
           files: dict[str, tuple[bytes, bool]], experiment: tuple[str, str] | None = None) -> bytes:
    version, riscfree_version = versions
    lines = [
        "# Written by riscfree's `just export-starter`. Do not edit: the next export",
        "# uses this list to replace exactly the files it wrote.",
        f'version = "{version}"',
        f'riscfree_version = "{riscfree_version}"',
        f'commit = "{commit}"',
        f"dirty = {'true' if dirty else 'false'}",
    ]
    # The default export's marker is unchanged; only an experiment adds these.
    if experiment:
        lines += [f'experiment = "{experiment[0]}"', f'variant = "{experiment[1]}"']
    lines += [
        "",
        "[files]",
    ]
    lines += [f'"{path}" = "{hashlib.sha256(contents).hexdigest()}"'
              for path, (contents, _) in sorted(files.items())]
    return ("\n".join(lines) + "\n").encode()


def experiment_sources(name: str, allow_dirty: bool) -> tuple[
        dict, dict[str, tuple[bytes, bool]], dict[str, tuple[bytes, bool]], bool]:
    """Read `starter-experiments/<name>/`: its manifest and both overlays."""
    if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", name):
        raise ExportError(f"experiment name {name!r} must be lowercase words joined by hyphens")
    prefix = f"{EXPERIMENTS}/{name}/"
    changed = git("status", "--porcelain", "--untracked-files=all", "--", prefix).splitlines()
    if changed and not allow_dirty:
        raise ExportError(f"uncommitted changes in {prefix} (commit them, or use --allow-dirty "
                          "while developing): " + ", ".join(line[3:] for line in changed))
    sources: dict[str, tuple[bytes, bool]] = {}
    if allow_dirty:
        listed = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", prefix).split("\0")
        for path in sorted(path for path in listed if path and (ROOT / path).is_file()):
            if (ROOT / path).is_symlink():
                raise ExportError(f"{path} is a symbolic link")
            sources[path[len(prefix):]] = ((ROOT / path).read_bytes(), os.access(ROOT / path, os.X_OK))
    else:
        for line in git("ls-tree", "-r", "-z", "HEAD", "--", prefix).split("\0"):
            if line:
                meta, path = line.split("\t", 1)
                mode, _, blob = meta.split()
                if mode not in ("100644", "100755"):
                    raise ExportError(f"{path} has Git mode {mode}; only regular files are exported")
                sources[path[len(prefix):]] = (git("cat-file", "blob", blob, binary=True), mode == "100755")
    if "experiment.json" not in sources:
        raise ExportError(f"{prefix}experiment.json does not exist")
    try:
        manifest_data = json.loads(sources.pop("experiment.json")[0])
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ExportError(f"{prefix}experiment.json: {error}") from error
    solved, proof_free = {}, {}
    for path, entry in sources.items():
        if path.startswith("solved/"):
            solved[path[len("solved/"):]] = entry
        elif path.startswith("proof-free/"):
            proof_free[path[len("proof-free/"):]] = entry
        elif path != "README.md":
            raise ExportError(f"{prefix}{path}: expected experiment.json, README.md, solved/, or proof-free/")
    return manifest_data, solved, proof_free, bool(changed)


def variant_files(base: dict[str, tuple[bytes, bool]], name: str, variant: str, allow_dirty: bool,
                  commit: str, dirty: bool, project_versions: tuple[str, str]
                  ) -> tuple[dict[str, tuple[bytes, bool]], dict, bool]:
    """The complete files of one experiment variant (marker included), its manifest, and dirtiness.

    `base` is the default export before its catalog and marker are added."""
    manifest_data, solved, proof_free, experiment_dirty = experiment_sources(name, allow_dirty)
    files, exempt = compose_experiment(base, manifest_data, solved, proof_free, variant)
    check_contents(files, exempt)
    check_image_references(files, project_versions[0])
    dirty = dirty or experiment_dirty
    files[MARKER] = (marker(project_versions, commit, dirty, files, (name, variant)), False)
    return files, manifest_data, dirty


def experiment_names(allow_dirty: bool) -> list[str]:
    """The experiment directories under `starter-experiments/`."""
    if allow_dirty:
        listed = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", f"{EXPERIMENTS}/")
        paths = [path for path in listed.split("\0") if path and (ROOT / path).is_file()]
    else:
        paths = [path for path in git("ls-tree", "-r", "-z", "--name-only", "HEAD", "--",
                                      f"{EXPERIMENTS}/").split("\0") if path]
    return sorted({path.split("/")[1] for path in paths if path.count("/") >= 2})


def catalog(base: dict[str, tuple[bytes, bool]], allow_dirty: bool, commit: str, dirty: bool,
            project_versions: tuple[str, str]) -> dict:
    """The published experiments for this starter version and their package commits."""
    version = project_versions[0]
    entries = []
    for name in experiment_names(allow_dirty):
        manifest_data, _, _, _ = experiment_sources(name, allow_dirty)
        if not isinstance(manifest_data, dict):
            raise ExportError(f"{EXPERIMENTS}/{name}/experiment.json must hold a JSON object")
        # Experiments validated against another version stay as published there.
        if manifest_data.get("starter_version") != version or manifest_data.get("publish") is not True:
            continue
        variants = {}
        for variant in CATALOG_VARIANTS:
            files, manifest_data, _ = variant_files(base, name, variant, allow_dirty, commit, dirty, project_versions)
            variants[variant] = {
                "bundle": package_name(name, variant, version) + ".bundle",
                "commit": package_commit(files, package_message(version, name, variant, commit)),
            }
        entries.append({"name": name, "title": manifest_data["title"],
                        "description": manifest_data["description"], "variants": variants})
    return {"starter_version": version, "release_assets": RELEASE_ASSETS.format(version=version),
            "experiments": entries}


def check_catalog(catalog_data: dict) -> None:
    """Reject solved variants and unpublished-spec exercises from the reader catalog."""
    problems = []
    for entry in catalog_data.get("experiments", []):
        name = entry.get("name", "")
        if name in FORBIDDEN_CATALOG_EXPERIMENTS:
            problems.append(f"catalog includes forbidden experiment {name!r} (specification leakage)")
        for variant in entry.get("variants", {}):
            if variant not in CATALOG_VARIANTS:
                problems.append(f"catalog entry {name!r} includes forbidden variant {variant!r}")
    if problems:
        raise ExportError("rejected catalog:\n  " + "\n  ".join(problems))


def source_example_names(allow_dirty: bool) -> list[str]:
    """The source-only example directories under `starter-source-examples/`."""
    if allow_dirty:
        listed = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", f"{SOURCE_EXAMPLES_DIR}/")
        paths = [path for path in listed.split("\0") if path and (ROOT / path).is_file()]
    else:
        paths = [path for path in git("ls-tree", "-r", "-z", "--name-only", "HEAD", "--",
                                      f"{SOURCE_EXAMPLES_DIR}/").split("\0") if path]
    return sorted({path.split("/")[1] for path in paths if path.count("/") >= 2})


def source_example_files(name: str, allow_dirty: bool) -> tuple[dict[str, tuple[bytes, bool]], bool]:
    """Read `starter-source-examples/<name>/`, allowing only `src/` and `tests/` files."""
    if not EXAMPLE_NAME.fullmatch(name):
        raise ExportError(f"source example {name!r} must be lowercase words joined by hyphens")
    prefix = f"{SOURCE_EXAMPLES_DIR}/{name}/"
    changed = git("status", "--porcelain", "--untracked-files=all", "--", prefix).splitlines()
    if changed and not allow_dirty:
        raise ExportError(f"uncommitted changes in {prefix} (commit them, or use --allow-dirty "
                          "while developing): " + ", ".join(line[3:] for line in changed))
    sources: dict[str, tuple[bytes, bool]] = {}
    if allow_dirty:
        listed = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", prefix).split("\0")
        for path in sorted(path for path in listed if path and (ROOT / path).is_file()):
            if (ROOT / path).is_symlink():
                raise ExportError(f"{path} is a symbolic link")
            rel = path[len(prefix):]
            sources[rel] = ((ROOT / path).read_bytes(), os.access(ROOT / path, os.X_OK))
    else:
        for line in git("ls-tree", "-r", "-z", "HEAD", "--", prefix).split("\0"):
            if line:
                meta, path = line.split("\t", 1)
                mode, _, blob = meta.split()
                if mode not in ("100644", "100755"):
                    raise ExportError(f"{path} has Git mode {mode}; only regular files are exported")
                sources[path[len(prefix):]] = (git("cat-file", "blob", blob, binary=True), mode == "100755")
    for rel in sorted(sources):
        if not rel.startswith(("src/", "tests/")):
            raise ExportError(f"{prefix}{rel}: source-only examples may only contain src/ and tests/ files")
    if not sources:
        raise ExportError(f"{prefix}: source-only example has no files")
    return sources, bool(changed)


def source_examples(base: dict[str, tuple[bytes, bool]], allow_dirty: bool
                    ) -> tuple[dict[str, tuple[bytes, bool]], bool]:
    """Build offline source-only patches from `starter-source-examples/`."""
    patches = {}
    any_dirty = False
    for example in source_example_names(allow_dirty):
        sources, dirty = source_example_files(example, allow_dirty)
        any_dirty = any_dirty or dirty
        patch_path = f"{SOURCE_EXAMPLES}/{example}.patch"
        if patch_path in base or patch_path in patches:
            raise ExportError(f"duplicate source example {example!r}")
        with tempfile.TemporaryDirectory() as temporary:
            checkout = Path(temporary, "base")
            example_tree = Path(temporary, "example")
            checkout.mkdir()
            example_tree.mkdir()
            write(checkout, {path: base[path] for path in base if path.startswith(("src/", "tests/"))})
            write(example_tree, sources)
            package_git(checkout, "init", "-q")
            package_git(checkout, "add", "-A")
            before = package_git(checkout, "write-tree").strip()
            package_git(checkout, "--work-tree", str(example_tree), "add", "-A")
            after = package_git(checkout, "write-tree").strip()
            patch = package_git(checkout, "diff", "--binary", "--no-renames", before, after)
        if not patch:
            raise ExportError(f"source example {example!r} changes no source files")
        patches[patch_path] = (patch.encode(), False)
    return patches, any_dirty


def package_name(name: str, variant: str, version: str) -> str:
    return f"{name}-{variant}-{version}"


def package_message(version: str, name: str, variant: str, source: str) -> str:
    return f"riscfree-starter {version} experiment {name} ({variant})\n\nGenerated from riscfree {source}."


def package_git(checkout: Path, *arguments: str) -> str:
    """Run Git for a package, ignoring personal and system configuration."""
    environment = {
        "PATH": os.environ["PATH"],
        "HOME": str(checkout),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_AUTHOR_NAME": PACKAGE_IDENTITY[0], "GIT_AUTHOR_EMAIL": PACKAGE_IDENTITY[1],
        "GIT_COMMITTER_NAME": PACKAGE_IDENTITY[0], "GIT_COMMITTER_EMAIL": PACKAGE_IDENTITY[1],
        "GIT_AUTHOR_DATE": PACKAGE_DATE, "GIT_COMMITTER_DATE": PACKAGE_DATE,
    }
    result = subprocess.run(["git", "-C", str(checkout), "-c", "core.autocrlf=false",
                             "-c", "pack.threads=1", *arguments],
                            capture_output=True, env=environment, check=False)
    if result.returncode != 0:
        raise ExportError(f"git {' '.join(arguments)}: {result.stderr.decode().strip()}")
    return result.stdout.decode()


def commit_package(checkout: Path, message: str) -> str:
    """Commit the files in `checkout` as a package's single tagged commit."""
    package_git(checkout, "init", "-q", "-b", "main")
    package_git(checkout, "add", "-A")
    package_git(checkout, "commit", "-q", "-m", message)
    package_git(checkout, "tag", PACKAGE_TAG)
    return package_git(checkout, "rev-parse", "HEAD").strip()


def package_commit(files: dict[str, tuple[bytes, bool]], message: str) -> str:
    """The commit ID that `commit_package` gives these files."""
    with tempfile.TemporaryDirectory() as scratch:
        checkout = Path(scratch) / "package"
        write(checkout, files)
        return commit_package(checkout, message)


def matches(pattern: str, path: str) -> bool:
    """A manifest pattern is an exported path, or a directory ending in `/`."""
    return path.startswith(pattern) if pattern.endswith("/") else path == pattern


def compose_experiment(base: dict[str, tuple[bytes, bool]], manifest_data: dict,
                       solved: dict[str, tuple[bytes, bool]], proof_free: dict[str, tuple[bytes, bool]],
                       variant: str) -> tuple[dict[str, tuple[bytes, bool]], frozenset[str]]:
    """Build one variant of an experiment from the default export's files.

    Returns the variant's files and the paths the experiment supplied."""
    if not isinstance(manifest_data, dict) or set(manifest_data) - {"source_example"} != EXPERIMENT_KEYS:
        found = sorted(manifest_data) if isinstance(manifest_data, dict) else manifest_data
        raise ExportError(f"experiment.json needs exactly the keys {sorted(EXPERIMENT_KEYS)} and optional source_example, not {found}")
    for key in ("title", "description", "starter_version"):
        if not isinstance(manifest_data[key], str) or not manifest_data[key]:
            raise ExportError(f"experiment.json: {key} must be a nonempty string")
    if manifest_data["verdict"] not in ("correct", "incorrect"):
        raise ExportError('experiment.json: verdict must be "correct" or "incorrect"')
    if not isinstance(manifest_data["publish"], bool):
        raise ExportError("experiment.json: publish must be true or false")
    for key in ("remove", "solution"):
        if (not isinstance(manifest_data[key], list)
                or not all(isinstance(pattern, str) and pattern for pattern in manifest_data[key])):
            raise ExportError(f"experiment.json: {key} must be a list of paths")
    version = base["VERSION"][0].decode().rstrip("\n") if "VERSION" in base else None
    if manifest_data["starter_version"] != version:
        raise ExportError(f"the experiment was validated against starter {manifest_data['starter_version']}, "
                          f"not starter {version}; published experiments are never regenerated for "
                          "another version (see starter-experiments/README.md)")

    files = dict(base)
    for pattern in manifest_data["remove"]:
        removed = [path for path in files if matches(pattern, path)]
        if not removed:
            raise ExportError(f"experiment.json: remove {pattern} matches no exported file")
        for path in removed:
            del files[path]
    for path, entry in solved.items():
        if path in GENERATED:
            raise ExportError(f"solved/{path} would replace a generated file")
        files[path] = entry
    named = referenced_snapshots(files)
    files = {path: entry for path, entry in files.items()
             if not path.startswith(SNAPSHOTS) or path in named}
    solution: set[str] = set()
    for pattern in manifest_data["solution"]:
        selected = {path for path in files if matches(pattern, path)}
        if not selected:
            raise ExportError(f"experiment.json: solution {pattern} matches no file of the solved variant")
        solution |= selected
    if APPROVALS in solution:
        raise ExportError(f"experiment.json: the solution may not include {APPROVALS}")
    for path in proof_free:
        if path in GENERATED or path == APPROVALS:
            raise ExportError(f"proof-free/{path} would replace a generated file or the approvals")
        if path in solution:
            raise ExportError(f"proof-free/{path} would put a solution path back")
    if variant == "solved":
        return files, frozenset(solved)
    reduced = {path: entry for path, entry in files.items()
               if path not in solution and not path.startswith(SNAPSHOTS)}
    reduced.update(proof_free)
    check_proof_free(files, reduced, solution, set(proof_free))
    return reduced, frozenset(solved) | frozenset(proof_free)


DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|example)\s+"
    r"([A-Za-z_][\w'.]*)", re.MULTILINE)
IDENTIFIER = re.compile(r"[A-Za-z_][\w']*")


def referenced_snapshots(files: dict[str, tuple[bytes, bool]]) -> set[str]:
    """Return the snapshot paths that the approvals file's pointer comments name."""
    approvals = files.get(APPROVALS)
    if approvals is None:
        return set()
    named = set()
    for line in approvals[0].decode("utf-8").splitlines():
        if line.startswith(SNAPSHOT_COMMENT):
            symbol, _digest, checksum = line[len(SNAPSHOT_COMMENT):].split()
            named.add(f"{SNAPSHOTS}{symbol}/{checksum}.json")
    return named


def check_proof_free(solved: dict[str, tuple[bytes, bool]], proof_free: dict[str, tuple[bytes, bool]],
                     solution: set[str], replaced: set[str]) -> None:
    """Reject a proof-free variant that still carries any part of the solution.

    It may not hold a solution path or a copy of a solution file under another
    name. Nor may it mention a name that a solution file declares and that the
    solved variant mentions only in solution files or in files the proof-free
    variant replaces (such as the registry)."""
    def text(entry: tuple[bytes, bool]) -> str:
        return entry[0].decode("utf-8", errors="replace")

    problems = [f"{path}: a solution path" for path in sorted(solution & set(proof_free))]
    problems += [f"{path}: an approval snapshot" for path in sorted(proof_free) if path.startswith(SNAPSHOTS)]
    copies = {hashlib.sha256(solved[path][0]).hexdigest(): path
              for path in solution if solved[path][0].strip()}
    declared: set[str] = set()
    for path in solution:
        if path.endswith(".lean"):
            for name in DECLARATION.findall(text(solved[path])):
                declared |= set(IDENTIFIER.findall(name))
    known: set[str] = set()
    for path, entry in solved.items():
        # Snapshots quote solution sources, so their names are not public.
        if path not in solution and path not in replaced and not path.startswith(SNAPSHOTS):
            known |= set(IDENTIFIER.findall(text(entry)))
    secret = declared - known
    for path, entry in sorted(proof_free.items()):
        original = copies.get(hashlib.sha256(entry[0]).hexdigest())
        if original:
            problems.append(f"{path}: a copy of the solution file {original}")
        leaked = secret & set(IDENTIFIER.findall(text(entry)))
        if leaked:
            problems.append(f"{path}: names the solution's {', '.join(sorted(leaked))}")
    if problems:
        raise ExportError("the proof-free variant exposes the solution:\n  " + "\n  ".join(problems))


def previous_files(output: Path, marker_path: str) -> dict[str, str]:
    """The files and hashes that the previous export in `output` recorded."""
    recorded = {}
    in_files = False
    for line in (output / marker_path).read_text(encoding="utf-8").splitlines():
        if line == "[files]":
            in_files = True
        elif in_files and line:
            match = re.fullmatch(r'"([^"]+)" = "([0-9a-f]{64})"', line)
            if not match:
                raise ExportError(f"{output / marker_path}: malformed line {line!r}")
            recorded[match.group(1)] = match.group(2)
    return recorded


def write(output: Path, files: dict[str, tuple[bytes, bool]]) -> None:
    if output == ROOT or ROOT in output.parents:
        raise ExportError(f"{output} is inside the riscfree checkout")
    previous: dict[str, str] = {}
    if output.exists():
        if not output.is_dir():
            raise ExportError(f"{output} exists and is not a directory")
        if (output / ".git").exists():
            status = subprocess.run(["git", "-C", str(output), "status", "--porcelain"],
                                    capture_output=True, text=True, check=False)
            if status.returncode != 0 or status.stdout.strip():
                raise ExportError(f"{output} is a Git repository with uncommitted changes (or Git failed); "
                                  "commit or stash them first")
        markers = [path for path in (MARKER, *LEGACY_MARKERS) if (output / path).is_file()]
        if len(markers) > 1:
            raise ExportError(f"{output} holds more than one export marker: {', '.join(markers)}")
        if markers:
            previous = previous_files(output, markers[0])
            previous[markers[0]] = ""  # Replaced or removed unconditionally; it is ours.
        elif any(entry.name != ".git" for entry in output.iterdir()):
            raise ExportError(f"{output} is not empty and holds no previous export")
    # Check everything before changing anything.
    for path, digest in previous.items():
        target = output / path
        if target.is_symlink():
            raise ExportError(f"{target} is a symbolic link")
        if digest and target.exists() and hashlib.sha256(target.read_bytes()).hexdigest() != digest:
            raise ExportError(f"{target} was edited since the previous export; commit or move it first")
    for path in files:
        target = output / path
        if path not in previous and (target.exists() or target.is_symlink()):
            raise ExportError(f"{target} exists but the previous export did not write it")
        for parent in PurePosixPath(path).parents:
            if (output / parent).is_symlink():
                raise ExportError(f"{output / parent} is a symbolic link")
    for path in sorted(previous, reverse=True):
        target = output / path
        if target.exists() and path not in files:
            target.unlink()
            for parent in (output / path).parents:
                if parent == output or not parent.is_dir() or any(parent.iterdir()):
                    break
                parent.rmdir()
    for path, (contents, executable) in sorted(files.items()):
        target = output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(contents)
        target.chmod(0o755 if executable else 0o644)


if __name__ == "__main__":
    sys.exit(main())
