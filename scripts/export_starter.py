"""Write the standalone starter project from riscfree.

Usage: python3 scripts/export_starter.py [--allow-dirty] <output directory>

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
"""

import hashlib
import json
import os
import re
import subprocess
import sys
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
MAX_FILE_BYTES = 1 << 20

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
    if len(arguments) != 1 or arguments[0].startswith("-"):
        print(__doc__, file=sys.stderr)
        return 2
    output = Path(arguments[0]).resolve()
    try:
        files, commit, dirty = collect(allow_dirty)
        check_contents(files)
        project_versions = versions(files, allow_dirty)
        check_image_references(files, project_versions[0])
        files[MARKER] = (marker(project_versions, commit, dirty, files), False)
        write(output, files)
    except ExportError as error:
        print(f"export-starter: {error}", file=sys.stderr)
        return 1
    print(f"export-starter: wrote {len(files)} files from riscfree {commit[:12]}"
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


def check_contents(files: dict[str, tuple[bytes, bool]]) -> None:
    solution_hashes = {}
    for path in SOLUTION_FILES:
        try:
            solution_hashes[hashlib.sha256(git("show", f"HEAD:{path}", binary=True)).hexdigest()] = path
        except ExportError:
            pass  # A solution that no longer exists cannot leak.
    modules = {PurePosixPath(path[len("proof/"):-len(".lean")]).as_posix().replace("/", ".")
               for path in files if path.startswith("proof/") and path.endswith(".lean")}
    problems = []
    for path, (contents, _) in files.items():
        if len(contents) > MAX_FILE_BYTES:
            problems.append(f"{path}: {len(contents)} bytes exceeds the {MAX_FILE_BYTES}-byte limit")
        digest = hashlib.sha256(contents).hexdigest()
        if digest in solution_hashes:
            problems.append(f"{path}: identical to riscfree's {solution_hashes[digest]}")
        try:
            text = contents.decode("utf-8")
        except UnicodeDecodeError:
            problems.append(f"{path}: not UTF-8 text")
            continue
        public_directory = PUBLIC_CODEX_DIRECTORIES.get(path)
        for number, line in enumerate(text.splitlines(), start=1):
            for pattern in SOLUTION_PATTERNS:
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
           files: dict[str, tuple[bytes, bool]]) -> bytes:
    version, riscfree_version = versions
    lines = [
        "# Written by riscfree's `just export-starter`. Do not edit: the next export",
        "# uses this list to replace exactly the files it wrote.",
        f'version = "{version}"',
        f'riscfree_version = "{riscfree_version}"',
        f'commit = "{commit}"',
        f"dirty = {'true' if dirty else 'false'}",
        "",
        "[files]",
    ]
    lines += [f'"{path}" = "{hashlib.sha256(contents).hexdigest()}"'
              for path, (contents, _) in sorted(files.items())]
    return ("\n".join(lines) + "\n").encode()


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
