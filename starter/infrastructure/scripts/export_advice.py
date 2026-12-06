"""Package working files and selected verification diagnostics for review."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
from tempfile import NamedTemporaryFile
from zipfile import ZIP_DEFLATED, ZipFile


ROOT_FILES = {"Cargo.toml", "rust-toolchain.toml", "lean-toolchain"}
LOG_ROOT = Path("target/checks/logs")
LOG_STAGES = {
    "axiom-audit", "axiom-paths", "cache-seed", "dependencies", "harness",
    "lean-build", "proof-sources", "qemu", "qemu-panics", "routine-checks",
}
LOG_FILES = {"checked-executable.sha256", "counterexamples"} | {
    f"{stage}.{suffix}" for stage in LOG_STAGES for suffix in ("log", "elapsed", "timing")
}
TEXT_SUFFIXES = {".lean", ".log", ".md", ".rs", ".toml", ".txt", ".x"}
SENSITIVE_NAME = re.compile(r"(^|[-_.])(?:credential[s]?|secret[s]?|token[s]?|private[-_]key)([-_.]|$)", re.I)
PRIVATE_KEY = re.compile(rb"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new ZIP file")
    parser.add_argument("--question", required=True, help="question for the outside reviewer")
    parser.add_argument("--include", action="append", type=Path, default=[],
                        help="additional project-relative text file (repeatable)")
    parser.add_argument("--logs", type=Path, help="one run directory under target/checks/logs")
    args = parser.parse_args()
    if not args.question.strip():
        parser.error("provide a question for the reviewer")
    if args.output.suffix.lower() != ".zip":
        parser.error("the output name must end in .zip")

    root = Path.cwd()
    if Path(git("rev-parse", "--show-toplevel").decode().rstrip("\n")) != root or not (
            root / "infrastructure/RISCFREE_EXPORT.toml").is_file():
        parser.error("run from the root of a starter checkout")

    candidates = listed_paths("--cached", "--others", "--exclude-standard")
    ignored = listed_paths("--cached", "--ignored", "--exclude-standard")
    sources = {path for path in candidates - ignored
               if default_source(path) and path.is_file() and path.resolve() == root / path}
    for path in args.include:
        if path.parts and path.parts[0] == "target":
            parser.error("select verification diagnostics with --logs")
        if path.suffix.lower() not in TEXT_SUFFIXES:
            parser.error(f"include a relevant text file: {path}")
        require_local(root, path, check_ignore=True)
        sources.add(path)

    logs = []
    if args.logs:
        directory = args.logs
        if directory.parent != LOG_ROOT:
            parser.error("--logs must name one run under target/checks/logs")
        require_local(root, directory, directory=True)
        for path in sorted(directory.iterdir()):
            if path.name in LOG_FILES:
                require_local(root, path)
                logs.append(path)
        if not logs:
            parser.error("the selected run has no verification diagnostics")

    manifest = {
        "question": args.question,
        "source": "Working files at export time, including selected uncommitted changes.",
        "diagnostics": (
            f"Selected by the reader from {args.logs}. Check that the run matches the "
            "included sources. Logs may be partial or report failures."
            if logs else "No verification run selected."
        ),
        "sha256": {},
    }
    with NamedTemporaryFile(dir=args.output.parent, prefix=".advice-") as temporary:
        with ZipFile(temporary, mode="w", compression=ZIP_DEFLATED) as archive:
            for path in [*sorted(sources), *logs]:
                contents = read_local(root, path)
                if b"\0" in contents:
                    raise ValueError(f"expected a text file: {path}")
                contents.decode("utf-8")
                if PRIVATE_KEY.search(contents):
                    raise ValueError(f"private key block in {path}; select a redacted excerpt")
                name = "project/" + path.as_posix()
                archive.writestr(name, contents)
                manifest["sha256"][name] = sha256(contents).hexdigest()
            archive.writestr("review.json", json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
        temporary.flush()
        os.link(temporary.name, args.output)
    print(f"Wrote {args.output}. Review its contents before sharing.")


def git(*arguments):
    return subprocess.check_output(["git", *arguments])


def listed_paths(*options):
    return {Path(os.fsdecode(name)) for name in git("ls-files", "-z", *options).split(b"\0") if name}


def visible(path):
    return path.parts and not any(
        part.startswith(".") or part == "approval-snapshots" or SENSITIVE_NAME.search(part)
        for part in path.parts
    )


def require_local(root, path, *, directory=False, check_ignore=False):
    if (path.is_absolute() or not visible(path) or path.resolve() != root / path
            or (check_ignore and git_ignored(path))):
        raise ValueError(f"expected a project-relative path without hidden, ignored, or linked files: {path}")
    if not (path.is_dir() if directory else path.is_file()):
        raise ValueError(f"missing {'directory' if directory else 'file'}: {path}")


def read_local(root, path):
    """Read a regular file without following links swapped in after selection."""
    directory = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in path.parts[:-1]:
            child = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=directory)
            os.close(directory)
            directory = child
        descriptor = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
        with os.fdopen(descriptor, "rb") as contents:
            if not stat.S_ISREG(os.fstat(contents.fileno()).st_mode):
                raise ValueError(f"expected a regular file: {path}")
            return contents.read()
    finally:
        os.close(directory)


def git_ignored(path):
    result = subprocess.run(["git", "check-ignore", "-q", "--no-index", "--", str(path)])
    if result.returncode > 1:
        result.check_returncode()
    return result.returncode == 0


def default_source(path):
    if not visible(path):
        return False
    return (path.as_posix() in ROOT_FILES
            or (path.parts[0] in {"src", "tests"} and path.suffix == ".rs"
                and "target" not in path.parts))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"export-advice: {error}")
