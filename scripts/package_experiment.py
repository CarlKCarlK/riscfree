"""Package one variant of a starter experiment for publication.

Usage: python3 scripts/package_experiment.py <name> proof-free|solved <output directory>

Writes `<output>/<name>-<variant>-<version>/`, a Git repository with one
commit holding the export from `scripts/export_starter.py --experiment`, and
`<output>/<name>-<variant>-<version>.bundle`, which a reader clones. The commit
is tagged `experiment-baseline`, so the starter's `just reset-experiment`
returns to it without `just mark-baseline`.

The commit uses a fixed author, committer, date, and message and ignores the
user's and the system's Git configuration, so the same riscfree commit always
produces the same commit ID. The two variants are separate repositories:
nothing in a proof-free repository's history refers to the solved one.

Only committed riscfree files are packaged; uncommitted changes are refused.
"""

import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TAG = "experiment-baseline"
# 2000-01-01T00:00:00Z: any fixed time gives reproducible commits.
FIXED_DATE = "946684800 +0000"


class PackageError(Exception):
    pass


def main() -> int:
    if len(sys.argv) != 4 or sys.argv[2] not in ("proof-free", "solved"):
        print(__doc__, file=sys.stderr)
        return 2
    name, variant, output = sys.argv[1], sys.argv[2], Path(sys.argv[3]).resolve()
    try:
        commit, bundle = package(name, variant, output)
    except PackageError as error:
        print(f"package-experiment: {error}", file=sys.stderr)
        return 1
    digest = hashlib.sha256(bundle.read_bytes()).hexdigest()
    print(f"package-experiment: {bundle.name} commit {commit} sha256 {digest}")
    return 0


def package(name: str, variant: str, output: Path) -> tuple[str, Path]:
    """Export, commit, and bundle the variant; return its commit and bundle."""
    output.mkdir(parents=True, exist_ok=True)
    staging = output / f".{name}-{variant}.staging"
    if staging.exists():
        raise PackageError(f"{staging} exists; remove it first")
    result = subprocess.run([sys.executable, str(ROOT / "scripts/export_starter.py"),
                             "--experiment", name, "--variant", variant, str(staging)],
                            capture_output=True, text=True, check=False)
    if result.returncode != 0:
        if staging.exists():
            shutil.rmtree(staging)  # A partial export this call wrote.
        raise PackageError(result.stderr.strip() or result.stdout.strip())
    try:
        marker = (staging / "infrastructure/RISCFREE_EXPORT.toml").read_text(encoding="utf-8")
        version = field(marker, "version")
        source = field(marker, "commit")
        if field(marker, "dirty") != "false":
            raise PackageError("the export is dirty")
        stem = f"{name}-{variant}-{version}"
        checkout, bundle = output / stem, output / f"{stem}.bundle"
        for path in (checkout, bundle):
            if path.exists():
                raise PackageError(f"{path} exists; remove it first")
        staging.rename(checkout)
    finally:
        if staging.exists():
            shutil.rmtree(staging)  # Only this call's export; never a published package.

    git(checkout, "init", "-q", "-b", "main")
    git(checkout, "add", "-A")
    git(checkout, "commit", "-q", "-m",
        f"riscfree-starter {version} experiment {name} ({variant})\n\nGenerated from riscfree {source}.")
    git(checkout, "tag", TAG)
    # HEAD lets `git clone` check out `main`.
    git(checkout, "bundle", "create", "-q", str(bundle), "HEAD", "main", TAG)
    git(checkout, "bundle", "verify", "-q", str(bundle))
    return git(checkout, "rev-parse", "HEAD").strip(), bundle


def field(marker: str, key: str) -> str:
    match = re.search(rf'^{key} = "?([^"\n]+)"?$', marker, flags=re.MULTILINE)
    if not match:
        raise PackageError(f"the export marker has no {key}")
    return match.group(1)


def git(checkout: Path, *arguments: str) -> str:
    # Ignore personal and system configuration (hooks, signing, line-ending
    # conversion, templates) so that only these settings shape the commit.
    environment = {
        "PATH": os.environ["PATH"],
        "HOME": str(checkout),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_AUTHOR_NAME": "riscfree export",
        "GIT_AUTHOR_EMAIL": "export@localhost",
        "GIT_COMMITTER_NAME": "riscfree export",
        "GIT_COMMITTER_EMAIL": "export@localhost",
        "GIT_AUTHOR_DATE": FIXED_DATE,
        "GIT_COMMITTER_DATE": FIXED_DATE,
    }
    result = subprocess.run(["git", "-C", str(checkout), "-c", "core.autocrlf=false",
                             "-c", "pack.threads=1", *arguments],
                            capture_output=True, text=True, env=environment, check=False)
    if result.returncode != 0:
        raise PackageError(f"git {' '.join(arguments)}: {result.stderr.strip()}")
    return result.stdout


if __name__ == "__main__":
    sys.exit(main())
