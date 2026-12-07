"""Package experiment variants for publication.

Usage: python3 scripts/package_experiment.py <name> proof-free|solved <output directory>
       python3 scripts/package_experiment.py --release <output directory>
       python3 scripts/package_experiment.py --ci <output directory>

The first form writes `<output>/<name>-<variant>-<version>/`, a Git repository
with one commit holding the export from `scripts/export_starter.py
--experiment`, and `<output>/<name>-<variant>-<version>.bundle`, which a
reader clones. The commit is tagged `experiment-baseline`, so the starter's
`just reset-experiment` returns to it without `just mark-baseline`.

`--release` packages every cataloged variant (`proof-free` only) of every
published experiment in the default export's catalog (`infrastructure/experiments.json`),
checks that each commit ID equals the catalog's, and writes `SHA256SUMS` for
the bundles. These are the files a starter release publishes as GitHub release assets.

`--ci` packages both `proof-free` and `solved` variants of every experiment
matching `starter/VERSION` (including internal/unpublished regression suites)
and writes `SHA256SUMS`. Never publish `--ci` output.

The commit uses a fixed author, committer, date, and message and ignores the
user's and the system's Git configuration (see `commit_package` in
`export_starter.py`, which also computes the catalog), so the same riscfree
commit always produces the same commit ID. Bundle bytes can differ between
Git versions; readers check the commit ID. The two variants are separate
repositories: nothing in a proof-free repository's history refers to the
solved one.

Only committed riscfree files are packaged; uncommitted changes are refused.
"""

import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

from export_starter import (  # noqa: E402
    CATALOG, PACKAGE_TAG, VARIANTS, ExportError, commit_package, experiment_names,
    experiment_sources, package_git, package_message, package_name)

ROOT = Path(__file__).resolve().parent.parent


class PackageError(Exception):
    pass


def main() -> int:
    arguments = sys.argv[1:]
    try:
        if len(arguments) == 2 and arguments[0] == "--release":
            release(Path(arguments[1]).resolve())
            return 0
        if len(arguments) == 2 and arguments[0] == "--ci":
            release_ci(Path(arguments[1]).resolve())
            return 0
        if len(arguments) != 3 or arguments[1] not in ("proof-free", "solved"):
            print(__doc__, file=sys.stderr)
            return 2
        name, variant, output = arguments[0], arguments[1], Path(arguments[2]).resolve()
        commit, bundle = package(name, variant, output)
    except (PackageError, ExportError) as error:
        print(f"package-experiment: {error}", file=sys.stderr)
        return 1
    print(f"package-experiment: {bundle.name} commit {commit} sha256 {sha256(bundle)}")
    return 0


def release(output: Path) -> None:
    """Package every cataloged experiment and check its commit ID."""
    if output.exists() and any(output.iterdir()):
        raise PackageError(f"{output} is not empty")
    output.mkdir(parents=True, exist_ok=True)
    default = output / ".default"
    try:
        export(default)
        catalog = json.loads((default / CATALOG).read_text(encoding="utf-8"))
    finally:
        if default.exists():
            shutil.rmtree(default)  # This call's export.
    sums = []
    for entry in catalog["experiments"]:
        for variant, expected in sorted(entry["variants"].items()):
            commit, bundle = package(entry["name"], variant, output)
            if commit != expected["commit"] or bundle.name != expected["bundle"]:
                raise PackageError(f"{bundle.name} commit {commit} differs from the catalog's "
                                   f"{expected['bundle']} {expected['commit']}")
            print(f"package-experiment: {bundle.name} commit {commit} matches the catalog")
            sums.append(f"{sha256(bundle)}  {bundle.name}\n")
    (output / "SHA256SUMS").write_text("".join(sums))
    print(f"package-experiment: {len(sums)} bundles for starter {catalog['starter_version']} in {output}")


def release_ci(output: Path) -> None:
    """Package both proof-free and solved variants for every current-version experiment (CI only)."""
    if output.exists() and any(output.iterdir()):
        raise PackageError(f"{output} is not empty")
    output.mkdir(parents=True, exist_ok=True)
    version = (ROOT / "starter/VERSION").read_text(encoding="utf-8").strip()
    sums = []
    for name in experiment_names(allow_dirty=False):
        manifest_data, _, _, _ = experiment_sources(name, allow_dirty=False)
        if manifest_data.get("starter_version") != version:
            continue
        for variant in VARIANTS:
            commit, bundle = package(name, variant, output)
            print(f"package-experiment: {bundle.name} commit {commit} (CI)")
            sums.append(f"{sha256(bundle)}  {bundle.name}\n")
    (output / "SHA256SUMS").write_text("".join(sums))
    print(f"package-experiment: {len(sums)} CI bundles for starter {version} in {output}")


def package(name: str, variant: str, output: Path) -> tuple[str, Path]:
    """Export, commit, and bundle the variant; return its commit and bundle."""
    output.mkdir(parents=True, exist_ok=True)
    staging = output / f".{name}-{variant}.staging"
    if staging.exists():
        raise PackageError(f"{staging} exists; remove it first")
    try:
        export(staging, "--experiment", name, "--variant", variant)
        marker = (staging / "infrastructure/RISCFREE_EXPORT.toml").read_text(encoding="utf-8")
        version, source = field(marker, "version"), field(marker, "commit")
        if field(marker, "dirty") != "false":
            raise PackageError("the export is dirty")
        stem = package_name(name, variant, version)
        checkout, bundle = output / stem, output / f"{stem}.bundle"
        for path in (checkout, bundle):
            if path.exists():
                raise PackageError(f"{path} exists; remove it first")
        staging.rename(checkout)
    finally:
        if staging.exists():
            shutil.rmtree(staging)  # Only this call's export; never a published package.
    commit = commit_package(checkout, package_message(version, name, variant, source))
    # HEAD lets `git clone` check out `main`.
    package_git(checkout, "bundle", "create", "-q", str(bundle), "HEAD", "main", PACKAGE_TAG)
    package_git(checkout, "bundle", "verify", "-q", str(bundle))
    return commit, bundle


def export(directory: Path, *arguments: str) -> None:
    result = subprocess.run([sys.executable, str(ROOT / "scripts/export_starter.py"), *arguments,
                             str(directory)], capture_output=True, text=True, check=False)
    if result.returncode != 0:
        raise PackageError(result.stderr.strip() or result.stdout.strip())


def field(marker: str, key: str) -> str:
    match = re.search(rf'^{key} = "?([^"\n]+)"?$', marker, flags=re.MULTILINE)
    if not match:
        raise PackageError(f"the export marker has no {key}")
    return match.group(1)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


if __name__ == "__main__":
    sys.exit(main())
