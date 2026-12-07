#!/usr/bin/env python3
"""List the starter's experiments, or create a workspace for one.

Usage: python3 infrastructure/scripts/select_experiment.py
       python3 infrastructure/scripts/select_experiment.py <name> [proof-free|solved]
           [--bundle <file>] [--destination <directory>]

With no name, list the experiments published for this starter version, from
`infrastructure/experiments.json` (or, outside a checkout, from the copy in
the container image).

With a name, create a new Git checkout of the experiment: proof-free (the
default) holds the Rust code and approved specifications without proofs;
solved adds the completed proof or counterexample, and like `just
reset-experiment` it runs only in an interactive terminal, for people. The checkout is cloned from
the experiment's bundle: the local copy that `--bundle` names, a proof-free
bundle in the container image, or the starter release's asset. It must have exactly one commit, the one the catalog
names, tagged `experiment-baseline`, so that `just reset-experiment` can
return to it. Its remote is removed. Anything else is refused, and nothing is
left behind.

The checkout goes next to this one (or, run from the image, into the current
directory), in `<name>` or `<name>-solved`, unless `--destination` names a
new directory. An agent can read every directory in
its container, so a proof-free workspace is independent only in its own
volume, without the default starter or a solved checkout beside it. See
`docs/experiments.md`.
"""

import json
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

CHECKOUT = Path(__file__).resolve().parent.parent.parent
CATALOGS = (CHECKOUT / "infrastructure/experiments.json", Path("/opt/riscfree-starter/experiments.json"))
VARIANTS = ("proof-free", "solved")
# Proof-free bundles that a container image may carry, for offline use.
IMAGE_BUNDLES = Path("/opt/riscfree-starter/experiments")


class SelectError(Exception):
    pass


def main() -> int:
    try:
        arguments = parse(sys.argv[1:])
    except SelectError as error:
        print(f"experiment: {error}\n\n{__doc__}", file=sys.stderr)
        return 2
    try:
        catalog = load_catalog()
        if arguments["name"] is None:
            print(listing(catalog))
        else:
            create(catalog, **arguments)
    except SelectError as error:
        print(f"experiment: {error}", file=sys.stderr)
        return 1
    return 0


def parse(arguments: list[str]) -> dict:
    options = {"bundle": None, "destination": None}
    positional = []
    while arguments:
        argument = arguments.pop(0)
        if argument in ("--bundle", "--destination"):
            if not arguments:
                raise SelectError(f"{argument} needs a value")
            options[argument[2:]] = Path(arguments.pop(0)).resolve()
        elif argument.startswith("-"):
            raise SelectError(f"unknown option {argument}")
        else:
            positional.append(argument)
    if len(positional) > 2 or (len(positional) == 2 and positional[1] not in VARIANTS):
        raise SelectError("expected a name and optionally proof-free or solved")
    if not positional and (options["bundle"] or options["destination"]):
        raise SelectError("--bundle and --destination need an experiment name")
    return {"name": positional[0] if positional else None,
            "variant": positional[1] if len(positional) == 2 else "proof-free", **options}


def load_catalog() -> dict:
    for path in CATALOGS:
        if path.is_file():
            return json.loads(path.read_text(encoding="utf-8"))
    raise SelectError("this starter has no experiment catalog (infrastructure/experiments.json)")


def listing(catalog: dict) -> str:
    lines = [f"Experiments for riscfree-starter {catalog['starter_version']}:", ""]
    for entry in catalog["experiments"]:
        lines.append(f"  {entry['name']}: {entry['title']}")
        lines.append(f"      {entry['description']}")
    if not catalog["experiments"]:
        lines.append("  (none)")
    lines += ["", "Create one with `just experiment <name>` (proof-free) or "
              "`just experiment <name> solved`. See docs/experiments.md."]
    return "\n".join(lines)


def create(catalog: dict, name: str, variant: str, bundle: Path | None, destination: Path | None) -> None:
    entries = {entry["name"]: entry for entry in catalog["experiments"]}
    if name not in entries:
        raise SelectError(f"no experiment {name!r} for starter {catalog['starter_version']}; "
                          f"available: {', '.join(sorted(entries)) or 'none'}")
    expected = entries[name]["variants"][variant]
    # Like `reset-experiment`, this is for people: coding agents usually run
    # commands without a terminal. It guards against accidents, not abuse.
    if variant == "solved" and not (sys.stdin.isatty() and sys.stdout.isatty()):
        raise SelectError("run this yourself, in a terminal: coding agents must not fetch solved experiments")
    if destination is None:
        # Beside this checkout, or in the current directory when run from the image.
        parent = CHECKOUT.parent if (CHECKOUT / "infrastructure/RISCFREE_EXPORT.toml").is_file() else Path.cwd()
        destination = parent / (name if variant == "proof-free" else f"{name}-solved")
    if destination.exists() or destination.is_symlink():
        raise SelectError(f"{destination} already exists")
    if not destination.parent.is_dir():
        raise SelectError(f"{destination.parent} is not a directory")

    try:
        staging = Path(tempfile.mkdtemp(prefix=f".{destination.name}.", dir=destination.parent))
    except OSError as error:
        raise SelectError(f"cannot write in {destination.parent} ({error})") from error
    try:
        if bundle is None and (IMAGE_BUNDLES / expected["bundle"]).is_file():
            bundle = IMAGE_BUNDLES / expected["bundle"]
        if bundle is None:
            url = catalog["release_assets"] + expected["bundle"]
            print(f"experiment: downloading {url}", file=sys.stderr)
            bundle = staging / expected["bundle"]
            try:
                with urllib.request.urlopen(url, timeout=60) as response, bundle.open("wb") as output:
                    shutil.copyfileobj(response, output)
            except OSError as error:
                raise SelectError(f"could not download {url} ({error}); download it elsewhere and "
                                  "pass --bundle <file>") from error
        elif not bundle.is_file():
            raise SelectError(f"{bundle} is not a file")
        checkout = staging / "checkout"
        git(staging, "clone", "-q", str(bundle), str(checkout))
        check_checkout(checkout, expected["commit"])
        git(checkout, "remote", "remove", "origin")
        checkout.rename(destination)
    finally:
        shutil.rmtree(staging)  # This call's temporary directory.
    print(f"experiment: created {destination} at {expected['commit'][:12]} ({name}, {variant})")
    others = [path for path in destination.parent.iterdir()
              if path != destination and (path / "infrastructure/RISCFREE_EXPORT.toml").is_file()]
    if variant == "proof-free" and others:
        print("experiment: an agent working here can also read "
              + ", ".join(str(path) for path in sorted(others))
              + "; for an independent attempt, use a separate volume (docs/experiments.md)", file=sys.stderr)
    print(f"experiment: open {destination} (in VS Code: File > Open Folder), then run `just setup`")


def check_checkout(checkout: Path, commit: str) -> None:
    head = git(checkout, "rev-parse", "HEAD")
    if head != commit:
        raise SelectError(f"the bundle holds commit {head}, not the catalog's {commit}")
    if git(checkout, "rev-list", "--all", "--count") != "1":
        raise SelectError("the bundle holds more than one commit")
    tag = subprocess.run(["git", "-C", str(checkout), "rev-parse", "-q", "--verify",
                          "refs/tags/experiment-baseline^{commit}"], capture_output=True, text=True, check=False)
    if tag.stdout.strip() != commit:
        raise SelectError("the bundle's experiment-baseline tag does not name its commit")


def git(directory: Path, *arguments: str) -> str:
    result = subprocess.run(["git", "-C", str(directory), *arguments], capture_output=True, text=True, check=False)
    if result.returncode != 0:
        raise SelectError(f"git {' '.join(arguments)}: {result.stderr.strip()}")
    return result.stdout.strip()


if __name__ == "__main__":
    sys.exit(main())
