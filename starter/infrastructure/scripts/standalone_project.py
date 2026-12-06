"""Create a new independent Git project from the current starter commit."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new directory outside this checkout")
    args = parser.parse_args()

    root = Path.cwd()
    if (Path(git(root, "rev-parse", "--show-toplevel")) != root
            or not (root / "infrastructure/RISCFREE_EXPORT.toml").is_file()):
        parser.error("run from the root of a starter checkout")
    destination = args.directory.absolute()
    destination = destination.parent.resolve() / destination.name
    if destination.is_relative_to(root):
        parser.error("choose a destination outside this checkout")
    if destination.exists() or destination.is_symlink():
        parser.error(f"destination already exists: {destination}")

    commit = git(root, "rev-parse", "HEAD")
    if git(root, "status", "--porcelain", "--untracked-files=all"):
        parser.error("commit or set aside your changes before creating the project")
    tree = git(root, "rev-parse", f"{commit}^{{tree}}")
    object_format = git(root, "rev-parse", "--show-object-format")
    for entry in git(root, "ls-tree", "-rz", commit).split("\0"):
        if entry and entry.split(" ", 1)[0] not in ("100644", "100755"):
            parser.error(f"the commit contains a symbolic link or submodule: {entry.partition(chr(9))[2]}")

    # Use fresh repository metadata and no Git environment overrides, templates,
    # global filters, or hooks in the destination. Keep the source commit local.
    isolated = {name: value for name, value in os.environ.items() if not name.startswith("GIT_")}
    isolated.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
    with TemporaryDirectory(dir=destination.parent, prefix=".starter-") as staging:
        project = Path(staging) / "project"
        project.mkdir()
        git(project, "init", "--quiet", "--initial-branch=main", "--template=",
            f"--object-format={object_format}", env=isolated)
        # Pack only the tree and its blobs. Git archive would honor export-ignore
        # and export-subst attributes and could change the committed contents.
        pack = Path(staging) / "tree.pack"
        with pack.open("wb") as output:
            subprocess.run(["git", "-C", str(root), "pack-objects", "--stdout", "--revs"],
                           input=f"{tree}\n".encode(), stdout=output, check=True)
        with pack.open("rb") as source:
            subprocess.run(["git", "-C", str(project), "index-pack", "--stdin"],
                           stdin=source, stdout=subprocess.DEVNULL, env=isolated, check=True)
        git(project, "read-tree", "--reset", "-u", tree, env=isolated)
        if git(project, "write-tree", env=isolated) != tree:
            raise ValueError("the exported tree differs from the source commit")
        git(project, "-c", "user.name=Starter project", "-c", "user.email=starter@localhost",
            "commit", "--quiet", "-m", "Start independent project", env=isolated)

        # Reserve the name exclusively, then publish the complete repository.
        destination.mkdir()
        try:
            project.rename(destination)
        except OSError:
            destination.rmdir()
            raise
    print(f"Created {destination} on main with one commit.")


def git(directory, *arguments, env=None):
    result = subprocess.check_output(["git", "-C", str(directory), *arguments], env=env)
    return os.fsdecode(result).rstrip("\n")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"standalone-project: {error}")
