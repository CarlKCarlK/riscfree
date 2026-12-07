"""Generate an allowlisted shared-infrastructure update for a running reader.

Usage:
    python3 scripts/reader_update.py <base checkout> <old revision> <new revision> <output directory>

<base checkout> is the one-commit checkout a reader alpha started from. The
script exports the starter at <old revision> and <new revision>, keeps only
changed files under the shared allowlist, and refuses the update if any such
file in the base checkout differs from the old export (the alpha customized
it) or if any change would touch a denied path. It writes one commit on top of
the base checkout as `reader-update.patch` for `git am`, plus `manifest.txt`
with the revisions, every included and skipped path, and SHA-256 hashes.

The patch carries shared infrastructure and guides only: never routine
proofs, specifications, approvals, experiment packages, or solutions. A
patch applies with `git am` to any history whose touched files still match
the base, including standalone projects whose history was rewritten.
"""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


REPOSITORY = Path(__file__).resolve().parent.parent
ALLOWED = ("proof/Riscfree/", "docs/")
DENIED = ("proof/Routines", "starter-experiments/", "infrastructure/RISCFREE_EXPORT.toml")
DENIED_WORDS = ("approval", "solution", "solved")


def main():
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    base, old, new, output = sys.argv[1:]
    base = Path(base).resolve()
    output = Path(output).resolve()
    if output.exists():
        sys.exit(f"{output} already exists")
    if git(base, "rev-list", "--all", "--count") != "1" or git(base, "status", "--porcelain"):
        sys.exit(f"{base} must be a clean one-commit reader base checkout")
    with TemporaryDirectory(prefix="reader-update.") as scratch:
        scratch = Path(scratch)
        exports = {label: export(revision, scratch / label) for label, revision in (("old", old), ("new", new))}
        included, skipped = changes(exports["old"], exports["new"])
        for path in included:
            if (base / path).exists() != (exports["old"] / path).exists() or (
                    (base / path).exists() and (base / path).read_bytes() != (exports["old"] / path).read_bytes()):
                sys.exit(f"{path} in the base checkout differs from the old export; refusing to overwrite it")
        if not included:
            sys.exit("no allowlisted shared file changed")
        work = scratch / "work"
        subprocess.run(["git", "clone", "-q", str(base), str(work)], check=True)
        for path in included:
            source = exports["new"] / path
            target = work / path
            if source.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(source.read_bytes())
                git(work, "add", "--", path)
            else:
                git(work, "rm", "-q", "--", path)
        message = (f"Update shared infrastructure from {old[:12]} to {new[:12]}\n\n"
                   "Allowlisted shared proof infrastructure and guides only.\n")
        git(work, "-c", "user.name=riscfree maintainer", "-c", "user.email=maintainer@localhost",
            "commit", "-q", "-m", message)
        patch = subprocess.run(["git", "-C", str(work), "format-patch", "--stdout", "-1", "HEAD"],
                               check=True, capture_output=True).stdout
        touched = git(work, "diff", "--name-only", "HEAD~1", "HEAD").splitlines()
        if sorted(touched) != sorted(included):
            sys.exit("patch paths differ from the allowlisted changes")
        output.mkdir(parents=True)
        (output / "reader-update.patch").write_bytes(patch)
        lines = [f"base {git(base, 'rev-parse', 'HEAD')}",
                 f"old {git(REPOSITORY, 'rev-parse', old)}",
                 f"new {git(REPOSITORY, 'rev-parse', new)}",
                 f"patch {sha256(patch).hexdigest()}"]
        for path in included:
            source = exports["new"] / path
            digest = sha256(source.read_bytes()).hexdigest() if source.exists() else "deleted"
            lines.append(f"include {digest} {path}")
        lines += [f"skip {path}" for path in skipped]
        (output / "manifest.txt").write_text("\n".join(lines) + "\n")
        print("\n".join(lines))


def git(directory, *arguments):
    return subprocess.run(["git", "-C", str(directory), *arguments], check=True,
                          capture_output=True, text=True).stdout.strip()


def export(revision, directory):
    checkout = directory.with_name(directory.name + "-checkout")
    subprocess.run(["git", "clone", "-q", "--no-checkout", str(REPOSITORY), str(checkout)], check=True)
    git(checkout, "checkout", "-q", "--detach", revision)
    subprocess.run([sys.executable, "-B", "scripts/export_starter.py", str(directory)], cwd=checkout,
                   check=True, capture_output=True)
    return directory


def files(root):
    return {str(path.relative_to(root)) for path in root.rglob("*") if path.is_file()}


def changes(old, new):
    included, skipped = [], []
    for path in sorted(files(old) | files(new)):
        before, after = old / path, new / path
        if before.exists() and after.exists() and before.read_bytes() == after.read_bytes():
            continue
        lowered = path.lower()
        if (path.startswith(ALLOWED) and not path.startswith(DENIED)
                and not any(word in lowered for word in DENIED_WORDS)):
            included.append(path)
        else:
            skipped.append(path)
    return included, skipped


if __name__ == "__main__":
    main()
