"""Replace an exported starter's routines with the `starter-fixture/` proof.

Usage: python3 scripts/apply_starter_fixture.py <starter directory>

The exported starter has one unproved routine, so its `just prove` fails by
design. CI applies this fixture to a fresh export to run every guardrail of
`just prove` on a completed proof: it copies each committed file under
`starter-fixture/` (except its README) to the same path in the export,
overwriting the starter's routines, cases, registry, and approvals. The
export itself never contains these files.
"""

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = "starter-fixture"


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    starter = Path(sys.argv[1]).resolve()
    if not (starter / "infrastructure" / "RISCFREE_EXPORT.toml").is_file():
        sys.exit(f"{starter} holds no starter export")
    listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z", "--", FIXTURE],
                            capture_output=True, check=True).stdout.decode().split("\0")
    paths = [path for path in listed if path and path != f"{FIXTURE}/README.md"]
    if not paths:
        sys.exit(f"{FIXTURE} has no committed files")
    for path in paths:
        destination = starter / path[len(FIXTURE) + 1:]
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes((ROOT / path).read_bytes())
    print(f"applied {len(paths)} fixture files to {starter}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
