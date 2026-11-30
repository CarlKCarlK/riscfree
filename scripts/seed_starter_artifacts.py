"""Copy riscfree's built Lean artifacts into an exported starter project.

Usage: python3 scripts/seed_starter_artifacts.py <starter directory>

CI uses this to verify the export without rebuilding Mathlib, Sail, Pico FV,
or the shared `proof/Riscfree/` modules. It copies the Lake packages and the
artifacts of exactly the shared modules whose sources the export contains, so
no riscfree-only module (such as a completed proof) lands on the starter's
import path. Lake's traces still decide what may be reused: an artifact whose
inputs differ is rebuilt. Files are copied, not hard-linked, so building the
starter cannot alter riscfree's artifacts before CI caches them.
"""

import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    starter = Path(sys.argv[1]).resolve()
    if not (starter / "infrastructure" / "RISCFREE_EXPORT.toml").is_file():
        sys.exit(f"{starter} holds no starter export")
    source_lake = ROOT / ".lake"
    target_lake = starter / ".lake"
    if target_lake.exists():
        sys.exit(f"{target_lake} already exists; seed only a fresh export")
    target_lake.mkdir()
    subprocess.run(["cp", "-a", "--reflink=auto", str(source_lake / "packages"), str(target_lake)], check=True)
    copied = 0
    for source in sorted((starter / "proof" / "Riscfree").rglob("*.lean")):
        module = source.relative_to(starter / "proof").with_suffix("")
        for directory in [Path("build/lib/lean"), Path("build/ir")]:
            for artifact in (source_lake / directory / module.parent).glob(f"{module.name}.*"):
                destination = target_lake / directory / module.parent / artifact.name
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(artifact, destination)
                copied += 1
    print(f"seeded {target_lake} with Lake packages and {copied} shared-module artifacts")
    return 0


if __name__ == "__main__":
    sys.exit(main())
