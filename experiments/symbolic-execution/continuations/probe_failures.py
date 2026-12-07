"""Extract limited failure reproductions from the exact reader archive."""

import argparse
import json
import subprocess
from pathlib import Path

from adapt_reader import REVISION


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()

    def read(path):
        return subprocess.check_output(
            ["git", "-C", str(args.archive), "show", f"{REVISION}:{path}"], text=True
        )

    args.output.mkdir()
    log = read("experiments/popcount128-2026-12-04/build-log.jsonl").splitlines()
    attempt = json.loads(log[23])["command"]
    # Extract a Lean here-document as data. The archived shell command is not run.
    immediate = attempt.split("<<'EOF'\n", 1)[1].split("\nEOF\n", 1)[0]
    (args.output / "ImmediateFailure.lean").write_text(immediate + "\n")
    setup, _, comparison = immediate.partition("theorem a2 ")
    corrected = comparison[comparison.index("theorem a3 "):]
    (args.output / "ImmediateControl.lean").write_text(setup + corrected + "\n")

    frame = read("proof/Routines/Popcount128/Frame.lean")
    trim = frame.index("theorem restoredSp")
    before, tail = frame[:trim].split("theorem entryBlock", 1)
    fixed = "first | exact absurd (by decide) outside | exact same _"
    if tail.count(fixed) != 2:
        raise ValueError("expected two register-preservation proof sites")
    for name, proof in [
        ("ReaderSnapshotFailure", tail.replace(fixed, "first | exact same _ | exact absurd (by decide) outside")),
        ("ReaderSnapshotControl", tail),
    ]:
        (args.output / f"{name}.lean").write_text(
            before + "theorem entryBlock" + proof + "end Routines.Popcount128.Proof\n"
        )


if __name__ == "__main__":
    main()
