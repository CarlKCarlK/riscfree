"""Extract the archived phase proofs and regenerate their trace composition."""

import argparse
import hashlib
import re
import subprocess
from pathlib import Path

REVISION = "f538f3a7617be33ff3d4462f225197260b5c97d4"
PROOF_SHA256 = "f5ee829cfd3fb1b74480c62b0c764a540fe4b84808a31bb057f6e2516867c5d8"
PHASES = {"prologue": (0, 11), "epilogue": (35, 5), "ascend": (28, 6)}

HEADER = """import Routines.Popcount128
import Riscfree.RV32.Symbolic

namespace Routines.Popcount128

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

section
variable {base stop input : Word} {range : StackRange} {frame : Machine}
variable (context : Frame base range frame)
  (fresh : ∀ index, (image base).address index ≠ stop)
include context fresh

"""


def phase(source, name):
    start = source.index(f"\ntheorem {name} (") + 1
    end = source.index("\n\n", start)
    return source[start:end]


def compose(statement, index, count):
    prefix, first, rest = statement.partition("\n  refine prepend ")
    if not first:
        raise ValueError("missing first edge")
    edges = (first + rest).split("\n  refine prepend ")
    if edges.pop(0):
        raise ValueError("unexpected content before first edge")
    final_start = edges[-1].index("\n  exact ")
    final = edges[-1][final_start:].removeprefix("\n  exact ")
    edges[-1] = edges[-1][:final_start]
    terms = []
    for edge in edges:
        if not edge.startswith("(") or not edge.endswith(") ?_"):
            raise ValueError(f"unexpected edge: {edge}")
        terms.append(edge[1:-4])
    terms.append(final)
    if len(terms) != count:
        raise ValueError(f"expected {count} edges, got {len(terms)}")
    return prefix + f"\n  symbolic_run from {index} using [\n    " + ",\n    ".join(terms) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    raw = subprocess.check_output(
        ["git", "-C", str(args.archive), "show", f"{REVISION}:proof/Routines/Popcount128.lean"]
    )
    if hashlib.sha256(raw).hexdigest() != PROOF_SHA256:
        raise ValueError("unexpected archived proof digest")
    source = raw.decode()
    args.output.mkdir(parents=True, exist_ok=True)
    for label, symbolic in [("ManualPhases", False), ("SymbolicPhases", True)]:
        declarations = []
        for name, (index, count) in PHASES.items():
            declaration = phase(source, name)
            if symbolic:
                declaration = compose(declaration, index, count)
            declarations.append(re.sub(r"^theorem \w+", f"theorem {label}_{name}", declaration))
        (args.output / f"{label}.lean").write_text(HEADER + "\n\n".join(declarations) + "\n\nend\n\nend Routines.Popcount128\n")


if __name__ == "__main__":
    main()
