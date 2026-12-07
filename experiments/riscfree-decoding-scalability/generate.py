#!/usr/bin/env python3
"""Generate a synthetic decoding workload without reading any program tables."""

from argparse import ArgumentParser
from pathlib import Path
from random import Random

HEADER = """open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

set_option maxRecDepth 32768
set_option maxHeartbeats 0
"""

DECODE_STATEMENT = """theorem linkedWordsDecode (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ∀ entry ∈ instructions, ext_decode entry.1 state = .ok entry.2 state := by"""


def instruction_rows(edit_first):
    random = Random(37)
    rows = []
    for index in range(250):
        destination = random.randrange(32)
        if edit_first and index == 0:
            destination ^= 1
        source = random.randrange(32)
        if index % 2:
            immediate = random.randrange(1 << 12)
            word = (immediate << 20) | (source << 15) | (destination << 7) | 0x13
            ast = f".ITYPE ({immediate}, reg {source}, reg {destination}, .ADDI)"
        else:
            immediate = random.randrange(1 << 20)
            word = (immediate << 12) | (destination << 7) | 0x37
            ast = f".UTYPE ({immediate}, reg {destination}, .LUI)"
        rows.append((word, ast))
    assert len({word for word, _ in rows}) == len(rows)
    return rows


def write_if_changed(path, source):
    if not path.exists() or path.read_text(encoding="utf-8") != source:
        path.write_text(source, encoding="utf-8")


def lean_entries(rows):
    return ",\n  ".join(f"(0x{word:08x}, {ast})" for word, ast in rows)


def write_module(path, module, rows, proof, imports="Riscfree.RV32.Decode", notation=""):
    write_if_changed(
        path,
        f"""import {imports}

{HEADER}{notation}
namespace {module}

def instructions : List (BitVec 32 × instruction) :=
  [{lean_entries(rows)}]

{DECODE_STATEMENT}
{proof}

end {module}
""",
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--edit-first", action="store_true",
                        help="change only the first instruction's destination")
    parser.add_argument("--families", action="store_true",
                        help="generate the tables using checked encoding-class theorems")
    args = parser.parse_args()
    rows = instruction_rows(args.edit_first)
    args.output.mkdir(parents=True, exist_ok=True)
    if args.families:
        proof = """  unfold instructions
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals
    first
    | exact DecodeBench.decodeLui _ state privilege landingPad (by decide)
    | exact DecodeBench.decodeAddi _ state privilege landingPad (by decide) (by decide)"""
        for module, subset in (("Fast10", rows[:10]), ("Fast", rows)):
            write_module(
                args.output / f"{module}.lean", module, subset, proof,
                imports="Families", notation='\nlocal notation "reg" => regidx.Regidx\n',
            )
        return
    baseline = "  decode_table_normal_form instructions [privilege, landingPad]"
    for module, subset in (("Baseline10", rows[:10]), ("Baseline", rows)):
        write_module(args.output / f"{module}.lean", module, subset, baseline)
    chunk_names = []
    for start in range(0, len(rows), 32):
        module = f"Chunk{len(chunk_names)}"
        write_module(args.output / f"{module}.lean", module, rows[start : start + 32], baseline)
        chunk_names.append(module)
    imports = "\n".join(f"import {name}" for name in chunk_names)
    # Match the right-nested disjunction in the rcases pattern below.
    chunks = " ++ (\n  ".join(f"{name}.instructions" for name in chunk_names)
    chunks += ")" * (len(chunk_names) - 1)
    cases = "\n".join(
        f"  · exact {name}.linkedWordsDecode state privilege landingPad entry member"
        for name in chunk_names
    )
    write_if_changed(
        args.output / "Chunked.lean",
        f"""{imports}

{HEADER}
namespace Chunked

def instructions : List (BitVec 32 × instruction) :=
  {chunks}

private def expected : List (BitVec 32 × instruction) :=
  [{lean_entries(rows)}]

-- Check the order and the exact word/AST pairs, including after a cached edit.
theorem sameInput : instructions = expected := rfl

{DECODE_STATEMENT}
  intro entry member
  simp only [instructions, List.mem_append] at member
  rcases member with {" | ".join("member" for _ in chunk_names)}
{cases}

end Chunked
""",
    )


if __name__ == "__main__":
    main()
