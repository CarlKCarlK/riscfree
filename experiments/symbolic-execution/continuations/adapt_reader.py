"""Apply the continuation experiment to a disposable clone of the reader archive."""

import argparse
import subprocess
from pathlib import Path

REVISION = "51d2a53e9b300a5bf5cff0437ef5d774e900366d"
ROUTINES = Path("proof/Routines")

REACH = """abbrev Reach (stack : StackRange) (input resume : BitVec 32) (frame : Machine)
    (post : ByteMemory → Snapshot → Prop) (start : Machine) : Prop :=
  Reaches [text] stack (framePolicy stack input) resume (SnapshotPost text.base frame post) start

theorem Reach.step {frame : Machine} {post} {start middle : Machine}
    (edge : LinkedTrace [text] stack (framePolicy stack input) resume 1 start middle)
    (rest : Reach stack input resume frame post middle) :
    Reach stack input resume frame post start :=
  Reaches.prepend edge rest

theorem Reach.last {frame : Machine} {post : ByteMemory → Snapshot → Prop} {start : Machine}
    {memory : ByteMemory} {final : Snapshot}
    (edge : LinkedTrace [text] stack (framePolicy stack input) resume 1 start
      (sync text.base { frame with mem := memory } final))
    (holds : post memory final) :
    Reach stack input resume frame post start :=
  Reaches.finish edge (by decide) (SnapshotPost.intro holds)

theorem Reach.bind {frame inner : Machine} {post innerPost} {start : Machine}
    (call : Reach stack input resume inner innerPost start)
    (rest : ∀ memory final, innerPost memory final →
      Reach stack input resume frame post (sync text.base { inner with mem := memory } final)) :
    Reach stack input resume frame post start :=
  Reaches.bindSnapshot call rest

"""

SHIFT_BLOCK = """  -- 11..20: shift the 128-bit input right by one bit
  apply Reaches.prepend (count := 10)
  · symbolic_run from 11 for 10 via index =>
      symbolic_pure context2 at index
      all_goals exact within tested.sp low1 high1
  apply Symbolic.withNamedRegisters 84 rfl
"""

ASCENT = """  apply Reaches.prepend (count := 6)
  · symbolic_run from 28 for 6 via index =>
      first
      | have : index = 28 := by rfl
        symbolic_pure context7 at index
        all_goals exact within back2 low1 high1
      | have : index = 29 := by rfl
        exact byteStoreEdge context7 ⟨index, by exact of_decide_eq_true rfl⟩ rfl rfl
          back2 back10 (by decide) (by decide) effective23 ⟨Or.inr rfl, slot23⟩ permission.1
          (within back2 low1 high1) (within back2 low1 high1)
      | have : index = 30 := by rfl
        exact byteLoadEdge context8 ⟨index, by exact of_decide_eq_true rfl⟩ rfl rfl
          back2 (by decide) (by decide) effective23 (Or.inr ⟨rfl, slot23⟩)
          permission.2 (storeByteSame _ _ _) (within back2 low1 high1) (within back2 low1 high1)
      | have : index < 33 := by exact of_decide_eq_true rfl
        symbolic_pure context8 at index
        all_goals exact within back2 low1 high1
      | exact jumpEdge context8 ⟨index, by exact of_decide_eq_true rfl⟩ rfl rfl
          (target := 140) (by decide) (by decide) (within back2 low1 high1) (within back2 low1 high1)
"""


def replace_region(source, start, end, replacement):
    position = source.index(start)
    return source[:position] + replacement + source[source.index(end, position):]


def adapt(frame, recursion, main):
    frame = frame.replace("import Riscfree.RV32.Symbolic", "import Riscfree.RV32.SymbolicContinuation\nimport Riscfree.RV32.Address", 1)
    frame = replace_region(frame, "/-- What remains of a call", "section Edges", REACH)
    frame = frame.replace("Reach.rename", "Symbolic.withNamedRegisters")
    frame = replace_region(
        frame, "  rw [show BitVec.signExtend 32 (4064#12)", "theorem offsetSlot",
        "  exact Address.subImmediateToNat (by decide) fits\n\n",
    )
    frame = replace_region(
        frame, "  rw [immediate, BitVec.toNat_add", "theorem frameSlot",
        "  exact (Address.addImmediateToNat immediate (base.symm ▸ fits)).trans (by rw [base])\n\n",
    )
    recursion = replace_region(recursion, "  -- 11..20: shift", "  intro shifted", SHIFT_BLOCK)
    recursion = recursion.replace("Reach.rename", "Symbolic.withNamedRegisters")
    recursion = replace_region(recursion, "  -- 28: addi", "  -- 29: sb", "")
    recursion = replace_region(recursion, "  apply Reach.step\n  · exact byteStoreEdge", "  -- 35: zext", ASCENT)
    main = main.replace(
        "⟨count, memory, final, positive, trace, finalPC, final10, finalSaved, _⟩",
        "⟨count, _, positive, trace, memory, final, rfl, finalPC, final10, finalSaved, _⟩",
    )
    return frame, recursion, main


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    git = ["git", "-C", str(checkout)]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    if head != REVISION or subprocess.check_output([*git, "status", "--porcelain"]):
        parser.error("expected a clean disposable clone of the exact reader archive")
    paths = [checkout / ROUTINES / name for name in
             ("Popcount128/Frame.lean", "Popcount128/Recursion.lean", "Popcount128.lean")]
    for path, source in zip(paths, adapt(*(path.read_text() for path in paths))):
        path.write_text(source)


if __name__ == "__main__":
    main()
