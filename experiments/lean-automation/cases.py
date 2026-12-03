"""Sources and common simplification per goal. Each baseline is independent of
the automation variants; source references and extraction notes are in README.
"""

IMPORTS = {
    "correctness": """import RawVec.Insert
import SortedMap.Remove
open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32
open Riscfree.RawVec Riscfree.RawVec.Insert
open Riscfree.SortedMap.Remove (frameBase frameLowered)
""",
    "counterexamples": """import Routines.Popcount128.Spec
open Riscfree.RV32 Routines.Popcount128
""",
}

CASES = {
    "outsideCode": (
        "correctness",
        """{codeBytes : Nat} {base : Word} {width narrower address : Nat}
    (apart : outsideCode codeBytes base width address) (le : narrower ≤ width) :
    outsideCode codeBytes base narrower address""",
        "unfold outsideCode at *\nomega",
        "simp only [outsideCode] at *",
    ),
    "slotSucc": (
        "correctness",
        """{α : Type} [Element α] (call : Call α) (index : Nat) :
    call.slot (index + 1) = call.slot index + Element.bytes α""",
        "unfold Call.slot\nrw [Nat.mul_succ]\nomega",
        "simp only [Call.slot, Nat.mul_succ]",
    ),
    "slotMono": (
        "correctness",
        """{α : Type} [Element α] (call : Call α) {low high : Nat} (le : low ≤ high) :
    call.slot low ≤ call.slot high""",
        "unfold Call.slot\nhave := Nat.mul_le_mul_left (Element.bytes α) le\nomega",
        "simp only [Call.slot]",
    ),
    "slotFits": (
        "correctness",
        """{α : Type} [Element α] {codeBytes : Nat} {base : Word} {original : Machine}
    {call : Call α} (buffer : Buffer codeBytes base original call) {index : Nat}
    (bound : index ≤ call.length.toNat) : call.slot index + Element.bytes α ≤ 2 ^ 32""",
        """have before := call.slotBefore (show index < call.length.toNat + 1 by omega)
have fits := buffer.fits
omega""",
        "simp only [← Call.slotSucc]",
    ),
    "headerOffset": (
        "correctness",
        """{α : Type} {original : Machine} {call : Call α} (header : Header original call)
    (offset : Nat) (bound : offset ≤ 8) :
    (call.header + BitVec.ofNat 32 offset).toNat = call.header.toNat + offset""",
        """have fits := header.fits
rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 32)]
exact Nat.mod_eq_of_lt (by omega)""",
        "simp only [BitVec.toNat_add, BitVec.toNat_ofNat]",
    ),
    "frameAddress": (
        "correctness",
        """{sp : Word} (fits : 16 ≤ sp.toNat) (offset : Word) (small : offset.toNat ≤ 12) :
    (frameBase sp + offset).toNat = sp.toNat - 16 + offset.toNat""",
        """have below := sp.isLt
have le : 16#32 ≤ sp := BitVec.le_def.mpr fits
rw [frameLowered, BitVec.toNat_add, BitVec.toNat_sub_of_le le]
change (sp.toNat - 16 + offset.toNat) % 2 ^ 32 = _
exact Nat.mod_eq_of_lt (by omega)""",
        """simp only [frameLowered, BitVec.toNat_add,
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr fits : 16#32 ≤ sp),
  show (16#32).toNat = 16 from rfl]""",
    ),
    "deniedStore": (
        "counterexamples",
        ": ¬ (StackRange.below 0x5000 64).contains 0 4",
        "unfold StackRange.contains\ndecide",
        "simp only [StackRange.below, StackRange.contains, BitVec.toNat_ofNat]",
    ),
    "recursiveStack": (
        "counterexamples",
        """(register : Option (BitVec 32)) (sp : BitVec 32)
    (read : register = some sp) (observed : register = some 0x4fa0)
    (low : (StackRange.below 0x5000 Spec.stackBudget).low ≤ sp.toNat) : False""",
        """have same := Option.some.inj (read.symm.trans observed)
subst sp
exact (by decide : ¬ (StackRange.below 0x5000 Spec.stackBudget).low ≤ (0x4fa0#32).toNat) low""",
        "simp only [Spec, stackBudget, StackRange.below, BitVec.toNat_ofNat] at low",
    ),
    "disjointBelow": (
        "counterexamples",
        """{range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (disjoint : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩""",
        "simp only [ByteRange.disjoint] at disjoint ⊢\nomega",
        "simp only [ByteRange.disjoint] at disjoint ⊢",
    ),
}

EXTRA = {
    "frameAddress": {
        "wrapped_omega": "unfold frameBase\nomega",
        "nowrap_simp_omega": """simp only [frameLowered, BitVec.toNat_add,
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr fits : 16#32 ≤ sp),
  show (16#32).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega :
    sp.toNat - 16 + offset.toNat < 2 ^ 32)]""",
        "wrapped_grind": "unfold frameBase\ngrind",
        "wrapped_lia": "unfold frameBase\nlia",
        "hint": "grind [frameLowered]",
    },
    "outsideCode": {"hint": "grind [outsideCode]", "hint_only": "grind only [outsideCode]"},
    "disjointBelow": {"hint": "grind [ByteRange.disjoint]"},
    "recursiveStack": {"hint": "grind [Spec, stackBudget, StackRange.below]"},
    "slotSucc": {"hint": "grind [Call.slot, Nat.mul_succ]", "hint_only": "grind only [Call.slot]"},
    "slotMono": {"hint": "grind [Call.slot, Nat.mul_le_mul_left]"},
    "slotFits": {
        "hint": "grind [Buffer.fits, Call.slotBefore, Call.slotSucc]",
        "explicit_bound": """rw [← Call.slotSucc]
exact (call.slotMono (Nat.succ_le_succ bound)).trans buffer.fits""",
    },
    "headerOffset": {
        "hint": "grind [Header.fits]",
        "hint_only": "grind only [!Header.fits, = BitVec.toNat_add, = BitVec.toNat_ofNat]",
        "explicit_bound": "have fits := header.fits\nsimp only [BitVec.toNat_add, BitVec.toNat_ofNat]\nomega",
    },
    "deniedStore": {"hint": "grind [StackRange.below, StackRange.contains]"},
}
