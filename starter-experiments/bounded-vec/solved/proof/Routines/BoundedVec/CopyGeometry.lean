import Routines.BoundedVec.InsertAccess
import Routines.BoundedVec.Move

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 BorrowedRawVec

def source (stride : Nat) (args : BoundedVec.InsertArgs) : Nat :=
  args.data.toNat + stride * args.index.toNat

def destination (stride : Nat) (args : BoundedVec.InsertArgs) : Nat :=
  args.data.toNat + stride * (args.index.toNat + 1)

def copyLength (stride : Nat) (args : BoundedVec.InsertArgs) : Nat :=
  stride * (args.length.toNat - args.index.toNat)

theorem copyBounds {stride : Nat} {args : BoundedVec.InsertArgs}
    (width : stride = 4 ∨ stride = 8)
    (inside : args.index.toNat ≤ args.length.toNat) (room : args.length.toNat < args.capacity.toNat)
    (fits : BoundedVec.backingEndFits stride args.toStorage) :
    source stride args + copyLength stride args ≤ destination stride args + copyLength stride args ∧
      destination stride args + copyLength stride args ≤ args.data.toNat + stride * args.capacity.toNat ∧
      destination stride args + copyLength stride args < 2 ^ 32 := by
  unfold source destination copyLength
  change args.data.toNat + stride * args.capacity.toNat < 2 ^ 32 at fits
  rcases width with rfl | rfl <;> omega

theorem copyRegisterAddresses {shift : Nat} {args : BoundedVec.InsertArgs}
    (width : shift = 2 ∨ shift = 3) (inside : args.index.toNat ≤ args.length.toNat)
    (room : args.length.toNat < args.capacity.toNat)
    (fits : BoundedVec.backingEndFits (2 ^ shift) args.toStorage) :
    let src := args.data + (args.index <<< shift)
    let dst := src + BitVec.ofNat 32 (2 ^ shift)
    let count := (args.length - args.index) <<< shift
    src.toNat = source (2 ^ shift) args ∧ dst.toNat = destination (2 ^ shift) args ∧
      count.toNat = copyLength (2 ^ shift) args := by
  have stride : 2 ^ shift = 4 ∨ 2 ^ shift = 8 := by rcases width with rfl | rfl <;> decide
  obtain ⟨ordered, _, dstEnd⟩ := copyBounds stride inside room fits
  have identity : destination (2 ^ shift) args = source (2 ^ shift) args + 2 ^ shift := by
    unfold destination source
    rw [Nat.mul_succ]
    omega
  have sourceFits : source (2 ^ shift) args < 2 ^ 32 := by omega
  have countFits : copyLength (2 ^ shift) args < 2 ^ 32 := by omega
  have strideFits : 2 ^ shift < 2 ^ 32 := by rcases stride with h | h <;> rw [h] <;> decide
  have sourceNat : (args.data + (args.index <<< shift)).toNat = source (2 ^ shift) args := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.add_mod_mod]
    unfold source
    rw [Nat.mul_comm args.index.toNat]
    exact Nat.mod_eq_of_lt sourceFits
  refine ⟨sourceNat, ?_, ?_⟩
  · rw [BitVec.toNat_add, sourceNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt strideFits, ← identity]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub_of_le inside, Nat.shiftLeft_eq]
    unfold copyLength
    rw [Nat.mul_comm]
    exact Nat.mod_eq_of_lt countFits

theorem spillAddress (sp : Word) (enough : 32 ≤ sp.toNat) :
    Memmove.spill sp = sp.toNat - 4 := by
  unfold Memmove.spill
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le enough]
  change (sp.toNat - 32 + 28) % (2 ^ 32) = sp.toNat - 4
  rw [Nat.mod_eq_of_lt (by have := sp.isLt; omega)]
  omega

theorem backingOffStack {image : ExecutableImage} {args : BoundedVec.InsertArgs} {stride stackBytes : Nat}
    {indirect : Bool} {resume sp : Word} {m : Machine}
    (entry : MachineEntry image resume sp stackBytes (BoundedVec.regions stride indirect args) m)
    {byte : Nat} (low : args.data.toNat ≤ byte)
    (high : byte < args.data.toNat + stride * args.capacity.toNat) :
    byte < sp.toNat - stackBytes ∨ sp.toNat ≤ byte :=
  regionOffStack entry
    (ownedMembers (stride := stride) (indirect := indirect) ⟨backingRange stride args.toStorage, false, false, false⟩
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    ⟨by decide, low, by change byte + 1 ≤ args.data.toNat + stride * args.capacity.toNat; omega⟩

end Routines.BoundedVec
