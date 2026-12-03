import RawVec.Insert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32
open Riscfree.RawVec.Insert

set_option autoImplicit false
set_option warningAsError true

theorem pilot_headerOffset_originalAttribute {α : Type} {original : Machine} {call : Call α}
    (header : Header original call) (offset : Nat) (bound : offset ≤ 8) :
    (call.header + BitVec.ofNat 32 offset).toNat = call.header.toNat + offset := by
  grind [Header.fits]

-- Simulate the library dropping one registered E-matching rule.
attribute [-grind] BitVec.toNat_add

theorem pilot_headerOffset_removedAttribute {α : Type} {original : Machine} {call : Call α}
    (header : Header original call) (offset : Nat) (bound : offset ≤ 8) :
    (call.header + BitVec.ofNat 32 offset).toNat = call.header.toNat + offset := by
  fail_if_success grind [Header.fits]
  grind only [!Header.fits, = BitVec.toNat_add, = BitVec.toNat_ofNat]
