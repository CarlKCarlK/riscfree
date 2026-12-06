import Riscfree.RV32.SymbolicContinuation
import Riscfree.RV32.Address

open Riscfree.RV32
open Riscfree.RV32.Symbolic
open LeanRV32D LeanRV32D.Functions RV32IM
open Concrete (Snapshot)

-- Rebased three-instruction slice from RangeInsert/DeleteTable.lean, PC 0xa4.
def rangeDeleteImage (base : BitVec 32) : LinkedImage :=
  ⟨base, [(0x40a70733, .RTYPE (reg 10, reg 14, reg 14, .SUB)),
    (0xfff74513, .ITYPE (0xfff, reg 14, reg 10, .XORI)),
    (0x00a58cb3, .RTYPE (reg 10, reg 11, reg 25, .ADD))]⟩

abbrev difference (state : Snapshot) := state.value 14 - state.value 10
abbrev complement (state : Snapshot) := difference state ^^^ 0xffffffff#32

def rangeDeleteEnd (state : Snapshot) : Snapshot :=
  ((state.write 4 14 (difference state)).write 8 10 (complement state)).write 12 25
    (state.value 11 + complement state)

-- The instruction at RangeInsert/DeleteTable.lean PC 0x94.
def rangeAndImage (base : BitVec 32) : LinkedImage :=
  ⟨base, [(0x00d57a33, .RTYPE (reg 13, reg 10, reg 20, .AND))]⟩

-- Rebased adjacent words from SortedMap/Insert/Table.lean. The AUIPC
-- executes at relative PC 4 so the benchmark exercises both PC terms.
def mapImage (base : BitVec 32) : LinkedImage :=
  ⟨base, [(0x00050913, .ITYPE (0, reg 10, reg 18, .ADDI)),
    (0x00000097, .UTYPE (0, reg 1, .AUIPC))]⟩
