import Riscfree.RV32.CallContract

/-! A bounded stack interval has the same accessibility condition as its
start-and-size projection. The stack pointer itself may also be at the
interval's upper endpoint, which is outside the accessible bytes. -/
namespace Riscfree.RV32

open LeanRV32D

theorem StackRange.accessible_iff_byteRange (range : StackRange) (machine : Machine) :
    StackAccessible range machine ↔
      (⟨range.low, range.high - range.low⟩ : ByteRange).Accessible machine := by
  have endAddress : range.low + (range.high - range.low) = range.high := by
    have := range.ordered
    omega
  constructor
  · intro stack address width supported aligned inside
    have access : range.contains address width := by
      simpa only [ByteRange.contains, endAddress, StackRange.contains] using inside
    have valid : address < 2 ^ 32 := by
      have fits := range.fits
      have upper := access.2.2
      omega
    have logical : (BitVec.ofNat 32 address).toNat = address := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt valid]
    have physical : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, logical, BitVec.toNat_ofNat]
    have mapped := stack (BitVec.ofNat 32 address) width supported
      (by rw [logical]; exact aligned) (by rw [logical]; exact access)
    rw [physical] at mapped
    exact mapped
  · intro bytes address width supported aligned inside
    have physical : address.setWidth 34 = BitVec.ofNat 34 address.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [physical]
    apply bytes address.toNat width supported aligned
    simpa only [ByteRange.contains, endAddress, StackRange.contains] using inside

end Riscfree.RV32
