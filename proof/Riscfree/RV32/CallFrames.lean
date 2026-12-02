import Riscfree.RV32.ABI

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

/-- Carve a nonwrapping private child range below an aligned, in-bounds SP. -/
theorem StackRange.reserve (parent : StackRange) (sp : BitVec 32) (bytes : Nat)
    (room : parent.low + bytes ≤ sp.toNat) (high : sp.toNat ≤ parent.high)
    (aligned : sp.toNat % 16 = 0) :
    ∃ child : StackRange, child.childAt parent sp ∧ child.low + bytes = child.high := by
  let child : StackRange := ⟨sp.toNat - bytes, sp.toNat, by omega, sp.isLt⟩
  exact ⟨child, ⟨⟨by dsimp [child]; omega, high⟩, rfl, aligned⟩, by dsimp [child]; omega⟩

/-- A callee preserves any mapped code image whose bytes it lacks permission
to write, because it preserves both those bytes and the PMA register. -/
theorem CallResult.keepsImage {images range policy resume count entry final}
    (call : CallResult images range policy resume count entry final)
    {image : LinkedImage} (loaded : image.loaded entry)
    (readonly : ∀ byte, image.base.toNat ≤ byte → byte < image.base.toNat + 4 * image.code.length →
      ∀ address width, policy.write address width → address ≤ byte → byte < address + width → False) :
    image.loaded final := by
  have bytes := loaded.withMemory final.mem (fun byte low high => call.memory byte (readonly byte low high))
  exact bytes.transfer (call.registers Register.pma_regions (by decide)) rfl

/-- Live caller bytes survive when the child writes only within its own range.
For a child with delegated write permissions, use `CallResult.memory` to
exclude writes to the specific live bytes that are still protected. -/
theorem CallResult.keepsLive {images range policy resume count entry final}
    (call : CallResult images range policy resume count entry final)
    (byte : Nat) (live : range.high ≤ byte)
    (writeScope : ∀ addr width, policy.write addr width → range.contains addr width) :
    final.mem[byte]? = entry.mem[byte]? := by
  apply call.memory byte
  intro address width allowed _ high
  have inside := (writeScope address width allowed).2.2
  omega

end Riscfree.RV32
