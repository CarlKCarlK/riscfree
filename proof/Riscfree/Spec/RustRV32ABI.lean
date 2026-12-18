import Riscfree.RV32.CallContract

/-! Layout primitives for the pinned compiled Rust RV32 target. These
encodings describe the supported binaries, since Rust does not guarantee
these layouts for arbitrary types, targets or compilers. -/

namespace Riscfree.Spec.RustRV32ABI

open LeanRV32D Riscfree.RV32

/-- A word-aligned, non-null place with a representable one-past-end address. -/
structure WordAlignedPlace (address : BitVec 32) (bytes : Nat) : Prop where
  nonnull : address ≠ 0
  aligned : address.toNat % 4 = 0
  fits : address.toNat + bytes < 2 ^ 32

def noneCode : BitVec 32 := 0
def someCode : BitVec 32 := 1

/-- Observed register return for `Option<u32>`. The payload is unspecified on `none`. -/
def OptionWordReturn (value : Option (BitVec 32)) (returned : Machine) : Prop :=
  match value with
  | none => returned.regs.get? Register.x10 = some noneCode
  | some word => returned.regs.get? Register.x10 = some someCode ∧
      returned.regs.get? Register.x11 = some word

/-- Space for a word tag followed by a word-aligned payload. -/
def optionResultRange (address : BitVec 32) (payloadBytes : Nat) : ByteRange :=
  ⟨address.toNat, 4 + payloadBytes⟩

/-- The observed indirect layout with a word tag followed by the supplied
payload representation. A `none` result leaves the payload unspecified. -/
def OptionIndirectReturn {α : Type} (payloadAt : ByteMemory → Nat → α → Prop)
    (address : BitVec 32) (value : Option α) (returned : Machine) : Prop :=
  match value with
  | none => WordAt returned.mem address.toNat noneCode
  | some payload => WordAt returned.mem address.toNat someCode ∧
      payloadAt returned.mem (address.toNat + 4) payload

end Riscfree.Spec.RustRV32ABI
