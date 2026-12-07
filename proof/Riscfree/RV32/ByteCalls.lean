import Riscfree.RV32.WordCalls
import Riscfree.RV32.Subword

/-! Exact trace edges for byte spills and reloads. -/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

def BytePermission (frame : Machine) (address : BitVec 32) (write : Bool) : Prop :=
  ∃ regions region,
    frame.regs.get? Register.pma_regions = some regions ∧
    matching_pma regions (.Physaddr (address.setWidth 34)) 1 = some region ∧
    (if write then region.attributes.writable else region.attributes.readable) = true

namespace WordContext

variable {image : LinkedImage} {policy : AccessPolicy} {stop : BitVec 32} {frame : Machine}
variable (context : WordContext image policy stop frame)
include context

theorem afterMemory (memory : ByteMemory)
    (same : ∀ byte, image.base.toNat ≤ byte → byte < image.base.toNat + 4 * image.code.length →
      memory[byte]? = frame.mem[byte]?) :
    WordContext image policy stop {frame with mem := memory} where
  mode := context.mode.withMemory memory
  multiply := by
    obtain ⟨misa, stored, ext⟩ := context.multiply
    have register : frame.regs.get? Register.misa = some misa := readReg_succ.mp stored
    exact ⟨misa, readReg_succ.mpr register, ext⟩
  loaded := context.loaded.withMemory memory same
  decodeWords := context.decodeWords
  uncompressed := context.uncompressed
  stopOutside := context.stopOutside
  readable := context.readable
  writable := context.writable
  immutable := context.immutable

theorem afterByteStore (address : Nat) (value : BitVec 8)
    (outside : address < image.base.toNat ∨ image.base.toNat + 4 * image.code.length ≤ address) :
    WordContext image policy stop (setByte frame address value) :=
  context.afterMemory _ fun byte low high => storeByteOutside _ _ _ _ (by omega)

variable {S : Type} [RegisterView S]

theorem sb {range : StackRange} {state next : S} {pointer value : BitVec 32}
    {imm : BitVec 12} {address src : regidx} (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .STORE (imm, src, address, 1))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (addressRead : read_xreg (regidx_to_fin address) (sync image.base frame state) =
      .ok pointer (sync image.base frame state))
    (sourceRead : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok value (sync image.base frame state))
    (allowed : policy.write (pointer + imm.signExtend 32).toNat 1)
    (permission : BytePermission frame (pointer + imm.signExtend 32) true)
    (jumps : Jumps state next (RegisterView.pc state + 4#32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base
      (setByte frame (pointer + imm.signExtend 32).toNat (value.setWidth 8)) next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state)
      (sync image.base (setByte frame (pointer + imm.signExtend 32).toNat (value.setWidth 8)) next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨regions, region, read, matched, writable⟩ := permission
  have retired := Step.sb fetched decoded addressRead sourceRead
    (context.mode.toMachineState.storeByte state _ _ _ regions region
      (readReg_succ.mpr read) matched writable) jumps
  refine context.one index atPC retired ?_ within withinLast
  rw [operation]
  refine .store addressRead allowed fun byte outside => ?_
  rw [syncMem, syncMem]
  change byte < (pointer + imm.signExtend 32).toNat ∨ (pointer + imm.signExtend 32).toNat + 1 ≤ byte at outside
  exact storeByteOutside _ _ _ _ (by omega)

theorem lbu {range : StackRange} {state next : S} {pointer : BitVec 32} {value : BitVec 8}
    {imm : BitVec 12} {src dst : regidx} (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .LOAD (imm, src, dst, true, 1))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (source : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok pointer (sync image.base frame state))
    (allowed : policy.read (pointer + imm.signExtend 32).toNat 1)
    (permission : BytePermission frame (pointer + imm.signExtend 32) false)
    (initialized : frame.mem[(pointer + imm.signExtend 32).toNat]? = some value)
    (dest : regidx_to_fin dst ∈ tracked S) (writes : Writes state next (regidx_to_fin dst) (value.setWidth 32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state)
      (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨regions, region, read, matched, readable⟩ := permission
  have retired := Step.lbu fetched decoded source
    (context.mode.toMachineState.loadByte state _ _ _ _ regions region
      (readReg_succ.mpr read) matched readable initialized) dest writes
  refine context.one index atPC retired ?_ within withinLast
  rw [operation]
  exact .load source allowed (by rw [syncMem, syncMem])

end WordContext
end Riscfree.RV32
