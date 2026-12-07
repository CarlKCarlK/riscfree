import Riscfree.RV32.ABI
import Riscfree.RV32.PlatformBranches

/-! Snapshot-based word loads and stores with separate access permissions. -/

namespace Riscfree.RV32

open LeanRV32D LeanRV32D.Functions RV32IM

def WordPermission (frame : Machine) (address : BitVec 32) (write : Bool) : Prop :=
  ∃ regions region,
    frame.regs.get? Register.pma_regions = some regions ∧
    matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
    (if write then region.attributes.writable else region.attributes.readable) = true ∧
    address.toNat % 4 = 0

structure WordContext (image : LinkedImage) (policy : AccessPolicy) (stop : BitVec 32)
    (frame : Machine) : Prop where
  mode : MachineMode frame stop
  multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1
  loaded : image.loaded frame
  decodeWords : TableDecodes image.code
  uncompressed : ∀ entry ∈ image.code, isRVC (entry.1.extractLsb' 0 16) = false
  stopOutside : ∀ index, image.address index ≠ stop
  readable : ∀ address : BitVec 32, policy.read address.toNat 4 → WordPermission frame address false
  writable : ∀ address : BitVec 32, policy.write address.toNat 4 → WordPermission frame address true
  immutable : ∀ address, policy.write address 4 → ∀ byte,
    image.base.toNat ≤ byte → byte < image.base.toNat + 4 * image.code.length →
    byte < address ∨ address + 4 ≤ byte

namespace WordContext

variable {image : LinkedImage} {policy : AccessPolicy} {stop : BitVec 32} {frame : Machine}
variable (context : WordContext image policy stop frame)
include context

theorem afterStore {address : Nat} (value : BitVec 32) (allowed : policy.write address 4) :
    WordContext image policy stop (setWord frame address value) where
  mode := context.mode.withMemory _
  multiply := by
    obtain ⟨misa, stored, ext⟩ := context.multiply
    have register : frame.regs.get? Register.misa = some misa := readReg_succ.mp stored
    exact ⟨misa, readReg_succ.mpr register, ext⟩
  loaded := context.loaded.withMemory _ fun byte low high =>
    storeWordOutside _ _ _ _ (context.immutable address allowed byte low high)
  decodeWords := context.decodeWords
  uncompressed := context.uncompressed
  stopOutside := context.stopOutside
  readable := context.readable
  writable := context.writable
  immutable := context.immutable

variable {S : Type} [RegisterView S]

def platform : Platform S image.code image.base frame [] stop (fun _ => 0) :=
  Platform.ofCodeImage context.mode context.loaded (by simp)

theorem fetched (state : S) (index : Fin image.code.length)
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4)) :
    fetch () (sync image.base frame state) = .ok (.F_Base image.code[index.val].1) (sync image.base frame state) ∧
    ext_decode image.code[index.val].1 (sync image.base frame state) =
      .ok image.code[index.val].2 (sync image.base frame state) := by
  obtain ⟨misa, read, m⟩ := context.multiply
  refine context.platform.fetchAndDecode (fun snapshot => ?_) context.uncompressed state index atPC
  exact context.decodeWords _ (context.platform.privilegeAt snapshot) (context.platform.landingPadAt snapshot)
    (Platform.systemRead snapshot (by decide) (by decide) (by decide) read) m

theorem one {range : StackRange} {state : S} {final : Machine} (index : Fin image.code.length)
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (stepped : step (sync image.base frame state) = some final)
    (access : StepAccess policy image.code[index.val].2 (sync image.base frame state) final)
    (within : range.spWithin (sync image.base frame state)) (withinLast : range.spWithin final) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) final := by
  obtain ⟨fetch, decode⟩ := context.fetched state index atPC
  have pc := readReg_succ.mp (syncReadPC (base := image.base) (frame := frame) state)
  rw [atPC] at pc
  exact .next image (by simp) index pc (context.stopOutside index) within
    (context.mode.toMachineState.atSync image.base state) fetch decode stepped access (.done _ withinLast)

theorem pureOne {range : StackRange} {state next : S} (index : Fin image.code.length)
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (stepped : step (sync image.base frame state) = some (sync image.base frame next))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next))
    (ordinary : NoMemoryAccess image.code[index.val].2 = true := by decide) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) :=
  context.one index atPC stepped (.pure ordinary (by rw [syncMem, syncMem])) within withinLast

theorem lw {range : StackRange} {state next : S} {pointer value : BitVec 32}
    {imm : BitVec 12} {src dst : regidx} (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .LOAD (imm, src, dst, false, 4))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (source : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok pointer (sync image.base frame state))
    (allowed : policy.read (pointer + imm.signExtend 32).toNat 4)
    (initialized : WordAt frame.mem (pointer + imm.signExtend 32).toNat value)
    (dest : regidx_to_fin dst ∈ tracked S) (writes : Writes state next (regidx_to_fin dst) value)
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨regions, region, read, matched, readable, aligned⟩ := context.readable _ allowed
  have retired := Step.lw fetched decoded source
    (context.mode.toMachineState.loadWord state _ _ _ _ regions region
      (readReg_succ.mpr read) matched readable aligned initialized) dest writes
  refine context.one index atPC retired ?_ within withinLast
  rw [operation]
  exact .load source allowed (by rw [syncMem, syncMem])

theorem sw {range : StackRange} {state next : S} {pointer value : BitVec 32}
    {imm : BitVec 12} {address src : regidx} (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .STORE (imm, src, address, 4))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (addressRead : read_xreg (regidx_to_fin address) (sync image.base frame state) =
      .ok pointer (sync image.base frame state))
    (sourceRead : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok value (sync image.base frame state))
    (allowed : policy.write (pointer + imm.signExtend 32).toNat 4)
    (jumps : Jumps state next (RegisterView.pc state + 4#32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base (setWord frame (pointer + imm.signExtend 32).toNat value) next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state)
      (sync image.base (setWord frame (pointer + imm.signExtend 32).toNat value) next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨regions, region, read, matched, writable, aligned⟩ := context.writable _ allowed
  have retired := Step.sw fetched decoded addressRead sourceRead
    (context.mode.toMachineState.storeWord state _ _ _ regions region
      (readReg_succ.mpr read) matched writable aligned) jumps
  refine context.one index atPC retired ?_ within withinLast
  rw [operation]
  refine .store addressRead allowed fun byte outside => ?_
  rw [syncMem, syncMem]
  exact storeWordOutside _ _ _ _ outside


theorem addi {range : StackRange} {state next : S} {value : BitVec 32}
    {imm : BitVec 12} {src dst : regidx} (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .ITYPE (imm, src, dst, .ADDI))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (sourceRead : read_xreg (regidx_to_fin src) (sync image.base frame state) =
      .ok value (sync image.base frame state))
    (dest : regidx_to_fin dst ∈ tracked S)
    (writes : Writes state next (regidx_to_fin dst) (value + imm.signExtend 32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  exact context.pureOne index atPC (Step.addi fetched decoded sourceRead dest writes) within withinLast
    (by rw [operation]; rfl)

theorem jump {range : StackRange} {state next : S} {imm : BitVec 21}
    (index : Fin image.code.length) (operation : image.code[index.val].2 = .JAL (imm, .Regidx 0))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (aligned : (RegisterView.pc state + imm.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (RegisterView.pc state + imm.signExtend 32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨_, misaRead⟩ := context.platform.misaAt state
  have targetAligned : (image.base + RegisterView.pc state + imm.signExtend 32) % 4 = 0 := by
    have baseAligned := context.loaded.aligned
    rw [BitVec.add_assoc]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_add]
    change ((image.base.toNat + (RegisterView.pc state + imm.signExtend 32).toNat) %
      4294967296) % 4 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    omega
  exact context.pureOne index atPC (Step.jal fetched decoded misaRead targetAligned jumps) within withinLast
    (by rw [operation]; rfl)

theorem beq {range : StackRange} {state next : S} {left right : regidx}
    {offset : BitVec 13} {leftValue rightValue : BitVec 32}
    (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .BTYPE (offset, right, left, .BEQ))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (leftRead : read_xreg (regidx_to_fin left) (sync image.base frame state) =
      .ok leftValue (sync image.base frame state))
    (rightRead : read_xreg (regidx_to_fin right) (sync image.base frame state) =
      .ok rightValue (sync image.base frame state))
    (aligned : (RegisterView.pc state + offset.signExtend 32).toNat % 4 = 0)
    (jumps : Jumps state next (if leftValue = rightValue then
      RegisterView.pc state + offset.signExtend 32 else RegisterView.pc state + 4#32))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  exact context.pureOne index atPC (context.platform.beq fetched decoded leftRead rightRead (fun _ => aligned)
    jumps) within withinLast (by rw [operation]; rfl)

theorem ret {range : StackRange} {state next : S}
    (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .JALR (0, .Regidx 1, .Regidx 0))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (untracked : (1 : Fin 32) ∉ tracked S)
    (jumps : Jumps state next (stop - image.base))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  exact context.pureOne index atPC (context.platform.ret fetched decoded untracked jumps) within withinLast
    (by rw [operation]; rfl)

/-- Return (`ret`) when `x1` (`ra`) is tracked in `S` (or otherwise supplied
directly via `raRead`), avoiding the need for a separate `1 ∉ tracked S` view
after restoring `ra` in a non-leaf caller's epilogue. -/
theorem retTracked {range : StackRange} {state next : S}
    (index : Fin image.code.length)
    (operation : image.code[index.val].2 = .JALR (0, .Regidx 1, .Regidx 0))
    (atPC : RegisterView.pc state = BitVec.ofNat 32 (index.val * 4))
    (raRead : read_xreg 1 (sync image.base frame state) =
      .ok stop (sync image.base frame state))
    (jumps : Jumps state next (stop - image.base))
    (within : range.spWithin (sync image.base frame state))
    (withinLast : range.spWithin (sync image.base frame next)) :
    LinkedTrace [image] range policy stop 1 (sync image.base frame state) (sync image.base frame next) := by
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨_, misaRead⟩ := context.platform.misaAt state
  obtain ⟨_, configRead⟩ := context.platform.mseccfgAt state
  have stepped : step (sync image.base frame state) = some (sync image.base frame next) := by
    refine Step.jalr (imm := 0#12) (sourceValue := stop) fetched decoded raRead misaRead
      (context.platform.privilegeAt state) configRead ?_ ?_ jumps
    · simp [context.mode.returnNext, BitVec.ofBool]
    · rw [BitVec.add_comm image.base, BitVec.sub_add_cancel]
      have mask : stop &&& 0xfffffffe#32 = stop := context.mode.returnLow
      rw [show (0#12).signExtend 32 = 0#32 from rfl, BitVec.add_zero, BitVec.and_comm, mask]
  exact context.pureOne index atPC stepped within withinLast (by rw [operation]; rfl)

/-- Rebuild a caller's `WordContext` after a nested call whose `RegisterFrame`
and `MemoryFrame` hold from `entered` (matching `frame` on memory and CSRs) to
`last`, with `x1` patched via `withRa` so `MachineMode` holds on the base
machine. When `1 ∈ tracked S`, `syncWithRa` hides the `withRa` patch. -/
theorem afterCall {childPolicy : AccessPolicy} {entered last : Machine}
    (enteredCsrs : ∀ key, (∀ index : Fin 32, reg_of_fin index ≠ key) →
      key ≠ Register.PC → key ≠ Register.nextPC →
      entered.regs.get? key = frame.regs.get? key)
    (enteredMem : entered.mem = frame.mem)
    (regs : RegisterFrame entered last)
    (mem : MemoryFrame childPolicy entered last)
    (allowed : childPolicy.refines policy)
    (immutableAll : ∀ address width, policy.write address width →
      ∀ byte, image.base.toNat ≤ byte → byte < image.base.toNat + 4 * image.code.length →
        byte < address ∨ address + width ≤ byte) :
    WordContext image policy stop (withRa last stop) where
  mode := MachineMode.ofWithRa
    ((context.mode.toMachineState.transfer enteredCsrs).ofRegisterFrame regs)
    context.mode.returnLow context.mode.returnNext
  multiply := by
    obtain ⟨misa, read, ext⟩ := context.multiply
    have stored := readReg_succ.mp read
    have atEnt := (enteredCsrs Register.misa (by decide) (by decide) (by decide)).trans stored
    have kept : (withRa last stop).regs.get? Register.misa = some misa :=
      (withRaGetOther last stop (by decide)).trans ((regs Register.misa (by decide)).trans atEnt)
    exact ⟨misa, readReg_succ.mpr kept, ext⟩
  loaded := by
    have atEnt : image.loaded entered :=
      context.loaded.transfer (enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)) enteredMem
    have after := atEnt.afterCall regs mem fun address width write =>
      immutableAll address width (allowed.2 address width write)
    exact after.transfer (withRaGetOther last stop (by decide)) rfl
  decodeWords := context.decodeWords
  uncompressed := context.uncompressed
  stopOutside := context.stopOutside
  readable := fun address read => by
    obtain ⟨regions, region, pma, matched, perm, aligned⟩ := context.readable address read
    have atEnt := (enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)).trans pma
    have kept := (withRaGetOther last stop (by decide)).trans
      ((regs Register.pma_regions (by decide)).trans atEnt)
    exact ⟨regions, region, kept, matched, perm, aligned⟩
  writable := fun address write => by
    obtain ⟨regions, region, pma, matched, perm, aligned⟩ := context.writable address write
    have atEnt := (enteredCsrs Register.pma_regions (by decide) (by decide) (by decide)).trans pma
    have kept := (withRaGetOther last stop (by decide)).trans
      ((regs Register.pma_regions (by decide)).trans atEnt)
    exact ⟨regions, region, kept, matched, perm, aligned⟩
  immutable := context.immutable

end WordContext
end Riscfree.RV32
