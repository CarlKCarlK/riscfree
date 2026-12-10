import Riscfree.FixedElf
import Riscfree.RV32.Instructions
import Riscfree.RV32.Platform
import Riscfree.RV32.Witness

/-!
The development fixture exercises a linked call, helper return, and cumulative
stack depth. Its Sail trace is checked on a concrete witness. Both frames
reserve space by moving the stack pointer; the fixture makes no data accesses.
-/

namespace InstructionTests.StarterLinkedCall

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree Riscfree.RV32 Riscfree.RV32.Witness

private def base : BitVec 32 := 0x80000000
private def stackTop : BitVec 32 := 0x5000

private def pushFrame : BitVec 32 × instruction :=
  (0xff010113, .ITYPE (0xff0, reg 2, reg 2, .ADDI))
private def popFrame : BitVec 32 × instruction :=
  (0x01010113, .ITYPE (16, reg 2, reg 2, .ADDI))
private def ret : BitVec 32 × instruction := (0x00008067, .JALR (0, reg 1, reg 0))

private def helperCode : Code :=
  [pushFrame, (0x00010513, .ITYPE (0, reg 2, reg 10, .ADDI)), popFrame, ret]

/-- The target of the caller's `jal ra`: the helper's entry, as the Sail trace
uses, or one of the checker regressions in `scripts/StarterLinkedCall.lean`. -/
inductive Call
  | helper
  | helperMiddle
  | ownEntry
  | ownMiddle
  | undeclared

/-- The `jal ra` at byte 8 of `caller`, as `scripts/fixtures/starter-linked-call.rs`
links it for each `Call`. -/
def Call.instruction : Call → BitVec 32 × instruction
  | .helper => (0x010000ef, .JAL (16, reg 1))            -- jal ra, callee
  | .helperMiddle => (0x014000ef, .JAL (20, reg 1))      -- jal ra, callee + 4
  | .ownEntry => (0xff9ff0ef, .JAL (0x1ffff8, reg 1))    -- jal ra, caller (a recursive call)
  | .ownMiddle => (0xffdff0ef, .JAL (0x1ffffc, reg 1))   -- jal ra, caller + 4
  | .undeclared => (0x020000ef, .JAL (32, reg 1))        -- jal ra, other (not a declared callee)

/-- Bytes of linked text: `caller` and `callee`, plus the 4-byte `other` that
only the undeclared-call ELF links. -/
def Call.textBytes : Call → Nat
  | .helper | .helperMiddle | .ownEntry | .ownMiddle => 40
  | .undeclared => 44

private def program (call : Call := .helper) : Program where
  main := [
    pushFrame,
    (0x00008593, .ITYPE (0, reg 1, reg 11, .ADDI)), -- mv a1, ra
    call.instruction,
    (0x00058093, .ITYPE (0, reg 11, reg 1, .ADDI)), -- mv ra, a1
    popFrame,
    ret]
  helpers := [⟨24, helperCode⟩]

def routine (call : Call) : FixedRoutine where
  symbol := "caller"
  image := ⟨base, program call, none, [⟨base.toNat, call.textBytes⟩], []⟩
  helperSymbols := ["callee"]
  statement := .anonymous
  theoremName := .anonymous
  decoding := .anonymous

private def code : Code := (program .helper).main ++ ((program .helper).helpers.flatMap (·.code))
private def callerImage : LinkedImage := ⟨base, (program .helper).main⟩
private def calleeImage : LinkedImage := ⟨base + 24, helperCode⟩

private structure Snapshot where
  pc : BitVec 32 := 0
  ra : BitVec 32 := returnTo
  sp : BitVec 32 := stackTop
  a0 : BitVec 32 := 0
  a1 : BitVec 32 := 0

private instance : RegisterView Snapshot where
  tracked := [1, 2, 10, 11]
  pc state := state.pc
  value state index :=
    match index.val with
    | 1 => state.ra
    | 2 => state.sp
    | 10 => state.a0
    | 11 => state.a1
    | _ => 0
  distinct := by decide
  nonzero := by decide

private def arguments : List Assignment := [⟨Register.x2, stackTop⟩]
private theorem valid : Valid arguments := by simp [Valid, arguments, systemKeys]
private def frame : Machine := machine code [] arguments base

private theorem machineMode : MachineMode frame returnTo := mode code [] valid

private theorem platform : Platform Snapshot code base frame [] returnTo (fun _ => 0) :=
  Platform.ofCodeImage machineMode (image _ _ valid (by decide)) (by simp)

private theorem decodes (state : Machine)
    (privilege : Sail.readReg Register.cur_privilege state = .ok .Machine state)
    (landingPad : get_xLPE .Machine state = .ok false state) :
    ∀ entry ∈ code, ext_decode entry.1 state = .ok entry.2 state := by
  simp only [code, program, helperCode, Call.instruction, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals (show encdec_backwards _ _ = _; decode_word [privilege, landingPad])

private theorem fetchAndDecode (state : Snapshot) (index : Fin code.length)
    (pc : state.pc = BitVec.ofNat 32 (index.val * 4)) :
    fetch () (sync base frame state) = .ok (.F_Base code[index.val].1) (sync base frame state) ∧
    ext_decode code[index.val].1 (sync base frame state) =
      .ok code[index.val].2 (sync base frame state) :=
  platform.fetchAndDecode (fun state entry member =>
    decodes _ (platform.privilegeAt state) (platform.landingPadAt state) entry member)
    (fun entry member => List.all_eq_true.mp (show (code.all fun word =>
      !isRVC (word.1.extractLsb' 0 16)) = true by decide) entry member |> fun uncompressed => by
        simpa using uncompressed)
    state index pc

private abbrev stateAt (state : Snapshot) : Machine := sync base frame state
private def noData : AccessPolicy := ⟨fun _ _ => False, fun _ _ => False⟩
private abbrev Trace :=
  LinkedTrace ((program .helper).images base) (StackRange.below stackTop 32) noData returnTo

private theorem within (state : Snapshot) (low : 0x4fe0 ≤ state.sp.toNat)
    (high : state.sp.toNat ≤ stackTop.toNat) :
    (StackRange.below stackTop 32).spWithin (stateAt state) :=
  ⟨state.sp, readReg_succ.mp (syncRead (base := base) (frame := frame) state
    (index := 2) (by decide) : Sail.readReg Register.x2 (stateAt state) = .ok state.sp (stateAt state)),
    low, high⟩

private theorem traceStep {state next : Snapshot} {count : Nat} {final : Machine} (image : LinkedImage)
    (member : image ∈ (program .helper).images base) (index : Fin image.code.length)
    (flatIndex : Fin code.length) (pc : state.pc = BitVec.ofNat 32 (flatIndex.val * 4))
    (located : base + state.pc = image.address index)
    (fresh : image.address index ≠ returnTo)
    (same : code[flatIndex.val] = image.code[index.val])
    (pureWord : NoMemoryAccess image.code[index.val].2 = true)
    (stack : (StackRange.below stackTop 32).spWithin (stateAt state))
    (rest : Trace count (stateAt next) final)
    (retired :
      fetch () (stateAt state) = .ok (.F_Base code[flatIndex.val].1) (stateAt state) →
      ext_decode code[flatIndex.val].1 (stateAt state) = .ok code[flatIndex.val].2 (stateAt state) →
      step (stateAt state) = some (stateAt next)) :
    Trace (count + 1) (stateAt state) final := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode state flatIndex pc
  refine .next (nextState := stateAt next) image member index ?_ fresh stack ?_ ?_ ?_
    (retired fetched decoded) (.pure pureWord ?_) rest
  · have pcRead := syncReadPC (base := base) (frame := frame) state
    change Sail.readReg Register.PC (stateAt state) = .ok (base + state.pc) (stateAt state) at pcRead
    rw [located] at pcRead
    exact readReg_succ.mp pcRead
  · exact machineMode.toMachineState.atSync base state
  · simpa only [same] using fetched
  · simpa only [same] using decoded
  · rw [syncMem, syncMem]

private theorem returns {state next : Snapshot} (word : BitVec 32)
    (fetched : fetch () (stateAt state) = .ok (.F_Base word) (stateAt state))
    (decoded : ext_decode word (stateAt state) = .ok (.JALR (0, reg 1, reg 0)) (stateAt state))
    (aligned : BitVec.ofBool state.ra[1] = 0#1)
    (target : base + next.pc = 0xfffffffe#32 &&& state.ra)
    (jumps : Jumps state next next.pc) :
    step (stateAt state) = some (stateAt next) := by
  obtain ⟨_, misa⟩ := platform.misaAt state
  obtain ⟨_, config⟩ := platform.mseccfgAt state
  refine Step.jalr (sourceValue := state.ra) fetched decoded (syncRead state (index := 1) (by decide))
    misa (platform.privilegeAt state) config ?_ ?_ jumps
  · simpa using aligned
  · simpa using target

-- The helper returns the deepest SP (0x4fe0). Both frames are released by
-- the final state, and Trace checks the bound at every retired instruction.
theorem trace :
    Trace 10 (stateAt {}) (stateAt { pc := returnTo - base, a0 := 0x4fe0, a1 := returnTo }) := by
  have callerMember : callerImage ∈ (program .helper).images base := List.Mem.head _
  have calleeMember : calleeImage ∈ (program .helper).images base := List.Mem.tail _ (List.Mem.head _)
  refine traceStep callerImage callerMember ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide)) (next := { pc := 4, sp := 0x4ff0 }) ?_ ?_
  refine traceStep callerImage callerMember ⟨1, by decide⟩ ⟨1, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide)) (next := { pc := 8, sp := 0x4ff0, a1 := returnTo }) ?_ ?_
  refine traceStep callerImage callerMember ⟨2, by decide⟩ ⟨2, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := 24, ra := base + 12, sp := 0x4ff0, a1 := returnTo }) ?_ ?_
  refine traceStep calleeImage calleeMember ⟨0, by decide⟩ ⟨6, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := 28, ra := base + 12, sp := 0x4fe0, a1 := returnTo }) ?_ ?_
  refine traceStep calleeImage calleeMember ⟨1, by decide⟩ ⟨7, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := 32, ra := base + 12, sp := 0x4fe0, a0 := 0x4fe0, a1 := returnTo }) ?_ ?_
  refine traceStep calleeImage calleeMember ⟨2, by decide⟩ ⟨8, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := 36, ra := base + 12, sp := 0x4ff0, a0 := 0x4fe0, a1 := returnTo }) ?_ ?_
  refine traceStep calleeImage calleeMember ⟨3, by decide⟩ ⟨9, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := 12, ra := base + 12, sp := 0x4ff0, a0 := 0x4fe0, a1 := returnTo }) ?_ ?_
  refine traceStep callerImage callerMember ⟨3, by decide⟩ ⟨3, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := 16, sp := 0x4ff0, a0 := 0x4fe0, a1 := returnTo }) ?_ ?_
  refine traceStep callerImage callerMember ⟨4, by decide⟩ ⟨4, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide)) (next := { pc := 20, a0 := 0x4fe0, a1 := returnTo }) ?_ ?_
  refine traceStep callerImage callerMember ⟨5, by decide⟩ ⟨5, by decide⟩ rfl rfl (by decide) rfl rfl
    (within _ (by decide) (by decide))
    (next := { pc := returnTo - base, a0 := 0x4fe0, a1 := returnTo })
    (.done _ (within _ (by decide) (by decide))) ?_
  all_goals
    intro fetched decoded
    dsimp only [code, program, helperCode, Call.instruction, pushFrame, popFrame, ret] at decoded
    first
    | exact Step.addi fetched decoded (syncRead _ (by decide)) (by decide) (by unfold Writes; decide)
    | exact returns _ fetched decoded (by decide) (by decide) (by unfold Jumps; decide)
    | obtain ⟨_, misa⟩ := platform.misaAt _
      exact Step.jalLink fetched decoded misa (by decide) (by decide) (by decide) (by decide)

end InstructionTests.StarterLinkedCall
