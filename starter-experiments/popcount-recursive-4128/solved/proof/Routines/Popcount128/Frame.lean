import Routines.Popcount128.Code
import Routines.Popcount128.Spec
import Riscfree.RV32.Symbolic
import Riscfree.RV32.LinkedCalls
import Mathlib.Tactic.IntervalCases

namespace Routines.Popcount128.Proof

/-! ## Bit-level facts -/

theorem appendBit (w0 w1 w2 w3 : BitVec 32) (j : Nat) :
    (w3 ++ w2 ++ w1 ++ w0).getLsbD j =
      if j < 32 then w0.getLsbD j else if j < 64 then w1.getLsbD (j - 32)
      else if j < 96 then w2.getLsbD (j - 64) else w3.getLsbD (j - 96) := by
  rw [BitVec.getLsbD_append]
  by_cases a : j < 32
  · rw [if_pos a, if_pos a]
  rw [if_neg a, if_neg a, BitVec.getLsbD_append]
  by_cases b : j < 64
  · rw [if_pos (by omega), if_pos b]
  rw [if_neg (by omega), if_neg b, BitVec.getLsbD_append]
  by_cases c : j < 96
  · rw [if_pos (by omega), if_pos c, show j - 32 - 32 = j - 64 by omega]
  rw [if_neg (by omega), if_neg c, show j - 32 - 32 - 32 = j - 96 by omega]

theorem zeroWords (w0 w1 w2 w3 : BitVec 32) :
    ((w0 ||| w2) ||| (w1 ||| w3)) = 0#32 ↔ (w3 ++ w2 ++ w1 ++ w0) = 0#128 := by
  simp only [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    rfl
  · intro zero
    have bit : ∀ j, (w3 ++ w2 ++ w1 ++ w0).getLsbD j = false := by
      intro j
      rw [zero]
      simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ext j hj <;> rw [← BitVec.getLsbD_eq_getElem, BitVec.getElem_zero]
    · have := bit j
      rwa [appendBit, if_pos hj] at this
    · have := bit (j + 64)
      rwa [appendBit, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel] at this
    · have := bit (j + 32)
      rwa [appendBit, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel] at this
    · have := bit (j + 96)
      rwa [appendBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at this


theorem cpopNatRecShift (x : BitVec w) (n : Nat) :
    x.cpopNatRec (n + 1) 0 = (x.getLsbD 0).toNat + (x >>> 1).cpopNatRec n 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, BitVec.cpopNatRec_succ (n := n),
      BitVec.cpopNatRec_eq (x := x >>> 1) (acc := 0 + _)]
    simp only [BitVec.getLsbD_ushiftRight]
    rw [Nat.add_comm 1 n]
    omega

/-- The population count is the low bit plus the count of the rest. -/
theorem cpopShift (x : BitVec 128) :
    x.cpop.toNat = (x.getLsbD 0).toNat + (x >>> 1).cpop.toNat := by
  have step := cpopNatRecShift x 127
  rw [BitVec.toNat_cpop, BitVec.toNat_cpop, step, BitVec.cpopNatRec_succ (n := 127),
    BitVec.cpopNatRec_eq (acc := 0 + _)]
  simp

set_option maxHeartbeats 4000000 in
theorem shiftWords (w0 w1 w2 w3 : BitVec 32) :
    ((w3 >>> 1) ++ ((w2 >>> 1) ||| (w3 <<< 31)) ++ ((w1 >>> 1) ||| (w2 <<< 31)) ++
      ((w0 >>> 1) ||| (w1 <<< 31)) : BitVec 128) = (w3 ++ w2 ++ w1 ++ w0 : BitVec 128) >>> 1 := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem shiftRightOne (word : BitVec 32) : word >>> ((1 : BitVec 6) % 32) = word >>> 1 := by
  simp

theorem shiftLeftLast (word : BitVec 32) : word <<< ((31 : BitVec 6) % 32) = word <<< 31 := by
  simp

theorem lowBit (word : BitVec 32) :
    (word &&& BitVec.signExtend 32 (1 : BitVec 12)).toNat = word.toNat % 2 := by
  rw [show BitVec.signExtend 32 (1 : BitVec 12) = 1#32 by simp, BitVec.toNat_and]
  simp [Nat.and_one_is_mod]

theorem lowBitZero (word : BitVec 32) : (word.getLsbD 0).toNat = word.toNat % 2 := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
  have := Nat.mod_lt word.toNat (show 2 > 0 by decide)
  interval_cases h : word.toNat % 2 <;> simp

/-- The value `popcount128` returns after its recursive call. -/
theorem resultByte (count : Nat) (small : count ≤ 128) (word : BitVec 32) :
    (((BitVec.ofNat 32 count).setWidth 8).setWidth 32 +
        (word &&& BitVec.signExtend 32 (1 : BitVec 12))) &&&
      BitVec.signExtend 32 (255 : BitVec 12) = BitVec.ofNat 32 (count + word.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.signExtend 32 (255 : BitVec 12) = 255#32 by simp, BitVec.toNat_and,
    BitVec.toNat_add, lowBit]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : word.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [show (255 : Nat) % 2 ^ 32 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]
  omega



end Routines.Popcount128.Proof

namespace Routines.Popcount128.Proof

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

def text : LinkedImage := ⟨entryAddress, instructions⟩

def framePolicy (stack : StackRange) (input : BitVec 32) : AccessPolicy :=
  ⟨fun address width => (width = 4 ∧ address % 4 = 0 ∧
      (stack.contains address 4 ∨ ∃ k < 4, address = input.toNat + 4 * k)) ∨
      (width = 1 ∧ stack.contains address 1),
    fun address width => ((width = 4 ∧ address % 4 = 0) ∨ width = 1) ∧ stack.contains address width⟩

variable {stack : StackRange} {input resume : BitVec 32}

theorem within {frame : Machine} {state : Snapshot} {sp : BitVec 32} (value : state.value 2 = sp)
    (low : stack.low ≤ sp.toNat) (high : sp.toNat ≤ stack.high) :
    stack.spWithin (sync text.base frame state) :=
  Symbolic.spWithinSync (value ▸ low) (value ▸ high)

/-- What remains of a call from `start`: a trace to a state over `frame`'s
registers with some memory, satisfying `post`. -/
def Reach (stack : StackRange) (input resume : BitVec 32) (frame : Machine)
    (post : ByteMemory → Snapshot → Prop) (start : Machine) : Prop :=
  ∃ count memory final, 0 < count ∧
    LinkedTrace [text] stack (framePolicy stack input) resume count start
      (sync text.base { frame with mem := memory } final) ∧ post memory final

theorem Reach.step {frame : Machine} {post} {start middle : Machine}
    (edge : LinkedTrace [text] stack (framePolicy stack input) resume 1 start middle)
    (rest : Reach stack input resume frame post middle) :
    Reach stack input resume frame post start := by
  obtain ⟨count, memory, final, _, trace, holds⟩ := rest
  exact ⟨1 + count, memory, final, by omega, edge.append trace, holds⟩

theorem Reach.last {frame : Machine} {post : ByteMemory → Snapshot → Prop} {start : Machine}
    {memory : ByteMemory} {final : Snapshot}
    (edge : LinkedTrace [text] stack (framePolicy stack input) resume 1 start
      (sync text.base { frame with mem := memory } final))
    (holds : post memory final) :
    Reach stack input resume frame post start :=
  ⟨1, memory, final, by decide, edge, holds⟩

/-- Replace an accumulated snapshot by a fresh register file that agrees with it. -/
theorem Reach.rename {frame current : Machine} {post} {state : Snapshot} (pc : BitVec 32)
    (atPC : state.pc = pc)
    (rest : ∀ registers : Fin 32 → BitVec 32, (∀ index, registers index = state.value index) →
      Reach stack input resume frame post (sync text.base current (⟨pc, registers⟩ : Snapshot))) :
    Reach stack input resume frame post (sync text.base current state) := by
  obtain ⟨statePC, registers⟩ := state
  subst atPC
  exact rest registers fun _ => rfl

/-- Run a separately proved part of the call, then continue from where it stops. -/
theorem Reach.bind {frame inner : Machine} {post innerPost} {start : Machine}
    (call : Reach stack input resume inner innerPost start)
    (rest : ∀ memory final, innerPost memory final →
      Reach stack input resume frame post (sync text.base { inner with mem := memory } final)) :
    Reach stack input resume frame post start := by
  obtain ⟨count, memory, final, positive, trace, holds⟩ := call
  obtain ⟨more, memory', final', _, trace', holds'⟩ := rest memory final holds
  exact ⟨count + more, memory', final', by omega, trace.append trace', holds'⟩

section Edges

variable {policy : AccessPolicy} {frame : Machine} (context : WordContext text policy resume frame)
include context

theorem loadEdge {state : Snapshot} (index : Fin text.code.length) {imm : BitVec 12} {src dst : regidx}
    (operation : text.code[index.val].2 = .LOAD (imm, src, dst, false, 4))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    {pointer : BitVec 32} (pointerValue : state.value (regidx_to_fin src) = pointer)
    (source : regidx_to_fin src ∈ tracked Snapshot) (dest : regidx_to_fin dst ∈ tracked Snapshot)
    {address : Nat} (effective : (pointer + imm.signExtend 32).toNat = address)
    (allowed : policy.read address 4) {loaded : BitVec 32} (initialized : WordAt frame.mem address loaded)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base frame
      (state.write (state.pc + 4) (regidx_to_fin dst) loaded))) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base frame (state.write (state.pc + 4) (regidx_to_fin dst) loaded)) := by
  subst pointerValue effective
  exact context.lw index operation atPC (syncRead state source) allowed initialized dest
    (Symbolic.writesNext _ _) within withinLast

theorem storeEdge {state : Snapshot} (index : Fin text.code.length) {imm : BitVec 12} {src dst : regidx}
    (operation : text.code[index.val].2 = .STORE (imm, src, dst, 4))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    {pointer : BitVec 32} (pointerValue : state.value (regidx_to_fin dst) = pointer)
    {stored : BitVec 32} (storedValue : state.value (regidx_to_fin src) = stored)
    (base : regidx_to_fin dst ∈ tracked Snapshot) (source : regidx_to_fin src ∈ tracked Snapshot)
    {address : Nat} (effective : (pointer + imm.signExtend 32).toNat = address)
    (allowed : policy.write address 4)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base (setWord frame address stored)
      { state with pc := state.pc + 4 })) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base (setWord frame address stored) { state with pc := state.pc + 4 }) := by
  subst pointerValue effective storedValue
  exact context.sw index operation atPC (syncRead state base) (syncRead state source) allowed
    (Symbolic.nextPC _) within withinLast

theorem branchEdge {state : Snapshot} (index : Fin text.code.length) {offset : BitVec 13} {src : regidx}
    (operation : text.code[index.val].2 = .BTYPE (offset, reg 0, src, .BEQ))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    (source : regidx_to_fin src ∈ tracked Snapshot)
    {tested : BitVec 32} (testedValue : state.value (regidx_to_fin src) = tested)
    {target : BitVec 32}
    (choose : (if tested = 0#32 then BitVec.ofNat 32 (index.val * 4) + offset.signExtend 32
      else BitVec.ofNat 32 (index.val * 4) + 4#32) = target)
    (aligned : (BitVec.ofNat 32 (index.val * 4) + offset.signExtend 32).toNat % 4 = 0)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base frame { state with pc := target })) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base frame { state with pc := target }) := by
  subst testedValue
  rw [← atPC] at choose aligned
  exact context.beq index operation atPC (syncRead state source) rfl aligned
    (Concrete.jumps choose) within withinLast

theorem returnEdge {state : Snapshot} (index : Fin text.code.length)
    (operation : text.code[index.val].2 = .JALR (0, reg 1, reg 0))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    {link : BitVec 32} (linkValue : state.value 1 = link) (aligned : link.toNat % 4 = 0)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base frame { state with pc := link - text.base })) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base frame { state with pc := link - text.base }) := by
  subst linkValue
  obtain ⟨fetched, decoded⟩ := context.fetched state index atPC
  rw [operation] at decoded
  obtain ⟨_, misaRead⟩ := context.platform.misaAt (S := Snapshot) state
  obtain ⟨_, configRead⟩ := context.platform.mseccfgAt (S := Snapshot) state
  have plain : state.value 1 + (0#12).signExtend 32 = state.value 1 := by simp
  have bits := alignedBits (state.value 1) aligned
  have stepped := Step.jalr (target := state.value 1 - text.base) fetched decoded
    (syncRead state (index := 1) (by decide)) misaRead (context.platform.privilegeAt state) configRead
    (by show BitVec.ofBool (state.value 1 + BitVec.signExtend 32 0#12)[1] = 0#1
        rw [plain, bits.2]; rfl)
    (by show text.base + (state.value 1 - text.base) =
          0xfffffffe#32 &&& (state.value 1 + BitVec.signExtend 32 0#12)
        rw [plain, BitVec.add_comm, BitVec.sub_add_cancel, maskEven _ bits.1]) (Concrete.jumps rfl)
  exact context.pureOne index atPC stepped within withinLast (by rw [operation]; rfl)

theorem byteStoreEdge {state : Snapshot} (index : Fin text.code.length) {imm : BitVec 12}
    {src dst : regidx} (operation : text.code[index.val].2 = .STORE (imm, src, dst, 1))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    {pointer : BitVec 32} (pointerValue : state.value (regidx_to_fin dst) = pointer)
    {stored : BitVec 32} (storedValue : state.value (regidx_to_fin src) = stored)
    (base : regidx_to_fin dst ∈ tracked Snapshot) (source : regidx_to_fin src ∈ tracked Snapshot)
    {address : Nat} (effective : (pointer + imm.signExtend 32).toNat = address)
    (allowed : policy.write address 1)
    (permission : BytePermission frame (pointer + imm.signExtend 32) true)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base (setByte frame address (stored.setWidth 8))
      { state with pc := state.pc + 4 })) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base (setByte frame address (stored.setWidth 8)) { state with pc := state.pc + 4 }) := by
  subst pointerValue effective storedValue
  exact context.sb index operation atPC (syncRead state base) (syncRead state source) allowed
    permission (Symbolic.nextPC _) within withinLast

theorem byteLoadEdge {state : Snapshot} (index : Fin text.code.length) {imm : BitVec 12}
    {src dst : regidx} (operation : text.code[index.val].2 = .LOAD (imm, src, dst, true, 1))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    {pointer : BitVec 32} (pointerValue : state.value (regidx_to_fin src) = pointer)
    (source : regidx_to_fin src ∈ tracked Snapshot) (dest : regidx_to_fin dst ∈ tracked Snapshot)
    {address : Nat} (effective : (pointer + imm.signExtend 32).toNat = address)
    (allowed : policy.read address 1)
    (permission : BytePermission frame (pointer + imm.signExtend 32) false)
    {loaded : BitVec 8} (initialized : frame.mem[address]? = some loaded)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base frame
      (state.write (state.pc + 4) (regidx_to_fin dst) (loaded.setWidth 32)))) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base frame (state.write (state.pc + 4) (regidx_to_fin dst) (loaded.setWidth 32))) := by
  subst pointerValue
  rw [← effective] at allowed initialized
  exact context.lbu index operation atPC (syncRead state source) allowed permission initialized dest
    (Symbolic.writesNext _ _) within withinLast

theorem callEdge {state : Snapshot} (index : Fin text.code.length) {imm : BitVec 12}
    (operation : text.code[index.val].2 = .JALR (imm, reg 1, reg 1))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4))
    {link : BitVec 32} (linkValue : state.value 1 = link)
    (halfword : BitVec.ofBool (link + imm.signExtend 32)[1] = 0#1)
    (destination : text.base + 0#32 = 0xfffffffe#32 &&& (link + imm.signExtend 32))
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base frame
      (state.write 0#32 1 (text.base + state.pc + 4#32)))) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base frame (state.write 0#32 1 (text.base + state.pc + 4#32))) := by
  subst linkValue
  exact context.jalrLink index operation atPC (syncRead state (index := 1) (by decide)) halfword
    destination (by decide) rfl (fun _ _ => rfl) within withinLast

theorem jumpEdge {state : Snapshot} (index : Fin text.code.length) {imm : BitVec 21}
    (operation : text.code[index.val].2 = .JAL (imm, .Regidx 0))
    (atPC : state.pc = BitVec.ofNat 32 (index.val * 4)) {target : BitVec 32}
    (lands : BitVec.ofNat 32 (index.val * 4) + imm.signExtend 32 = target)
    (aligned : (BitVec.ofNat 32 (index.val * 4) + imm.signExtend 32).toNat % 4 = 0)
    (within : stack.spWithin (sync text.base frame state))
    (withinLast : stack.spWithin (sync text.base frame { state with pc := target })) :
    LinkedTrace [text] stack policy resume 1 (sync text.base frame state)
      (sync text.base frame { state with pc := target }) := by
  rw [← atPC] at lands aligned
  exact context.jump index operation atPC aligned (Concrete.jumps lands) within withinLast

end Edges
/-! ## Address arithmetic -/

theorem frameLow {sp : BitVec 32} (fits : 32 ≤ sp.toNat) :
    (sp + BitVec.signExtend 32 (4064#12)).toNat = sp.toNat - 32 := by
  rw [show BitVec.signExtend 32 (4064#12) = 0xffffffe0#32 by simp, BitVec.toNat_add]
  have := sp.isLt
  have : (0xffffffe0#32).toNat = 4294967264 := rfl
  omega

theorem offsetSlot {pointer : BitVec 32} {start : Nat} (base : pointer.toNat = start)
    (imm : BitVec 12) (k : Nat) (immediate : imm.signExtend 32 = BitVec.ofNat 32 k)
    (fits : start + k < 2 ^ 32) :
    (pointer + imm.signExtend 32).toNat = start + k := by
  rw [immediate, BitVec.toNat_add, BitVec.toNat_ofNat, base]
  have : k < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt this]
  exact Nat.mod_eq_of_lt fits

theorem frameSlot {sp : BitVec 32} (fits : 32 ≤ sp.toNat) (imm : BitVec 12) (k : Nat)
    (immediate : imm.signExtend 32 = BitVec.ofNat 32 k) (small : k < 32) :
    (sp + BitVec.signExtend 32 (4064#12) + imm.signExtend 32).toNat = sp.toNat - 32 + k :=
  offsetSlot (frameLow fits) imm k immediate (by have := sp.isLt; omega)

theorem inputSlot {pointer : BitVec 32} (fits : pointer.toNat + 16 ≤ 2 ^ 32) (imm : BitVec 12)
    (k : Nat) (immediate : imm.signExtend 32 = BitVec.ofNat 32 k) (small : k < 16) :
    (pointer + imm.signExtend 32).toNat = pointer.toNat + k :=
  offsetSlot rfl imm k immediate (by omega)

theorem frameRestore (sp : BitVec 32) :
    sp + BitVec.signExtend 32 (4064#12) + BitVec.signExtend 32 (32#12) = sp := by
  rw [BitVec.add_assoc, show BitVec.signExtend 32 (4064#12) + BitVec.signExtend 32 (32#12) = 0#32 by simp,
    BitVec.add_zero]

/-- The guarantees of one call of `popcount128` entered with registers `value`. -/
def Returns (frame : Machine) (value : Fin 32 → BitVec 32) (result : BitVec 32) (depth : Nat)
    (memory : ByteMemory) (final : Snapshot) : Prop :=
  final.pc = value 1 - text.base ∧ final.value 10 = result ∧
    (∀ index : Fin 32, index ∉ ([1, 10, 11, 12, 13, 14, 15] : List (Fin 32)) →
      final.value index = value index) ∧
    ∀ byte, byte < (value 2).toNat - 32 * depth ∨ (value 2).toNat ≤ byte →
      memory[byte]? = frame.mem[byte]?


/-! ## The frame of one call

`Entry` collects what one activation of `popcount128` needs: the code and
data permissions over `frame`, the return address, the stack pointer with
`depth` frames of room below it, and the four input words at `a0`. The
outermost call reads the caller's words and every recursive call reads the
copy its caller stored on the stack. -/

def BytePermissions (stack : StackRange) (frame : Machine) : Prop :=
  ∀ address : BitVec 32, stack.contains address.toNat 1 →
    BytePermission frame address true ∧ BytePermission frame address false

structure Entry (stack : StackRange) (input resume : BitVec 32) (frame : Machine)
    (value : Fin 32 → BitVec 32) (words : Fin 4 → BitVec 32) (depth : Nat) : Prop where
  context : WordContext text (framePolicy stack input) resume frame
  bytes : BytePermissions stack frame
  link : (value 1).toNat % 4 = 0
  aligned : (value 2).toNat % 16 = 0
  deep : 1 ≤ depth
  room : stack.low + 32 * depth ≤ (value 2).toNat
  top : (value 2).toNat ≤ stack.high
  inputFits : (value 10).toNat + 16 ≤ 2 ^ 32
  readable : ∀ k < 4, (framePolicy stack input).read ((value 10).toNat + 4 * k) 4
  apart : (value 2).toNat ≤ (value 10).toNat ∨ (value 10).toNat + 16 ≤ (value 2).toNat - 32 * depth
  word : ∀ k : Fin 4, WordAt frame.mem ((value 10).toNat + 4 * k.val) (words k)
  textApart : ∀ byte, text.base.toNat ≤ byte → byte < text.base.toNat + 4 * text.code.length →
    byte < stack.low ∨ stack.high ≤ byte

/-- The 128-bit input, the first word least significant. -/
def bitsOf (words : Fin 4 → BitVec 32) : BitVec 128 := words 3 ++ words 2 ++ words 1 ++ words 0

/-- The words a call passes to its recursive call, as the code computes them. -/
def shiftedWords (words : Fin 4 → BitVec 32) : Fin 4 → BitVec 32
  | 0 => (words 0 >>> ((1 : BitVec 6) % 32)) ||| (words 1 <<< ((31 : BitVec 6) % 32))
  | 1 => (words 1 >>> ((1 : BitVec 6) % 32)) ||| (words 2 <<< ((31 : BitVec 6) % 32))
  | 2 => (words 2 >>> ((1 : BitVec 6) % 32)) ||| (words 3 <<< ((31 : BitVec 6) % 32))
  | 3 => words 3 >>> ((1 : BitVec 6) % 32)

theorem bitsShifted (words : Fin 4 → BitVec 32) :
    bitsOf (shiftedWords words) = bitsOf words >>> 1 := by
  simp only [bitsOf, shiftedWords, shiftRightOne, shiftLeftLast]
  exact shiftWords _ _ _ _

theorem countShifted (words : Fin 4 → BitVec 32) :
    (bitsOf words).cpop.toNat = (bitsOf (shiftedWords words)).cpop.toNat + (words 0).toNat % 2 := by
  rw [bitsShifted, cpopShift, Nat.add_comm, bitsOf, appendBit, if_pos (by decide), lowBitZero]

/-- The caller's stack frame after the prologue saves `ra` and `s0`. -/
def saved (frame : Machine) (value : Fin 32 → BitVec 32) : Machine :=
  setWord (setWord frame ((value 2).toNat - 32 + 28) (value 1)) ((value 2).toNat - 32 + 24) (value 8)

/-- The stack pointer after the prologue. -/
abbrev lowered (value : Fin 32 → BitVec 32) : BitVec 32 := value 2 + BitVec.signExtend 32 (4064#12)

namespace Entry

variable {frame : Machine} {value : Fin 32 → BitVec 32} {words : Fin 4 → BitVec 32} {depth : Nat}
variable (entry : Entry stack input resume frame value words depth)
include entry

theorem fits : 32 ≤ (value 2).toNat := by have := entry.room; have := entry.deep; omega

theorem loweredToNat : (lowered value).toNat = (value 2).toNat - 32 := frameLow entry.fits

theorem low0 : stack.low ≤ (value 2).toNat := by have := entry.room; omega

theorem low1 : stack.low ≤ (lowered value).toNat := by
  rw [entry.loweredToNat]; have := entry.room; have := entry.deep; omega

theorem high1 : (lowered value).toNat ≤ stack.high := by
  rw [entry.loweredToNat]; have := entry.top; omega

theorem slotWrite (k : Nat) (small : k < 32) (aligned : k % 4 = 0) :
    (framePolicy stack input).write ((value 2).toNat - 32 + k) 4 := by
  have := entry.room; have := entry.deep; have := entry.top; have := entry.aligned
  refine ⟨Or.inl ⟨rfl, by omega⟩, by decide, ?_, ?_⟩ <;> omega

theorem slotRead (k : Nat) (small : k < 32) (aligned : k % 4 = 0) :
    (framePolicy stack input).read ((value 2).toNat - 32 + k) 4 := by
  have := entry.room; have := entry.deep; have := entry.top; have := entry.aligned
  exact Or.inl ⟨rfl, by omega, Or.inl ⟨by decide, by omega, by omega⟩⟩

theorem savedContext : WordContext text (framePolicy stack input) resume (saved frame value) :=
  (entry.context.afterStore (value 1) (entry.slotWrite 28 (by decide) (by decide))).afterStore
    (value 8) (entry.slotWrite 24 (by decide) (by decide))

end Entry

/-- The registers after the prologue loads the input and tests it for zero. -/
structure Tested (value : Fin 32 → BitVec 32) (words : Fin 4 → BitVec 32)
    (registers : Fin 32 → BitVec 32) : Prop where
  link : registers 1 = value 1
  sp : registers 2 = lowered value
  first : registers 8 = words 0
  last : registers 10 = words 3
  second : registers 11 = words 1
  third : registers 12 = words 2
  other : ∀ index : Fin 32, index ∉ ([2, 8, 10, 11, 12, 13, 14] : List (Fin 32)) →
    registers index = value index

set_option maxHeartbeats 4000000 in
/-- Instructions 0 through 10: save `ra` and `s0`, load the input and branch on zero. -/
theorem entryBlock {frame : Machine} {value : Fin 32 → BitVec 32} {words : Fin 4 → BitVec 32}
    {depth : Nat} {post} (entry : Entry stack input resume frame value words depth)
    (zero : bitsOf words = 0#128 →
      ∀ registers, Tested value words registers →
        Reach stack input resume frame post (sync text.base (saved frame value) (⟨136, registers⟩ : Snapshot)))
    (nonzero : bitsOf words ≠ 0#128 →
      ∀ registers, Tested value words registers →
        Reach stack input resume frame post (sync text.base (saved frame value) (⟨44, registers⟩ : Snapshot))) :
    Reach stack input resume frame post (sync text.base frame (⟨0, value⟩ : Snapshot)) := by
  have fits := entry.fits
  have low1 := entry.low1
  have high1 := entry.high1
  have context1 := entry.context.afterStore (value 1) (entry.slotWrite 28 (by decide) (by decide))
  have context2 := entry.savedContext
  have apart := entry.apart
  have inputFits := entry.inputFits
  have room := entry.room
  have deep := entry.deep
  -- 0: addi sp, sp, -32
  apply Reach.step
  · symbolic_pure entry.context at 0
    · exact within (sp := value 2) rfl entry.low0 entry.top
    · exact within rfl low1 high1
  -- 1: sw ra, 28(sp)
  apply Reach.step
  · exact storeEdge entry.context ⟨1, by decide⟩ rfl rfl rfl rfl (by decide) (by decide)
      (frameSlot fits _ 28 (by simp) (by decide)) (entry.slotWrite 28 (by decide) (by decide))
      (within rfl low1 high1) (within rfl low1 high1)
  -- 2: sw s0, 24(sp)
  apply Reach.step
  · exact storeEdge context1 ⟨2, by decide⟩ rfl rfl rfl rfl (by decide) (by decide)
      (frameSlot fits _ 24 (by simp) (by decide)) (entry.slotWrite 24 (by decide) (by decide))
      (within rfl low1 high1) (within rfl low1 high1)
  -- 3..6: load the four input words
  apply Reach.step
  · exact loadEdge context2 ⟨3, by decide⟩ rfl rfl rfl (by decide) (by decide)
      (inputSlot inputFits _ 0 (by simp) (by decide)) (entry.readable 0 (by decide))
      (((entry.word 0).storeOther (by omega)).storeOther (by omega))
      (within rfl low1 high1) (within rfl low1 high1)
  apply Reach.step
  · exact loadEdge context2 ⟨4, by decide⟩ rfl rfl rfl (by decide) (by decide)
      (inputSlot inputFits _ 4 (by simp) (by decide)) (entry.readable 1 (by decide))
      (((entry.word 1).storeOther (by omega)).storeOther (by omega))
      (within rfl low1 high1) (within rfl low1 high1)
  apply Reach.step
  · exact loadEdge context2 ⟨5, by decide⟩ rfl rfl rfl (by decide) (by decide)
      (inputSlot inputFits _ 8 (by simp) (by decide)) (entry.readable 2 (by decide))
      (((entry.word 2).storeOther (by omega)).storeOther (by omega))
      (within rfl low1 high1) (within rfl low1 high1)
  apply Reach.step
  · exact loadEdge context2 ⟨6, by decide⟩ rfl rfl rfl (by decide) (by decide)
      (inputSlot inputFits _ 12 (by simp) (by decide)) (entry.readable 3 (by decide))
      (((entry.word 3).storeOther (by omega)).storeOther (by omega))
      (within rfl low1 high1) (within rfl low1 high1)
  -- 7..9: or the words together
  apply Reach.step
  · symbolic_pure context2 at 7
    · exact within rfl low1 high1
    · exact within rfl low1 high1
  apply Reach.step
  · symbolic_pure context2 at 8
    · exact within rfl low1 high1
    · exact within rfl low1 high1
  apply Reach.step
  · symbolic_pure context2 at 9
    · exact within rfl low1 high1
    · exact within rfl low1 high1
  -- 10: beqz a3
  by_cases isZero : bitsOf words = 0#128
  · have tested := (zeroWords (words 0) (words 1) (words 2) (words 3)).mpr isZero
    apply Reach.step
    · exact branchEdge context2 ⟨10, by decide⟩ rfl rfl (by decide)
        (tested := (words 0 ||| words 2) ||| (words 1 ||| words 3)) rfl (target := 136)
        (by rw [if_pos tested]; rfl) (by decide)
        (within rfl low1 high1) (within rfl low1 high1)
    apply Reach.rename 136 rfl
    intro registers same
    refine zero isZero registers ⟨same 1, (show registers 2 = value 2 + BitVec.signExtend 32 (4064#12) from same 2), same 8, same 10, same 11, same 12, ?_⟩
    intro index outside
    fin_cases index <;> first | exact absurd (by decide) outside | exact same _
  · have tested : ¬ (words 0 ||| words 2) ||| (words 1 ||| words 3) = 0#32 :=
      fun zero => isZero ((zeroWords (words 0) (words 1) (words 2) (words 3)).mp zero)
    apply Reach.step
    · exact branchEdge context2 ⟨10, by decide⟩ rfl rfl (by decide)
        (tested := (words 0 ||| words 2) ||| (words 1 ||| words 3)) rfl (target := 44)
        (by rw [if_neg tested]; rfl) (by decide)
        (within rfl low1 high1) (within rfl low1 high1)
    apply Reach.rename 44 rfl
    intro registers same
    refine nonzero isZero registers ⟨same 1, (show registers 2 = value 2 + BitVec.signExtend 32 (4064#12) from same 2), same 8, same 10, same 11, same 12, ?_⟩
    intro index outside
    fin_cases index <;> first | exact absurd (by decide) outside | exact same _

theorem restoredSp {value registers : Fin 32 → BitVec 32} (sp : registers 2 = lowered value) :
    registers 2 + BitVec.signExtend 32 (32#12) = value 2 := by
  rw [sp, frameRestore]

set_option maxHeartbeats 4000000 in
/-- Instructions 34 through 39 for a zero input: return 0. -/
theorem zeroTail {frame : Machine} {value : Fin 32 → BitVec 32} {words : Fin 4 → BitVec 32}
    {depth : Nat} (entry : Entry stack input resume frame value words depth)
    (isZero : bitsOf words = 0#128) (registers : Fin 32 → BitVec 32)
    (tested : Tested value words registers) :
    Reach stack input resume frame
      (Returns frame value (BitVec.ofNat 32 (bitsOf words).cpop.toNat) depth)
      (sync text.base (saved frame value) (⟨136, registers⟩ : Snapshot)) := by
  have fits := entry.fits
  have low1 := entry.low1
  have high1 := entry.high1
  have context2 := entry.savedContext
  have restored := restoredSp tested.sp
  -- 34: li a0, 0
  apply Reach.step
  · symbolic_pure context2 at 34
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  -- 35: zext.b a0, a0
  apply Reach.step
  · symbolic_pure context2 at 35
    · exact within tested.sp low1 high1
    · exact within tested.sp low1 high1
  -- 36, 37: restore ra and s0
  apply Reach.step
  · exact loadEdge context2 ⟨36, by decide⟩ rfl rfl tested.sp (by decide) (by decide)
      (frameSlot fits _ 28 (by simp) (by decide)) (entry.slotRead 28 (by decide) (by decide))
      ((wordAtStore _ _ _).storeOther (by omega))
      (within tested.sp low1 high1) (within tested.sp low1 high1)
  apply Reach.step
  · exact loadEdge context2 ⟨37, by decide⟩ rfl rfl tested.sp (by decide) (by decide)
      (frameSlot fits _ 24 (by simp) (by decide)) (entry.slotRead 24 (by decide) (by decide))
      (wordAtStore _ _ _)
      (within tested.sp low1 high1) (within tested.sp low1 high1)
  -- 38: addi sp, sp, 32
  apply Reach.step
  · symbolic_pure context2 at 38
    · exact within tested.sp low1 high1
    · exact within restored entry.low0 entry.top
  -- 39: ret
  apply Reach.last
  · exact returnEdge context2 ⟨39, by decide⟩ rfl rfl (link := value 1) rfl entry.link
      (within restored entry.low0 entry.top) (within restored entry.low0 entry.top)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [isZero, BitVec.cpop_zero]
    simp [Snapshot.write, RegisterView.value, regidx_to_fin, reg]
  · intro index outside
    fin_cases index <;>
      first
      | exact absurd (by decide) outside
      | rfl
      | exact restored
      | exact tested.other _ (by decide)
  · intro byte outside
    have := entry.deep
    simp only [setWord]
    rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega)]

end Routines.Popcount128.Proof
