import Riscfree.RV32.Platform
import Riscfree.RV32.Entry
import Riscfree.RV32.Witness
import Riscfree.RV32.Decode

/-!
# A harness for instruction tests on concrete machines

Each test runs a two-instruction program, an instruction under test followed
by `ret`, on a concrete `Witness.machine` whose argument registers `a0`, `a1`,
and `a2` hold given values. The test proves, in Lean's kernel, that

* Sail fetches the instruction word from the machine's memory and decodes it
  to the expected AST (`decode_word`), and
* the reusable step theorem for that instruction, applied to those facts,
  gives the next register snapshot, whose values the test states as concrete
  numbers.

`runOne` then appends the `ret` step, so each test concludes
`run 2 (machineOf ...) = some ...`: the whole Sail fetch-decode-execute loop
takes the concrete machine to the stated registers and returns to the caller.
A wrong step theorem, a wrong expected value, or a word that Sail decodes
differently fails to build.
-/

namespace Riscfree.RV32.Tests

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Witness

-- The relative PC and the three argument registers `a0`, `a1`, and `a2`.
structure Regs where
  pc : BitVec 32 := 0
  a0 : BitVec 32 := 0
  a1 : BitVec 32 := 0
  a2 : BitVec 32 := 0

instance : RegisterView Regs where
  tracked := [10, 11, 12]
  pc state := state.pc
  value state index :=
    match index.val with
    | 10 => state.a0
    | 11 => state.a1
    | 12 => state.a2
    | _ => 0
  distinct := by decide
  nonzero := by decide

@[simp] theorem viewPc (state : Regs) : RegisterView.pc state = state.pc := rfl

-- `ret`, which is `jalr x0, 0(ra)`.
def retEntry : BitVec 32 × instruction := (0x00008067, .JALR (0, reg 1, reg 0))

def program (entry : BitVec 32 × instruction) : List (BitVec 32 × instruction) := [entry, retEntry]

def arguments (initial : Regs) : List Assignment :=
  [⟨Register.x10, initial.a0⟩, ⟨Register.x11, initial.a1⟩, ⟨Register.x12, initial.a2⟩]

theorem argumentsValid (initial : Regs) : Valid (arguments initial) := by
  simp [Valid, arguments, systemKeys]

-- The machine for one test: the program at `codeBase`, the data words, and the
-- argument registers of `initial`.
def machineOf (entry : BitVec 32 × instruction) (data : List (Nat × BitVec 32)) (initial : Regs) :
    Machine :=
  machine (program entry) data (arguments initial)

-- A decoding that holds on every machine in machine mode with landing pads
-- disabled and the witness `misa`, which has the M extension.
def Decodes (entry : BitVec 32 × instruction) : Prop :=
  ∀ state : Machine, Sail.readReg Register.cur_privilege state = .ok .Machine state →
    get_xLPE .Machine state = .ok false state →
    Sail.readReg Register.misa state = .ok misaValue state →
    ext_decode entry.1 state = .ok entry.2 state

section

variable {entry : BitVec 32 × instruction} {data : List (Nat × BitVec 32)} {initial : Regs}

theorem retDecodes : Decodes retEntry := by
  intro state privilege landingPad _
  show encdec_backwards _ _ = _
  decode_word [privilege, landingPad]

theorem platform :
    Platform Regs (program entry) codeBase (machineOf entry data initial) [] returnTo (fun _ => 0) :=
  Platform.ofCodeImage (mode _ _ (argumentsValid initial))
    (image _ _ (argumentsValid initial) (by simp [program, codeBase])) (by simp)

theorem misaAt (state : Regs) :
    Sail.readReg Register.misa (sync codeBase (machineOf entry data initial) state) =
      .ok misaValue (sync codeBase (machineOf entry data initial) state) :=
  Platform.systemRead state (by decide) (by decide) (by decide)
    (systemRead _ _ (argumentsValid initial) (by decide) (by simp [system, Std.ExtDHashMap.get?_insert]))

theorem fetchAndDecode (decodes : Decodes entry) (uncompressed : isRVC (entry.1.extractLsb' 0 16) = false)
    (state : Regs) (index : Fin 2) (pc : state.pc = BitVec.ofNat 32 (index.val * 4)) :
    fetch () (sync codeBase (machineOf entry data initial) state) =
        .ok (.F_Base (program entry)[index.val].1) (sync codeBase (machineOf entry data initial) state) ∧
      ext_decode (program entry)[index.val].1 (sync codeBase (machineOf entry data initial) state) =
        .ok (program entry)[index.val].2 (sync codeBase (machineOf entry data initial) state) := by
  have common := platform (entry := entry) (data := data) (initial := initial)
  refine common.fetchAndDecode (fun state => ?_) ?_ state index pc
  · intro member found
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl
    · exact decodes _ (common.privilegeAt state) (common.landingPadAt state) (misaAt state)
    · exact retDecodes _ (common.privilegeAt state) (common.landingPadAt state) (misaAt state)
  · intro member found
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl
    · exact uncompressed
    · decide

-- The witness machine is the synchronization of its own entry snapshot.
theorem entrySync :
    sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs) =
      machineOf entry data initial := by
  apply syncSelf
  · intro index member
    change index ∈ ([10, 11, 12] : List (Fin 32)) at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact readReg_succ.mpr (argumentRead [] _ ⟨Register.x10, initial.a0⟩ (by simp) _ _)
    · exact readReg_succ.mpr (argumentRead [⟨Register.x10, initial.a0⟩] _ ⟨Register.x11, initial.a1⟩
        (by simp) _ _)
    · exact readReg_succ.mpr (argumentRead [⟨Register.x10, initial.a0⟩, ⟨Register.x11, initial.a1⟩] []
        ⟨Register.x12, initial.a2⟩ (by simp) _ _)
  · simpa using pcRead (program entry) data (argumentsValid initial)
  · simpa using nextPCRead (program entry) data (argumentsValid initial)

/-- Run the instruction under test, then `ret`. `first` is the step theorem
applied to the instruction's fetch and decoding at the entry snapshot. -/
theorem runOne {next : Regs} (decodes : Decodes entry)
    (uncompressed : isRVC (entry.1.extractLsb' 0 16) = false)
    (first : fetch () (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) =
        .ok (.F_Base entry.1) (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) →
      ext_decode entry.1 (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) =
        .ok entry.2 (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) →
      step (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) =
        some (sync codeBase (machineOf entry data initial) next))
    (advanced : next.pc = 4) :
    run 2 (machineOf entry data initial) =
      some (sync codeBase (machineOf entry data initial) { next with pc := returnTo - codeBase }) := by
  obtain ⟨fetched, decoded⟩ := fetchAndDecode (data := data) (initial := initial) decodes uncompressed
    { initial with pc := 0 } ⟨0, by decide⟩ rfl
  have firstStep := first fetched decoded
  obtain ⟨retFetched, retDecoded⟩ := fetchAndDecode (data := data) (initial := initial) decodes
    uncompressed next ⟨1, by decide⟩ (by simpa using advanced)
  have retStep := (platform (entry := entry) (data := data) (initial := initial)).ret (next := { next with pc := returnTo - codeBase })
    retFetched retDecoded (by decide) ⟨rfl, fun _ _ => rfl⟩
  calc run 2 (machineOf entry data initial)
      = run 2 (sync codeBase (machineOf entry data initial) ({ initial with pc := 0 } : Regs)) := by
        rw [entrySync]
    _ = _ := runStep firstStep (runStep retStep rfl)

-- A register the snapshot tracks reads its snapshot value.
theorem readA0 (frame : Machine) (state : Regs) :
    (sync codeBase frame state).regs.get? Register.x10 = some state.a0 :=
  readReg_succ.mp (syncRead (base := codeBase) (frame := frame) state (index := 10) (by decide) :
    Sail.readReg Register.x10 (sync codeBase frame state) = .ok state.a0 (sync codeBase frame state))

end

end Riscfree.RV32.Tests
