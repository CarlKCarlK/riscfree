import Helpers.Memmove.Certificate
import Riscfree.RV32.ConcreteContract

/-!
# The memmove certificate's premises can all hold

`call` is conditional. If its premises could never hold together it would
be vacuously true. `Hypotheses` collects them in the theorem's order, and
`Hypotheses.run` applies `call` to them, so `Hypotheses` cannot hold fewer
premises than the theorem.

**Input coverage** (`coverage`). The model places the trampoline at `0x1000`
and the body right after it at `0x1008` (`hi = 0`, `lo = 8`). The return
address is `0x2000` and the stack pointer is `0x5000`, so all of the code,
the return address and the 32-byte frame lie below `0x10000`.

The proved domain is exactly: `Aligned dst src count`,
`DestinationFits dst count`, `SourceFits src count`, any source contents,
and, for each of `dst` and `src`, `count = 0 ∨ 0x10000 ≤ address`. On that
domain the model machine satisfies every premise of `call` and holds the
given source bytes. It includes overlap in either direction, `dst = src`,
every aligned `count` up to `2^32 - 2^16`, and `count = 0` at any address,
including null.

**Limitation.** Inputs with a nonempty range that starts below `0x10000`
are outside this proved domain. Many of them have admissible states with
the code and stack placed elsewhere, but no theorem here shows it. Some
aligned inputs have no admissible state at all: the certificate needs a
32-byte frame apart from both ranges, and, for example, `dst = src = 0`
with `count = 2^32 - 16` leaves only 16 free bytes. So no coverage theorem
can include every input that satisfies the input premises.

**Witnesses.** Six instances of `coverage`, each run through `call`:
`dst` below an overlapping `src`, `dst` above an overlapping `src`, a short
copy (8 bytes), an aligned bulk copy (64 bytes), `count = 0` with null
pointers, and `dst = src`.
-/

namespace Riscfree.Helpers.Memmove.Witnesses

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Concrete

/-! ## The premises of `call` -/

structure Hypotheses (shimBase bodyBase : Word) (hi : BitVec 20) (lo : BitVec 12) (bodyOffset : Int)
    (machine : Machine) (resume sp dst src count : Word) : Prop where
  reaches : shimBase + shimTarget hi lo = bodyBase
  placed : shimBase + BitVec.ofInt 32 bodyOffset = bodyBase
  entry : CallEntry (program hi lo bodyOffset) shimBase resume sp 32 machine
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  dstRead : machine.regs.get? Register.x10 = some dst
  srcRead : machine.regs.get? Register.x11 = some src
  countRead : machine.regs.get? Register.x12 = some count
  aligned : Aligned dst src count
  destinationFits : DestinationFits dst count
  sourceFits : SourceFits src count
  sourcePresent : ∀ offset < count.toNat, ∃ byte, machine.mem[src.toNat + offset]? = some byte
  sourceReadable : RangePermission machine (source src count) false
  destinationWritable : RangePermission machine (destination dst count) true
  frameApartSource : ∀ offset < count.toNat, ¬ (frame sp).contains (src.toNat + offset) 1
  frameApartDestination : ∀ offset < count.toNat, ¬ (frame sp).contains (dst.toNat + offset) 1
  codeApart : ∀ byte, (program hi lo bodyOffset).text shimBase byte →
    ¬ (destination dst count).contains byte 1

/-- The conclusion of `call`, verbatim. -/
def Conclusion (shimBase : Word) (hi : BitVec 20) (lo : BitVec 12) (bodyOffset : Int)
    (machine : Machine) (resume sp dst src count : Word) : Prop :=
  ∃ (steps : Nat) (final : Machine),
      CallResult ((program hi lo bodyOffset).images shimBase) (frame sp) (policy sp dst src count)
        resume steps machine final ∧
      final.regs.get? Register.x10 = some dst ∧
      (∀ address, ¬ (frame sp).contains address 1 →
        final.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?) ∧
      IntegerRegistersPresent final

theorem Hypotheses.run {shimBase bodyBase : Word} {hi : BitVec 20} {lo : BitVec 12} {bodyOffset : Int}
    {machine : Machine} {resume sp dst src count : Word}
    (premises : Hypotheses shimBase bodyBase hi lo bodyOffset machine resume sp dst src count) :
    Conclusion shimBase hi lo bodyOffset machine resume sp dst src count :=
  call premises.reaches premises.placed premises.entry premises.multiply premises.dstRead
    premises.srcRead premises.countRead premises.aligned premises.destinationFits premises.sourceFits
    premises.sourcePresent premises.sourceReadable premises.destinationWritable
    premises.frameApartSource premises.frameApartDestination premises.codeApart

/-! ## The model machine -/

def shimBase : Word := 0x1000
def bodyBase : Word := 0x1008
def resume : Word := 0x2000
def stackTop : Word := 0x5000

/-- The code, the return address and the frame lie below this address. -/
def reserved : Nat := 0x10000

/-- The trampoline and the body, contiguous at `shimBase`. -/
def code : Code := shimAt 0 8 ++ body

/-- Write `count` bytes of `contents` from `start`. -/
def place (memory : ByteMemory) (start count : Nat) (contents : Nat → BitVec 8) : ByteMemory :=
  (List.range count).foldl (fun memory offset => memory.insert (start + offset) (contents offset)) memory

theorem placeByte (memory : ByteMemory) (start count address : Nat) (contents : Nat → BitVec 8) :
    (place memory start count contents)[address]? =
      if start ≤ address ∧ address < start + count then some (contents (address - start))
      else memory[address]? := by
  induction count with
  | zero =>
    simp only [place, List.range_zero, List.foldl_nil]
    rw [if_neg (by omega)]
  | succ count previous =>
    simp only [place] at previous ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Std.ExtHashMap.getElem?_insert, previous]
    by_cases last : start + count = address
    · subst last
      simp
    · simp only [beq_iff_eq, last, if_false]
      by_cases inside : start ≤ address ∧ address < start + count
      · rw [if_pos inside, if_pos (by omega)]
      · rw [if_neg inside, if_neg (by omega)]

/-- The code machine before the source bytes are written. -/
def codeMachine : Machine := Witness.machine code [] [] shimBase

def frameMachine (src count : Word) (contents : Nat → BitVec 8) : Machine :=
  { codeMachine with mem := place codeMachine.mem src.toNat count.toNat contents }

def snapshot (dst src count : Word) : Snapshot :=
  ⟨shimBase, fun index =>
    if index = 1 then resume else if index = 2 then stackTop else if index = 10 then dst else
      if index = 11 then src else if index = 12 then count else 0⟩

def machine (dst src count : Word) (contents : Nat → BitVec 8) : Machine :=
  sync 0 (frameMachine src count contents) (snapshot dst src count)

set_option maxRecDepth 32768 in
private theorem bodyLength : body.length = 246 := by decide

private theorem codeLength : code.length = 248 := by
  rw [code, List.length_append, bodyLength]; rfl

private theorem shimLength : (shimAt 0 8).length = 2 := rfl

private theorem shimBaseNat : shimBase.toNat = 0x1000 := rfl
private theorem bodyBaseNat : bodyBase.toNat = 0x1008 := rfl
private theorem bodyPlaced : shimBase + BitVec.ofInt 32 8 = bodyBase := by decide

private theorem codeSystem : System codeMachine :=
  witnessSystem code [] shimBase

private theorem frameSystem (src count : Word) (contents : Nat → BitVec 8) :
    System (frameMachine src count contents) :=
  codeSystem.withMemory _

/-- The combined code image, in the frame with the source bytes written. -/
private theorem frameCode {src count : Word} {contents : Nat → BitVec 8}
    (high : count.toNat = 0 ∨ reserved ≤ src.toNat) :
    CodeImage code shimBase (frameMachine src count contents) := by
  have image : CodeImage code shimBase codeMachine :=
    Witness.image code [] (by intro entry member; cases member) (by rw [codeLength]; decide)
  have fits := image.fits
  rw [codeLength, shimBaseNat] at fits
  refine ⟨image.fits, image.aligned, ⟨[wholeSpaceRegion], (frameSystem src count contents).regions,
    fun index bound => ?_⟩, ?_⟩
  · rw [codeLength] at bound
    have address : (shimBase + BitVec.ofNat 32 (index * 4)).toNat = 0x1000 + index * 4 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, shimBaseNat,
        Nat.mod_eq_of_lt (by omega : index * 4 < 2 ^ 32)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨wholeSpaceExecutable _ (by omega), wholeSpaceExecutable _ ?_⟩
    rw [BitVec.toNat_add, address]
    simp
    omega
  intro index bound byte
  have word := image.words index bound byte
  change (place codeMachine.mem src.toNat count.toNat contents)[_]? = _
  rw [placeByte, if_neg]
  · exact word
  · rw [codeLength] at bound
    rw [shimBaseNat]
    simp only [reserved] at high
    have := byte.isLt
    omega

/-- A sub-list of the code at its offset. -/
private theorem codePart {frame : Machine} (whole : CodeImage code shimBase frame)
    (start length : Nat) (fits : start + length ≤ code.length) (base : Word)
    (at_ : base.toNat = shimBase.toNat + 4 * start) (part : Code)
    (selected : part = (code.drop start).take length) :
    CodeImage part base frame := by
  subst selected
  obtain ⟨regions, read, executable⟩ := whole.executable
  have partLength : ((code.drop start).take length).length = length := by
    simp only [List.length_take, List.length_drop]; omega
  have wholeFits := whole.fits
  have address (index : Nat) (small : index < length) :
      base + BitVec.ofNat 32 (index * 4) = shimBase + BitVec.ofNat 32 ((start + index) * 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
    rw [codeLength] at wholeFits fits
    rw [shimBaseNat] at wholeFits at_ ⊢
    omega
  refine ⟨?_, ?_, ⟨regions, read, fun index small => ?_⟩, fun index small => ?_⟩
  · rw [partLength, at_]; omega
  · rw [at_, shimBaseNat]; omega
  · rw [partLength] at small
    rw [address index small]
    exact executable (start + index) (by omega)
  · rw [partLength] at small
    have word := whole.words (start + index) (by omega)
    rw [show shimBase.toNat + (start + index) * 4 = base.toNat + index * 4 by rw [at_]; ring] at word
    simpa [List.getElem_take, List.getElem_drop] using word

private theorem loaded {src count : Word} {contents : Nat → BitVec 8}
    (high : count.toNat = 0 ∨ reserved ≤ src.toNat) :
    ∀ image ∈ (program 0 8 8).images shimBase, image.loaded (frameMachine src count contents) := by
  have whole := frameCode (contents := contents) high
  intro image member
  rw [programImages] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · change CodeImage (shimAt 0 8) shimBase _
    exact codePart whole 0 2 (by simp [codeLength]) shimBase (by simp) _
      (by rw [code, List.drop_zero, List.take_left' shimLength])
  · change CodeImage body (shimBase + BitVec.ofInt 32 8) _
    rw [bodyPlaced]
    exact codePart whole 2 246 (by simp [codeLength]) _ (by rw [bodyBaseNat, shimBaseNat]) _
      (by rw [code, List.drop_left' shimLength, List.take_of_length_le (by rw [bodyLength])])

private theorem textBelow {byte : Nat} (text : (program 0 8 8).text shimBase byte) : byte < 0x13e8 := by
  obtain ⟨image, member, _, high⟩ := text
  rw [programImages] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · change byte < shimBase.toNat + 4 * (shimAt 0 8).length at high
    rw [shimBaseNat, shimLength] at high
    omega
  · dsimp only at high
    rw [bodyPlaced, bodyBaseNat, bodyLength] at high
    omega

private theorem entry (dst src count : Word) (contents : Nat → BitVec 8)
    (high : count.toNat = 0 ∨ reserved ≤ src.toNat) :
    CallEntry (program 0 8 8) shimBase resume stackTop 32 (machine dst src count contents) := by
  apply (frameSystem src count contents).callEntry (snapshot dst src count) (program 0 8 8) 32
    (loaded high)
  · show (program 0 8 8).Disjoint shimBase
    rw [Program.Disjoint, programImages]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ member => by cases member) List.Pairwise.nil)
    intro second member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst member
    left
    change shimBase.toNat + 4 * (shimAt 0 8).length ≤ (shimBase + BitVec.ofInt 32 8).toNat
    rw [bodyPlaced, shimBaseNat, bodyBaseNat, shimLength]
  · intro text
    obtain ⟨image, member, low, high⟩ := text
    rw [programImages] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp [shimText, shimAt, shimBase, snapshot, resume] at low high
    · change (shimBase + BitVec.ofInt 32 8).toNat ≤ resume.toNat at low
      change resume.toNat < (shimBase + BitVec.ofInt 32 8).toNat + 4 * body.length at high
      rw [bodyPlaced, bodyBaseNat, bodyLength] at high
      simp [resume] at high
  · show stackTop.toNat % 16 = 0
    decide
  · apply Or.inr
    show 32 < stackTop.toNat
    decide
  · intro address text inside
    have := textBelow text
    simp only [StackRange.below, StackRange.contains, snapshot, stackTop] at inside
    simp at inside
    omega
  · show resume &&& 0xfffffffe = resume
    decide
  · show resume[1] = false
    decide

private theorem regionPermission (dst src count : Word) (contents : Nat → BitVec 8)
    (range : ByteRange) (write : Bool) : RangePermission (machine dst src count contents) range write := by
  intro address width widths aligned _
  have widthFits : width ≤ 4 := by simp at widths; omega
  have := address.isLt
  have fits : address.toNat + width ≤ 2 ^ 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
    rcases widths with rfl | rfl | rfl <;> omega
  refine ⟨[wholeSpaceRegion], wholeSpaceRegion, (frameSystem src count contents).pmaAt _,
    wholeSpaceMatches address width widthFits fits, by cases write <;> rfl⟩


/-! ## Input coverage -/

/-- Every input that satisfies the certificate's input premises, with each
nonempty range at or above `reserved`, has an admissible starting state that
holds the given source bytes. -/
theorem coverage (dst src count : Word) (contents : Nat → BitVec 8)
    (aligned : Aligned dst src count) (destinationFits : DestinationFits dst count)
    (sourceFits : SourceFits src count)
    (dstHigh : count.toNat = 0 ∨ reserved ≤ dst.toNat) (srcHigh : count.toNat = 0 ∨ reserved ≤ src.toNat) :
    Hypotheses shimBase bodyBase 0 8 8 (machine dst src count contents) resume stackTop dst src count ∧
      ∀ offset < count.toNat,
        (machine dst src count contents).mem[src.toNat + offset]? = some (contents offset) := by
  have present : ∀ offset < count.toNat,
      (machine dst src count contents).mem[src.toNat + offset]? = some (contents offset) := by
    intro offset inside
    simp only [machine, syncMem, frameMachine]
    rw [placeByte, if_pos (by omega), Nat.add_sub_cancel_left]
  have frameLow : ∀ offset < count.toNat, ∀ start : Word, (count.toNat = 0 ∨ reserved ≤ start.toNat) →
      ¬ (frame stackTop).contains (start.toNat + offset) 1 := by
    intro offset inside start high
    simp only [frame, StackRange.below, StackRange.contains, stackTop, reserved] at high ⊢
    simp
    omega
  refine ⟨⟨by decide, bodyPlaced, entry dst src count contents srcHigh,
    ⟨Witness.misaValue, (frameSystem src count contents).misaAt _, by decide⟩,
    (readReg_succ (reg := Register.x10)).mp (syncRead (S := Snapshot) _ (index := 10) (by decide)),
    (readReg_succ (reg := Register.x11)).mp (syncRead (S := Snapshot) _ (index := 11) (by decide)),
    (readReg_succ (reg := Register.x12)).mp (syncRead (S := Snapshot) _ (index := 12) (by decide)),
    aligned, destinationFits, sourceFits,
    fun offset inside => ⟨_, present offset inside⟩,
    regionPermission dst src count contents _ false,
    regionPermission dst src count contents _ true,
    fun offset inside => frameLow offset inside src srcHigh,
    fun offset inside => frameLow offset inside dst dstHigh, ?_⟩, present⟩
  intro byte text inside
  have := textBelow text
  simp only [destination, ByteRange.contains, reserved] at inside dstHigh
  omega

/-! ## Witnesses -/

/-- Distinct, nonzero source bytes. -/
def pattern (offset : Nat) : BitVec 8 := BitVec.ofNat 8 (offset + 1)

/-- `dst` below `src`, overlapping by 12 bytes. -/
theorem belowOverlapSatisfiable :
    Hypotheses shimBase bodyBase 0 8 8 (machine 0x10000 0x10004 16 pattern) resume stackTop 0x10000 0x10004 16 :=
  (coverage 0x10000 0x10004 16 pattern
    (by unfold Aligned; decide) (by unfold DestinationFits; decide) (by unfold SourceFits; decide)
    (by decide) (by decide)).1

theorem belowOverlapRuns : Conclusion shimBase 0 8 8 (machine 0x10000 0x10004 16 pattern) resume stackTop 0x10000 0x10004 16 :=
  belowOverlapSatisfiable.run

/-- `dst` above `src`, overlapping by 12 bytes. -/
theorem aboveOverlapSatisfiable :
    Hypotheses shimBase bodyBase 0 8 8 (machine 0x10004 0x10000 16 pattern) resume stackTop 0x10004 0x10000 16 :=
  (coverage 0x10004 0x10000 16 pattern
    (by unfold Aligned; decide) (by unfold DestinationFits; decide) (by unfold SourceFits; decide)
    (by decide) (by decide)).1

theorem aboveOverlapRuns : Conclusion shimBase 0 8 8 (machine 0x10004 0x10000 16 pattern) resume stackTop 0x10004 0x10000 16 :=
  aboveOverlapSatisfiable.run

/-- A short copy of 8 bytes between separate ranges. -/
theorem shortSatisfiable :
    Hypotheses shimBase bodyBase 0 8 8 (machine 0x20000 0x10000 8 pattern) resume stackTop 0x20000 0x10000 8 :=
  (coverage 0x20000 0x10000 8 pattern
    (by unfold Aligned; decide) (by unfold DestinationFits; decide) (by unfold SourceFits; decide)
    (by decide) (by decide)).1

theorem shortRuns : Conclusion shimBase 0 8 8 (machine 0x20000 0x10000 8 pattern) resume stackTop 0x20000 0x10000 8 :=
  shortSatisfiable.run

/-- An aligned bulk copy of 64 bytes between separate ranges. -/
theorem bulkSatisfiable :
    Hypotheses shimBase bodyBase 0 8 8 (machine 0x20000 0x10000 64 pattern) resume stackTop 0x20000 0x10000 64 :=
  (coverage 0x20000 0x10000 64 pattern
    (by unfold Aligned; decide) (by unfold DestinationFits; decide) (by unfold SourceFits; decide)
    (by decide) (by decide)).1

theorem bulkRuns : Conclusion shimBase 0 8 8 (machine 0x20000 0x10000 64 pattern) resume stackTop 0x20000 0x10000 64 :=
  bulkSatisfiable.run

/-- `count = 0` with null pointers: only the helper's own frame is touched. -/
theorem emptySatisfiable :
    Hypotheses shimBase bodyBase 0 8 8 (machine 0 0 0 pattern) resume stackTop 0 0 0 :=
  (coverage 0 0 0 pattern
    (by unfold Aligned; decide) (by unfold DestinationFits; decide) (by unfold SourceFits; decide)
    (by decide) (by decide)).1

theorem emptyRuns : Conclusion shimBase 0 8 8 (machine 0 0 0 pattern) resume stackTop 0 0 0 :=
  emptySatisfiable.run

/-- `dst = src`. -/
theorem sameSatisfiable :
    Hypotheses shimBase bodyBase 0 8 8 (machine 0x10000 0x10000 8 pattern) resume stackTop 0x10000 0x10000 8 :=
  (coverage 0x10000 0x10000 8 pattern
    (by unfold Aligned; decide) (by unfold DestinationFits; decide) (by unfold SourceFits; decide)
    (by decide) (by decide)).1

theorem sameRuns : Conclusion shimBase 0 8 8 (machine 0x10000 0x10000 8 pattern) resume stackTop 0x10000 0x10000 8 :=
  sameSatisfiable.run

end Riscfree.Helpers.Memmove.Witnesses
