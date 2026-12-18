import HelperExperiments.MoveWords.Call
import Riscfree.RV32.ConcreteWitness

/-!
# End-to-end `VerifiedCall` and `CoversDomain` for `move_words` (Stage 2 / Step 5 Part 2)

Experiment only: not a starter routine, not registered, and outside every
export. Exercises AG 2's Layer B (`RV32/`) + `Helpers.Memmove.Compose`
together with AG 3's C2–C4 coverage abstractions (`Concrete.lean`,
`ConcreteWitness.lean`) on a 3-image linked executable calling `memmove`.
-/

namespace HelperExperiments.MoveWords

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree Riscfree.RV32 Riscfree.RV32.Concrete Riscfree.Helpers

/-! ## Private executable image and behavioral contract -/

/-- Exact 3-image linked executable for `move_words` matching
`~/.cache/riscfree-compiler-helpers/caller/caller.elf` (`0x80000000`, 1,644 bytes). -/
def linkedImage : ExecutableImage where
  entry := 0x80000000
  program := program
  constants := none
  reserved := [⟨0x80000000, 0x66c⟩]

/-- Concrete caller arguments: a single owned read-write buffer and byte offsets
for `src`, `dst`, and `count` (allowing arbitrary overlap in either direction). -/
structure MoveWordsArgs where
  buf : Word
  bufLen : Nat
  srcOff : Nat
  dstOff : Nat
  count : Nat

/-- Abstract input: initial buffer bytes and the copy slice offsets/length. -/
structure MoveWordsInput where
  bufBytes : List (BitVec 8)
  srcOff : Nat
  dstOff : Nat
  count : Nat

/-- Maximum buffer size in the experiment domain (256 MiB, fits cleanly below
`0x80000000` with stack and return address). -/
def maxBufLen : Nat := 0x10000000

/-- Private, unregistered `Behavior` for `move_words` using Layer 1 `Mem.move`
and a single caller-owned read-write buffer. -/
def behavior : Behavior MoveWordsArgs MoveWordsInput where
  stackBudget := 48
  domain := fun input =>
    input.srcOff % 4 = 0 ∧ input.dstOff % 4 = 0 ∧ input.count % 4 = 0 ∧
    input.srcOff + input.count ≤ input.bufBytes.length ∧
    input.dstOff + input.count ≤ input.bufBytes.length ∧
    input.bufBytes.length ≤ maxBufLen
  regions := fun args _ => [⟨⟨args.buf.toNat, args.bufLen⟩, true, true, true⟩]
  bind := fun machine args input =>
    args.buf.toNat % 4 = 0 ∧
    args.bufLen = input.bufBytes.length ∧
    args.srcOff = input.srcOff ∧
    args.dstOff = input.dstOff ∧
    args.count = input.count ∧
    args.buf.toNat + args.bufLen < 2 ^ 32 ∧
    machine.regs.get? Register.x10 = some (args.buf + BitVec.ofNat 32 args.dstOff) ∧
    machine.regs.get? Register.x11 = some (args.buf + BitVec.ofNat 32 args.srcOff) ∧
    machine.regs.get? Register.x12 = some (BitVec.ofNat 32 args.count) ∧
    ∀ i < input.bufBytes.length, machine.mem[args.buf.toNat + i]? = input.bufBytes[i]?
  post := fun args _ entry final =>
    let dst := args.buf + BitVec.ofNat 32 args.dstOff
    let src := args.buf + BitVec.ofNat 32 args.srcOff
    final.regs.get? Register.x10 = some dst ∧
    ∀ i < args.bufLen,
      final.mem[args.buf.toNat + i]? =
        (Mem.move entry.mem dst.toNat src.toNat args.count)[args.buf.toNat + i]?

/-! ## `CorrectCall`: bridging `MachineEntry` to `MoveWords.call` -/

private theorem textInsideReserved {byte : Nat} (inText : program.text 0x80000000 byte) :
    0x80000000 ≤ byte ∧ byte < 0x80000000 + 0x66c := by
  obtain ⟨img, member, low, high⟩ := inText
  simp only [program, Program.images, List.map, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · have hLen : caller.length = 7 := rfl
    have hBase : (0x80000000 : Word).toNat = 0x80000000 := by decide
    simp only [hLen, hBase] at low high
    omega
  · have hLen : (Memmove.shimAt hi lo).length = 2 := rfl
    have hBase : ((0x80000000 : Word) + BitVec.ofInt 32 0x1c).toNat = 0x8000001c := by decide
    simp only [hLen, hBase] at low high
    omega
  · have hLen : Memmove.body.length = 246 := by decide +kernel
    have hBase : ((0x80000000 : Word) + BitVec.ofInt 32 0x294).toNat = 0x80000294 := by decide
    simp only [hLen, hBase] at low high
    omega

private theorem rangePermissionOfAccessible {machine : Machine} {outer inner : ByteRange}
    {write : Bool} (acc : outer.Accessible machine)
    (sub : outer.start ≤ inner.start ∧ inner.start + inner.size ≤ outer.start + outer.size) :
    Memmove.RangePermission machine inner write := by
  intro address width widths aligned inside
  have inOuter : outer.contains address.toNat width := by
    simp only [ByteRange.contains] at inside ⊢
    omega
  obtain ⟨regions, region, read, matched, readable, writable⟩ :=
    acc address.toNat width widths aligned inOuter
  have addrEq : BitVec.ofNat 34 address.toNat = address.setWidth 34 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [addrEq] at matched
  exact ⟨regions, region, read, matched, by cases write <;> simpa⟩

private theorem policyRefinesCallPolicy {sp : Word} {args : MoveWordsArgs} {input : MoveWordsInput}
    {dst src count : Word}
    (dstSub : args.buf.toNat ≤ dst.toNat ∧ dst.toNat + count.toNat ≤ args.buf.toNat + args.bufLen)
    (srcSub : args.buf.toNat ≤ src.toNat ∧ src.toNat + count.toNat ≤ args.buf.toNat + args.bufLen) :
    (policy sp dst src count).refines
      (callPolicy linkedImage (stack sp) (behavior.regions args input)) := by
  refine ⟨?_, ?_⟩
  · intro address width ⟨widths, _, inside⟩
    refine ⟨widths, Or.inl fun byte low high => ?_⟩
    rcases inside with onStack | inSrc
    · left
      simp only [stack, StackRange.below, StackRange.contains] at onStack ⊢
      omega
    · right
      refine ⟨⟨⟨args.buf.toNat, args.bufLen⟩, true, true, true⟩, List.Mem.head _, rfl, ?_⟩
      simp only [Memmove.source, ByteRange.contains] at inSrc ⊢
      omega
  · intro address width ⟨widths, _, inside⟩
    refine ⟨widths, ?_⟩
    rcases inside with onStack | inDst
    · exact Or.inl onStack
    · right
      refine ⟨⟨⟨args.buf.toNat, args.bufLen⟩, true, true, true⟩, List.Mem.head _, rfl, ?_⟩
      simp only [Memmove.destination, ByteRange.contains] at inDst ⊢
      omega

theorem correct : CorrectCall behavior linkedImage 48 := by
  intro args input resume sp machine ⟨dom, hBind, mEntry⟩
  obtain ⟨hSrc4, hDst4, hCnt4, hSrcIn, hDstIn, _⟩ := dom
  obtain ⟨hBuf4, hLen, hSrcEq, hDstEq, hCntEq, hBufFits, hX10, hX11, hX12, hBytes⟩ := hBind
  let dst : Word := args.buf + BitVec.ofNat 32 args.dstOff
  let src : Word := args.buf + BitVec.ofNat 32 args.srcOff
  let count : Word := BitVec.ofNat 32 args.count
  have hCountNat : count.toNat = args.count := by
    change (BitVec.ofNat 32 args.count).toNat = args.count
    simp only [BitVec.toNat_ofNat]
    omega
  have hDstNat : dst.toNat = args.buf.toNat + args.dstOff := by
    change (args.buf + BitVec.ofNat 32 args.dstOff).toNat = args.buf.toNat + args.dstOff
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have hSrcNat : src.toNat = args.buf.toNat + args.srcOff := by
    change (args.buf + BitVec.ofNat 32 args.srcOff).toNat = args.buf.toNat + args.srcOff
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have regMem : (⟨⟨args.buf.toNat, args.bufLen⟩, true, true, true⟩ : CallerRegion) ∈
      behavior.regions args input := List.Mem.head _
  obtain ⟨hResDisj, hBufAcc⟩ := mEntry.allocations _ regMem rfl
  have hStackDisj := (mEntry.callerOwned _ regMem).2.1
  have hAligned : Memmove.Aligned dst src count := by
    unfold Memmove.Aligned; omega
  have hDstFits : Memmove.DestinationFits dst count := by
    unfold Memmove.DestinationFits; omega
  have hSrcFits : Memmove.SourceFits src count := by
    unfold Memmove.SourceFits; omega
  have hSrcPresent : ∀ offset < count.toNat, ∃ byte, machine.mem[src.toNat + offset]? = some byte := by
    intro offset inside
    have bound : args.srcOff + offset < input.bufBytes.length := by omega
    refine ⟨input.bufBytes[args.srcOff + offset]'bound, ?_⟩
    have eq := hBytes (args.srcOff + offset) bound
    rw [List.getElem?_eq_getElem bound] at eq
    simpa [hSrcNat, Nat.add_assoc] using eq
  have hSrcRead : Memmove.RangePermission machine (Memmove.source src count) false :=
    rangePermissionOfAccessible hBufAcc (by simp [Memmove.source]; omega)
  have hDstWrite : Memmove.RangePermission machine (Memmove.destination dst count) true :=
    rangePermissionOfAccessible hBufAcc (by simp [Memmove.destination]; omega)
  have hStackApartBuf : ∀ i < args.bufLen, ¬ (stack sp).contains (args.buf.toNat + i) 1 := by
    intro i inside inStack
    simp only [stack, StackRange.below, StackRange.contains] at inStack
    rcases hStackDisj with hEmpty | hStackEmpty | hBefore | hAfter
    · simp at hEmpty; omega
    · simp at hStackEmpty
    · simp at hBefore; omega
    · simp at hAfter; have := mEntry.call.stackFits; omega
  have hStackApartSrc : ∀ offset < count.toNat, ¬ (stack sp).contains (src.toNat + offset) 1 := by
    intro offset inside
    simpa [hSrcNat, Nat.add_assoc] using hStackApartBuf (args.srcOff + offset) (by omega)
  have hStackApartDst : ∀ offset < count.toNat, ¬ (stack sp).contains (dst.toNat + offset) 1 := by
    intro offset inside
    simpa [hDstNat, Nat.add_assoc] using hStackApartBuf (args.dstOff + offset) (by omega)
  have hCodeApart : ∀ byte, program.text 0x80000000 byte →
      ¬ (Memmove.destination dst count).contains byte 1 := by
    intro byte inText inDst
    have ⟨lo, hi⟩ := textInsideReserved inText
    have resDisj := hResDisj ⟨0x80000000, 0x66c⟩ (List.Mem.head _)
    simp only [Memmove.destination, ByteRange.contains] at inDst
    rcases resDisj with hE1 | hE2 | hBefore | hAfter
    · simp at hE1
    · simp at hE2; omega
    · simp at hBefore; omega
    · simp at hAfter; omega
  obtain ⟨steps, final, res, hA0, hMem, _⟩ :=
    call mEntry.call mEntry.multiply hX10 hX11 hX12 hAligned hDstFits hSrcFits
      hSrcPresent hSrcRead hDstWrite hStackApartSrc hStackApartDst hCodeApart
  have hRefines := policyRefinesCallPolicy (input := input) (sp := sp) (args := args) (dst := dst) (src := src)
    (count := count) (by omega) (by omega)
  have hWeak : CallResult (linkedImage.program.images linkedImage.entry) (stack sp)
      (callPolicy linkedImage (stack sp) (behavior.regions args input)) resume steps machine final :=
    { positive := res.positive
      trace := res.trace.weaken (fun _ h => h) ⟨Nat.le_refl _, Nat.le_refl _⟩ hRefines
        (fun img mem idx => mEntry.call.beforeResume mem idx)
      returnPC := res.returnPC
      returnNextPC := res.returnNextPC
      registers := res.registers }
  refine ⟨steps, final, hWeak, hA0, fun i inside => ?_⟩
  have h := hMem (args.buf.toNat + i) (hStackApartBuf i inside)
  rw [hCountNat] at h
  exact h

/-! ## `CoversDomain` via AG 3's C2–C4 abstractions -/

/-- Static image-only segment validity check for the 3-image `linkedImage`,
decided once via `image_segments_valid`. -/
private theorem imageSegmentsCheck : ImageSegmentsValid linkedImage linkedImage.reserved := by
  image_segments_valid

/-- Static image-only layout check (`resume = 0x2000`, `stackTop = 0x5000`,
`stackBytes = 48`), decided once via `image_layout`. -/
private theorem imageLayoutCheck : ImageLayout linkedImage 0x2000 0x5000 48 := by
  image_layout

/-- Concrete witness builder for any abstract `MoveWordsInput`, placing the
caller's owned buffer at `0x10000`. -/
private def witnessArgs (input : MoveWordsInput) : MoveWordsArgs where
  buf := 0x10000
  bufLen := input.bufBytes.length
  srcOff := input.srcOff
  dstOff := input.dstOff
  count := input.count

private def witnessInitial (input : MoveWordsInput) : Initial where
  image := linkedImage
  resume := 0x2000
  stackTop := 0x5000
  registers :=
    [ (10, 0x10000#32 + BitVec.ofNat 32 input.dstOff)
    , (11, 0x10000#32 + BitVec.ofNat 32 input.srcOff)
    , (12, BitVec.ofNat 32 input.count) ]
  memory := [⟨0x10000, input.bufBytes⟩]

private theorem witnessValid (input : MoveWordsInput) (hLen : input.bufBytes.length ≤ maxBufLen) :
    (witnessInitial input).valid = true := by
  apply (witnessInitial input).validOfSegments [Segment.bytes 0x10000 input.bufBytes]
    linkedImage.reserved
  · simp [witnessInitial, Segment.bytes]
  · simp [witnessInitial]
  · exact imageSegmentsCheck
  · intro seg mem
    rw [List.mem_singleton] at mem; subst mem
    exact Segment.bytesValid _ _
  · intro seg mem
    rw [List.mem_singleton] at mem; subst mem
    simp only [Segment.bytes, maxBufLen] at hLen ⊢
    omega
  · simp
  · intro outer hOuter seg hSeg
    simp only [linkedImage, List.mem_singleton] at hOuter hSeg
    subst hOuter; subst hSeg
    simp only [Segment.bytes, ByteRange.disjoint, maxBufLen] at hLen ⊢
    omega

private theorem witnessLayout (input : MoveWordsInput) (hLen : input.bufBytes.length ≤ maxBufLen) :
    (witnessInitial input).Layout 48 (behavior.regions (witnessArgs input) input) := by
  have hBuf : (0x10000 : Word).toNat = 0x10000 := by decide
  have hSp : (0x5000 : Word).toNat = 0x5000 := by decide
  apply Initial.Layout.ofParts (witnessValid input hLen) imageLayoutCheck
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro reg mem
    simp only [behavior, List.mem_singleton] at mem; subst mem
    simp only [witnessArgs, hBuf, maxBufLen] at hLen ⊢
    omega
  · intro reg mem
    simp only [behavior, List.mem_singleton] at mem; subst mem
    simp only [witnessArgs, witnessInitial, ByteRange.disjoint, hBuf, hSp]
    omega
  · intro reg mem _ res hRes
    simp only [behavior, witnessInitial, linkedImage, List.mem_singleton] at mem hRes
    subst mem; subst hRes
    simp only [witnessArgs, ByteRange.disjoint, hBuf, maxBufLen] at hLen ⊢
    omega
  · intro reg mem _ res hRes
    simp only [behavior, witnessInitial, linkedImage, List.mem_singleton] at mem hRes
    subst mem; subst hRes
    simp only [witnessArgs, ByteRange.disjoint, hBuf, maxBufLen] at hLen ⊢
    omega
  · simp [behavior, witnessArgs]

theorem coverage : CoversDomain behavior linkedImage 48 := by
  intro input dom
  have hLen : input.bufBytes.length ≤ maxBufLen := dom.2.2.2.2.2
  have hValid := witnessValid input hLen
  have hLayout := witnessLayout input hLen
  have hBuf : (0x10000 : Word).toNat = 0x10000 := by decide
  refine ⟨witnessArgs input, 0x2000, 0x5000, (witnessInitial input).machine, dom, ?_,
    (witnessInitial input).machineEntry hLayout⟩
  refine ⟨by simp [witnessArgs], rfl, rfl, rfl, rfl,
    by simp only [witnessArgs, hBuf, maxBufLen] at hLen ⊢; omega, ?_, ?_, ?_, ?_⟩
  · have h := (witnessInitial input).readRegister (index := 10) (by decide)
    rw [Initial.valueListed hValid (value := 0x10000#32 + BitVec.ofNat 32 input.dstOff)
      (by simp [witnessInitial])] at h
    exact readXReg_succ (reg := 10) |>.mp h
  · have h := (witnessInitial input).readRegister (index := 11) (by decide)
    rw [Initial.valueListed hValid (value := 0x10000#32 + BitVec.ofNat 32 input.srcOff)
      (by simp [witnessInitial])] at h
    exact readXReg_succ (reg := 11) |>.mp h
  · have h := (witnessInitial input).readRegister (index := 12) (by decide)
    rw [Initial.valueListed hValid (value := BitVec.ofNat 32 input.count)
      (by simp [witnessInitial])] at h
    exact readXReg_succ (reg := 12) |>.mp h
  · intro i inside
    have hMem : (⟨0x10000, input.bufBytes⟩ : MemoryBlock) ∈ (witnessInitial input).blocks :=
      List.mem_append_right _ (List.Mem.head _)
    have hByte := (witnessInitial input).blockByte hValid hMem (index := i)
      (value := input.bufBytes[i]'inside) (List.getElem?_eq_getElem inside)
    have hSync : (witnessInitial input).machine.mem = (witnessInitial input).frame.mem :=
      syncMem _
    rw [hSync, List.getElem?_eq_getElem inside]
    simpa [witnessArgs, hBuf] using hByte

/-! ## Complete `VerifiedCall` certificate and concrete overlap witnesses -/

theorem verified : VerifiedCall behavior linkedImage 48 where
  budget := Nat.le_refl 48
  boundedBudget := by decide
  correct := correct
  inhabited := ⟨⟨[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88], 0, 4, 4⟩, by
    unfold behavior maxBufLen; decide⟩
  coverage := coverage

/-- Concrete overlapping witness: backward overlap (`srcOff = 0`, `dstOff = 4`,
`count = 8` on a 12-byte buffer). -/
theorem overlapBackwardWitness :
    let input : MoveWordsInput :=
      ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], 0, 4, 8⟩
    ∃ args resume sp machine steps final,
      Admissible behavior linkedImage 48 args input resume sp machine ∧
      CallResult (linkedImage.program.images linkedImage.entry) (StackRange.below sp 48)
        (callPolicy linkedImage (StackRange.below sp 48) (behavior.regions args input))
        resume steps machine final ∧
      behavior.post args input machine final := by
  intro input
  have dom : behavior.domain input := by unfold behavior maxBufLen; decide
  obtain ⟨args, resume, sp, machine, adm⟩ := verified.coverage input dom
  obtain ⟨steps, final, res, post⟩ := verified.correct args input resume sp machine adm
  exact ⟨args, resume, sp, machine, steps, final, adm, res, post⟩

end HelperExperiments.MoveWords
