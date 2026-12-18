import Riscfree.RV32.CallContract
import Riscfree.FixedElf
import Riscfree.RV32.ConcreteWitness
import Riscfree.RV32.FirstReturn
import Riscfree.RV32.DecodeFast
import Riscfree.RV32.Entry
import Riscfree.RV32.WordCalls

/-!
# Verified regression example: statically allocated caller-owned storage

Demonstrates a complete `VerifiedCall` certificate for a 4-instruction RV32IM
routine (`add_to_word`: `lw a2, 0(a0); add a2, a2, a1; sw a2, 0(a0); ret`)
operating on caller-owned mutable storage inside an ELF writable static segment
(`.data`/`.bss`), together with negative theorems showing that impermissible
overlaps with protected memory (`.text`, `.rodata`) and stack overlaps with
writable static memory remain inadmissible.
-/

namespace Riscfree.RV32.StaticStorage

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32 Riscfree.RV32.Concrete

/-- Four-instruction RV32I routine:
  0: `lw a2, 0(a0)`
  4: `add a2, a2, a1`
  8: `sw a2, 0(a0)`
 12: `ret` (`jalr x0, 0(ra)`) -/
def instructions : Code :=
  [ (0x00052603#32, .LOAD (0#12, .Regidx 10, .Regidx 12, false, 4))
  , (0x00b60633#32, .RTYPE (.Regidx 11, .Regidx 12, .Regidx 12, .ADD))
  , (0x00c52023#32, .STORE (0#12, .Regidx 12, .Regidx 10, 4))
  , (0x00008067#32, .JALR (0#12, .Regidx 1, .Regidx 0)) ]

theorem linkedWordsDecode : TableDecodes instructions := by
  intro state privilege landingPad misa misaRead multiply
  decode_table_fast instructions [privilege, landingPad, misaRead, multiply]

def program : Program := ⟨instructions, []⟩

theorem programDecodes : ProgramDecodes program :=
  ⟨linkedWordsDecode, by simp [program]⟩

/-- Protected `.text` (`R E`) and `.rodata` (`R`) ranges. -/
def textRange : ByteRange := ⟨0x80000000, 0x100⟩
def rodataRange : ByteRange := ⟨0x80001000, 0x40⟩

/-- Writable static `.data` (`0x80002000..0x80002080`) + `.bss`
(`0x80002080..0x80002100`) segment (`R W`). -/
def writableStaticRange : ByteRange := ⟨0x80002000, 0x100⟩

def staticImage : ExecutableImage where
  entry := 0x80000000#32
  program := program
  constants := none
  reserved := [textRange, rodataRange]
  writableStatic := [writableStaticRange]

structure Arguments where
  ptr : BitVec 32

/-- Caller-owned 4-byte mutable cell. May lie in `.data`/`.bss` or other RAM. -/
def cellRegions (args : Arguments) : List CallerRegion :=
  [⟨⟨args.ptr.toNat, 4⟩, true, true, true⟩]

def Spec : Behavior Arguments (BitVec 32 × BitVec 32) where
  stackBudget := 0
  domain := fun _ => True
  regions args _ := cellRegions args
  bind := fun machine args input =>
    machine.regs.get? Register.x10 = some args.ptr ∧
    machine.regs.get? Register.x11 = some input.2 ∧
    args.ptr.toNat % 4 = 0 ∧
    WordAt machine.mem args.ptr.toNat input.1
  post := fun args input _ final =>
    WordAt final.mem args.ptr.toNat (input.1 + input.2)

/-! ## Execution proof -/

private structure Snap where
  pc : BitVec 32
  a0 : BitVec 32
  a1 : BitVec 32
  a2 : BitVec 32

private instance : RegisterView Snap where
  tracked := [10, 11, 12]
  distinct := by decide
  nonzero := by decide
  pc s := s.pc
  value s index :=
    if index = 10 then s.a0 else if index = 11 then s.a1 else if index = 12 then s.a2 else 0

private theorem viewPc (s : Snap) : RegisterView.pc s = s.pc := rfl

private theorem spWithinSync {base sp : BitVec 32} {frame : Machine}
    (hSp : frame.regs.get? Register.x2 = some sp) (s : Snap) :
    (StackRange.below sp 0).spWithin (sync base frame s) := by
  have h : (sync base frame s).regs.get? Register.x2 = some sp := by
    rw [← readReg_succ]
    exact syncReadFrame s _ (by decide) (by decide) (by decide) (readReg_succ.mpr hSp)
  exact StackRange.spAtTop h

private theorem correct : CorrectCall Spec staticImage 0 := by
  intro args input resume sp machine ⟨_, ⟨hA0, hA1, hAlign, hWord⟩, mEntry⟩
  have hRegMem : (⟨⟨args.ptr.toNat, 4⟩, true, true, true⟩ : CallerRegion) ∈ Spec.regions args input :=
    List.mem_singleton_self _
  have hAcc : (⟨args.ptr.toNat, 4⟩ : ByteRange).Accessible machine :=
    (mEntry.allocations _ hRegMem rfl).2
  have hPma := hAcc args.ptr.toNat 4 (by decide) hAlign ⟨by decide, Nat.le_refl _, Nat.le_refl _⟩
  obtain ⟨regions, region, hReadPma, hMatch, hReadable, hWritable⟩ := hPma
  have hPhys : args.ptr.setWidth 34 = BitVec.ofNat 34 args.ptr.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [← hPhys] at hMatch
  have hPmaGet : machine.regs.get? Register.pma_regions = some regions := readReg_succ.mp hReadPma
  have hDisjText : textRange.disjoint ⟨args.ptr.toNat, 4⟩ :=
    (mEntry.allocations _ hRegMem rfl).1 textRange (by simp [staticImage])
  let stack := StackRange.below sp 0
  let policy := callPolicy staticImage stack (Spec.regions args input)
  have hPolicyRead : policy.read args.ptr.toNat 4 := by
    refine ⟨by decide, Or.inl fun byte hLo hHi => Or.inr ⟨_, hRegMem, rfl, ?_⟩⟩
    exact ⟨by decide, hLo, by dsimp; omega⟩
  have hPolicyWrite : policy.write args.ptr.toNat 4 :=
    ⟨by decide, Or.inr ⟨_, hRegMem, rfl, ⟨by decide, Nat.le_refl _, Nat.le_refl _⟩⟩⟩
  have hOnlyPtrRead : ∀ addr : BitVec 32, policy.read addr.toNat 4 → addr = args.ptr := by
    intro addr hAllow
    rcases hAllow.2 with hBytes | ⟨data, hData, _⟩
    · have hAt0 := hBytes addr.toNat (Nat.le_refl _) (by omega)
      have hAt3 := hBytes (addr.toNat + 3) (by omega) (by omega)
      rcases hAt0 with hS | ⟨r, hR, _, hIn0⟩
      · exfalso; simp [stack, StackRange.below, StackRange.contains] at hS; omega
      · rcases hAt3 with hS | ⟨r', hR', _, hIn3⟩
        · exfalso; simp [stack, StackRange.below, StackRange.contains] at hS; omega
        · simp [Spec, cellRegions] at hR hR'; subst hR; subst hR'
          exact BitVec.eq_of_toNat_eq (by
            have := hIn0.2.1; have := hIn3.2.2; dsimp at *; omega)
    · simp [staticImage] at hData
  have hOnlyPtrWrite : ∀ addr, policy.write addr 4 → addr = args.ptr.toNat := by
    intro addr hAllow
    rcases hAllow.2 with hS | ⟨r, hR, _, hIn⟩
    · exfalso; simp [stack, StackRange.below, StackRange.contains] at hS; omega
    · simp [Spec, cellRegions] at hR; subst hR
      have := hIn.2.1; have := hIn.2.2; dsimp at *; omega
  let ctx : WordContext ⟨staticImage.entry, instructions⟩ policy resume machine :=
    { mode := mEntry.call.mode
      multiply := mEntry.multiply
      loaded := mEntry.call.loaded _ (Program.mainMember program staticImage.entry)
      decodeWords := linkedWordsDecode
      uncompressed := by decide
      stopOutside := fun index => mEntry.call.beforeResume (Program.mainMember program staticImage.entry) index
      readable := fun addr hAllow => by
        rw [hOnlyPtrRead addr hAllow]
        exact ⟨regions, region, hPmaGet, hMatch, hReadable, hAlign⟩
      writable := fun addr hAllow => by
        have hEq : addr = args.ptr := BitVec.eq_of_toNat_eq (hOnlyPtrWrite addr.toNat hAllow)
        rw [hEq]
        exact ⟨regions, region, hPmaGet, hMatch, hWritable, hAlign⟩
      immutable := fun addr hAllow byte hLo hHi => by
        rw [hOnlyPtrWrite addr hAllow]
        simp only [ByteRange.disjoint, textRange] at hDisjText
        change 0x80000000 ≤ byte at hLo
        change byte < 0x80000000 + 16 at hHi
        rcases hDisjText with h | h | h | h <;> omega }
  obtain ⟨a2Init, hA2⟩ := mEntry.call.registers ⟨12, by decide⟩ (by decide)
  let s0 : Snap := ⟨0#32, args.ptr, input.2, a2Init⟩
  let s1 : Snap := { s0 with pc := 4#32, a2 := input.1 }
  let s2 : Snap := { s1 with pc := 8#32, a2 := input.1 + input.2 }
  let s3 : Snap := { s2 with pc := 12#32 }
  let s4 : Snap := { s3 with pc := resume - staticImage.entry }
  have hSync0 : sync staticImage.entry machine s0 = machine := by
    apply syncSelf (base := staticImage.entry) (frame := machine) (state := s0)
    · intro index member
      simp only [RegisterView.tracked, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact readReg_succ.mpr hA0
      · exact readReg_succ.mpr hA1
      · exact readReg_succ.mpr hA2
    · simpa [s0, viewPc] using mEntry.call.pc
    · simpa [s0, viewPc] using mEntry.call.nextPC
  have hStep1 := ctx.lw (range := stack) (state := s0) (next := s1) (pointer := args.ptr)
    (value := input.1) ⟨0, by decide⟩ rfl rfl (syncRead s0 (index := 10) (by decide))
    (by simpa [BitVec.add_zero] using hPolicyRead) (by simpa [BitVec.add_zero] using hWord)
    (by decide) (by advance [viewPc]) (spWithinSync mEntry.call.sp s0) (spWithinSync mEntry.call.sp s1)
  have hStep2 : LinkedTrace [⟨staticImage.entry, instructions⟩] stack policy resume 1
      (sync staticImage.entry machine s1) (sync staticImage.entry machine s2) := by
    obtain ⟨hF, hD⟩ := ctx.fetched s1 ⟨1, by decide⟩ rfl
    exact ctx.pureOne ⟨1, by decide⟩ rfl
      (Step.add hF hD (syncRead s1 (index := 12) (by decide)) (syncRead s1 (index := 11) (by decide))
        (by decide) (by advance [viewPc]))
      (spWithinSync mEntry.call.sp s1) (spWithinSync mEntry.call.sp s2) rfl
  have hStep3 := ctx.sw (range := stack) (state := s2) (next := s3) (pointer := args.ptr)
    (value := input.1 + input.2) ⟨2, by decide⟩ rfl rfl
    (syncRead s2 (index := 10) (by decide)) (syncRead s2 (index := 12) (by decide))
    (by simpa [BitVec.add_zero] using hPolicyWrite) (by advance [viewPc])
    (spWithinSync mEntry.call.sp s2) (spWithinSync mEntry.call.sp s3)
  have hStep3' : LinkedTrace [⟨staticImage.entry, instructions⟩] stack policy resume 1
      (sync staticImage.entry machine s2)
      (sync staticImage.entry (setWord machine args.ptr.toNat (input.1 + input.2)) s3) := by
    simpa [BitVec.add_zero] using hStep3
  let ctxAfter := ctx.afterStore (input.1 + input.2) hPolicyWrite
  have hStep4 := ctxAfter.ret (range := stack) (state := s3) (next := s4)
    ⟨3, by decide⟩ rfl rfl (by decide)
    (by advance [viewPc]) (spWithinSync mEntry.call.sp s3) (spWithinSync mEntry.call.sp s4)
  have hTrace := ((hStep1.append hStep2).append hStep3').append hStep4
  rw [hSync0] at hTrace
  refine ⟨4, sync staticImage.entry (setWord machine args.ptr.toNat (input.1 + input.2)) s4, ?_, ?_⟩
  · refine ⟨by decide, hTrace, ?_, ?_, ?_⟩
    · simpa [s4, viewPc] using (readReg_succ.mp (syncReadPC (base := staticImage.entry)
        (frame := setWord machine args.ptr.toNat (input.1 + input.2)) s4))
    · simpa [s4, viewPc] using (syncNextPC (base := staticImage.entry)
        (frame := setWord machine args.ptr.toNat (input.1 + input.2)) s4)
    · intro reg hNotClob
      have hNotPC : reg ≠ Register.PC := fun h => hNotClob (h ▸ by decide)
      have hNotNext : reg ≠ Register.nextPC := fun h => hNotClob (h ▸ by decide)
      exact syncFrame (base := staticImage.entry)
        (frame := setWord machine args.ptr.toNat (input.1 + input.2)) s4 reg hNotPC hNotNext (by
          intro index hTracked
          simp only [RegisterView.tracked, List.mem_cons, List.not_mem_nil, or_false] at hTracked
          rcases hTracked with rfl | rfl | rfl <;> intro hEq <;> subst hEq <;>
            exact hNotClob (by decide))
  · simpa [Spec, syncMem, setWord] using wordAtStore machine.mem args.ptr.toNat (input.1 + input.2)

/-! ## Concrete witnesses in `.data` and `.bss` (and full `CoversDomain`) -/

/-- Witness placing the caller-owned mutable cell inside `.data` (`0x80002010`),
with arbitrary runtime-modified value `input.1` and delta `input.2`. -/
def dataWitness (input : BitVec 32 × BitVec 32) : Initial where
  image := staticImage
  registers := [(10, 0x80002010#32), (11, input.2)]
  memory := MemoryBlock.words 0x80002010 [input.1]

/-- Witness placing the caller-owned mutable cell inside `.bss` (`0x80002090`),
whose contents may have changed from zero to arbitrary `input.1`. -/
def bssWitness (input : BitVec 32 × BitVec 32) : Initial where
  image := staticImage
  registers := [(10, 0x80002090#32), (11, input.2)]
  memory := MemoryBlock.words 0x80002090 [input.1]

theorem dataWitnessImageChecks : ImageLayout staticImage 0x2000#32 0x5000#32 0 := by
  image_layout

theorem dataWitnessSegmentsCheck : ImageSegmentsValid staticImage staticImage.reserved := by
  image_segments_valid

theorem dataWitnessValid (input : BitVec 32 × BitVec 32) : (dataWitness input).valid = true := by
  refine (dataWitness input).validOfSegments [Segment.words 0x80002010 [input.1]]
    staticImage.reserved (by simp [dataWitness, Segment.words]) rfl
    dataWitnessSegmentsCheck ?_ ?_ ?_ ?_
  · intro seg hMem; simp at hMem; subst hMem; exact Segment.wordsValid _ _
  · intro seg hMem; simp at hMem; subst hMem; simp [Segment.words]
  · exact List.pairwise_singleton _ _
  · intro res hRes seg hMem
    simp only [List.mem_singleton] at hMem; subst hMem
    simp only [staticImage, List.mem_cons, List.not_mem_nil, or_false] at hRes
    rcases hRes with rfl | rfl <;> simp [ByteRange.disjoint, textRange, rodataRange, Segment.words]

theorem dataWitnessAdmissible (input : BitVec 32 × BitVec 32) :
    Admissible Spec staticImage 0 ⟨0x80002010#32⟩ input 0x2000#32 0x5000#32
      (dataWitness input).machine := by
  have hLayout : (dataWitness input).Layout 0 (Spec.regions ⟨0x80002010#32⟩ input) := by
    refine .ofParts (dataWitnessValid input) dataWitnessImageChecks ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hR; simp [Spec, cellRegions] at hR; subst hR; decide
    · intro r hR; simp [Spec, cellRegions] at hR; subst hR; simp [ByteRange.disjoint, dataWitness]
    · intro r hR _ res hRes
      simp [Spec, cellRegions] at hR; subst hR
      simp only [dataWitness, staticImage, List.mem_cons, List.not_mem_nil, or_false] at hRes
      rcases hRes with rfl | rfl <;> simp [ByteRange.disjoint, textRange, rodataRange]
    · intro r hR _ res hRes
      simp [Spec, cellRegions] at hR; subst hR
      simp only [dataWitness, staticImage, List.mem_cons, List.not_mem_nil, or_false] at hRes
      rcases hRes with rfl | rfl <;> simp [ByteRange.disjoint, textRange, rodataRange]
    · simp [Spec, cellRegions]
  refine ⟨trivial, ⟨by initial_register, by initial_register, by decide, ?_⟩,
    (dataWitness input).machineEntry hLayout⟩
  have hMem : MemoryBlock.word 0x80002010 input.1 ∈ (dataWitness input).blocks := by
    simp [Initial.blocks, dataWitness, MemoryBlock.words]
  exact (dataWitness input).wordAt (dataWitnessValid input) hMem

theorem bssWitnessValid (input : BitVec 32 × BitVec 32) : (bssWitness input).valid = true := by
  refine (bssWitness input).validOfSegments [Segment.words 0x80002090 [input.1]]
    staticImage.reserved (by simp [bssWitness, Segment.words]) rfl
    dataWitnessSegmentsCheck ?_ ?_ ?_ ?_
  · intro seg hMem; simp at hMem; subst hMem; exact Segment.wordsValid _ _
  · intro seg hMem; simp at hMem; subst hMem; simp [Segment.words]
  · exact List.pairwise_singleton _ _
  · intro res hRes seg hMem
    simp only [List.mem_singleton] at hMem; subst hMem
    simp only [staticImage, List.mem_cons, List.not_mem_nil, or_false] at hRes
    rcases hRes with rfl | rfl <;> simp [ByteRange.disjoint, textRange, rodataRange, Segment.words]

theorem bssWitnessAdmissible (input : BitVec 32 × BitVec 32) :
    Admissible Spec staticImage 0 ⟨0x80002090#32⟩ input 0x2000#32 0x5000#32
      (bssWitness input).machine := by
  have hLayout : (bssWitness input).Layout 0 (Spec.regions ⟨0x80002090#32⟩ input) := by
    refine .ofParts (bssWitnessValid input) dataWitnessImageChecks ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hR; simp [Spec, cellRegions] at hR; subst hR; decide
    · intro r hR; simp [Spec, cellRegions] at hR; subst hR; simp [ByteRange.disjoint, bssWitness]
    · intro r hR _ res hRes
      simp [Spec, cellRegions] at hR; subst hR
      simp only [bssWitness, staticImage, List.mem_cons, List.not_mem_nil, or_false] at hRes
      rcases hRes with rfl | rfl <;> simp [ByteRange.disjoint, textRange, rodataRange]
    · intro r hR _ res hRes
      simp [Spec, cellRegions] at hR; subst hR
      simp only [bssWitness, staticImage, List.mem_cons, List.not_mem_nil, or_false] at hRes
      rcases hRes with rfl | rfl <;> simp [ByteRange.disjoint, textRange, rodataRange]
    · simp [Spec, cellRegions]
  refine ⟨trivial, ⟨by initial_register, by initial_register, by decide, ?_⟩,
    (bssWitness input).machineEntry hLayout⟩
  have hMem : MemoryBlock.word 0x80002090 input.1 ∈ (bssWitness input).blocks := by
    simp [Initial.blocks, bssWitness, MemoryBlock.words]
  exact (bssWitness input).wordAt (bssWitnessValid input) hMem

/-- Complete `VerifiedCall` certificate with full input coverage realized
directly in statically allocated `.data` storage. -/
theorem addToWordVerified : VerifiedCall Spec staticImage 0 where
  budget := Nat.le_refl 0
  boundedBudget := by unfold maxStackBudget; decide
  correct := correct
  inhabited := ⟨(0#32, 0#32), trivial⟩
  coverage := fun input _ =>
    ⟨⟨0x80002010#32⟩, 0x2000#32, 0x5000#32, (dataWitness input).machine,
      dataWitnessAdmissible input⟩

theorem addToWordObserved {args : Arguments} {input : BitVec 32 × BitVec 32}
    {resume sp : BitVec 32} {count : Nat} {entry final : Machine}
    (admissible : Admissible Spec staticImage 0 args input resume sp entry)
    (observed : FirstReturn resume count entry final) :
    WordAt final.mem args.ptr.toNat (input.1 + input.2) :=
  (addToWordVerified.correct.observed admissible observed).2

/-! ## Negative tests: protected memory & stack separation remain enforced -/

theorem rejectsOwnedInText (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry staticImage resume 0x5000#32 64
      [{ range := ⟨0x80000000, 4⟩, read := true, write := true, owned := true }] machine := by
  intro entry
  have apart := (entry.allocations _ (List.mem_singleton_self _) rfl).1 textRange (by simp [staticImage])
  exact (by unfold ByteRange.disjoint textRange; decide : ¬ textRange.disjoint ⟨0x80000000, 4⟩) apart

theorem rejectsOwnedInRodata (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry staticImage resume 0x5000#32 64
      [{ range := ⟨0x80001000, 4⟩, read := false, write := false, owned := true }] machine := by
  intro entry
  have apart := (entry.allocations _ (List.mem_singleton_self _) rfl).1 rodataRange (by simp [staticImage])
  exact (by unfold ByteRange.disjoint rodataRange; decide : ¬ rodataRange.disjoint ⟨0x80001000, 4⟩) apart

theorem rejectsWriteInRodata (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry staticImage resume 0x5000#32 64
      [{ range := ⟨0x80001000, 4⟩, read := true, write := true, owned := false }] machine := by
  intro entry
  have apart := (entry.callerOwned _ (List.mem_singleton_self _)).2.2 rfl rodataRange (by simp [staticImage])
  exact (by unfold ByteRange.disjoint rodataRange; decide : ¬ rodataRange.disjoint ⟨0x80001000, 4⟩) apart

theorem rejectsStackInWritableStatic (resume : BitVec 32) (machine : Machine) :
    ¬ MachineEntry staticImage resume 0x80002040#32 64 [] machine := by
  intro entry
  have apart := entry.stackOwned writableStaticRange
    (by simp [staticImage, ExecutableImage.allLoadRanges])
  exact (by unfold ByteRange.disjoint writableStaticRange; decide :
    ¬ writableStaticRange.disjoint ⟨(0x80002040#32).toNat - 64, 64⟩) apart

theorem rejectsUnrelatedStaticWrite :
    ¬ (callPolicy staticImage (StackRange.below 0x5000#32 64) (cellRegions ⟨0x80002010#32⟩)).write
      0x80002020 4 := by
  rintro ⟨_, onStack | ⟨region, member, _, inside⟩⟩
  · exact (by unfold StackRange.below StackRange.contains; decide :
      ¬ (StackRange.below 0x5000#32 64).contains 0x80002020 4) onStack
  · simp [cellRegions] at member
    subst region
    exact (by unfold ByteRange.contains; decide :
      ¬ (⟨(0x80002010#32).toNat, 4⟩ : ByteRange).contains 0x80002020 4) inside

/-! ## ELF segment flag classification checks (`FixedElf`) -/

theorem elfFlagsRWIsWritableStatic :
    isWritableStaticFlags (parseLoadFlags ["RW"]) = true := by decide

theorem elfFlagsREIsProtected :
    isWritableStaticFlags (parseLoadFlags ["R", "E"]) = false := by decide

theorem elfFlagsRIsProtected :
    isWritableStaticFlags (parseLoadFlags ["R"]) = false := by decide

theorem elfFlagsRWEIsRejected :
    isWritableExecutable (parseLoadFlags ["RWE"]) = true := by decide

theorem elfFlagsWEIsRejected :
    isWritableExecutable (parseLoadFlags ["WE"]) = true := by decide

theorem elfRejectsGnuRelro :
    isForbiddenProgramHeader "GNU_RELRO" = true := by decide

theorem elfRejectsDynamic :
    isForbiddenProgramHeader "DYNAMIC" = true := by decide

theorem elfRejectsInterp :
    isForbiddenProgramHeader "INTERP" = true := by decide

private def cleanLoads : List LoadSegment :=
  [ { address := 0x80000000, size := 0x1000, offset := 0x1000, fileSize := 0x1000, flags := ['R', 'E'] }
  , { address := 0x80001000, size := 0x0400, offset := 0x2000, fileSize := 0x0400, flags := ['R'] }
  , { address := 0x80002000, size := 0x0200, offset := 0x2400, fileSize := 0x0080, flags := ['R', 'W'] } ]

private def cleanSections : List AllocSection :=
  [ { name := ".text", range := ⟨0x80000000, 0x1000⟩, writable := false, executable := true }
  , { name := ".rodata", range := ⟨0x80001000, 0x0400⟩, writable := false, executable := false }
  , { name := ".data", range := ⟨0x80002000, 0x0080⟩, writable := true, executable := false }
  , { name := ".bss", range := ⟨0x80002080, 0x0180⟩, writable := true, executable := false } ]

theorem elfAcceptsCleanStaticLayout :
    validateLoadLayout cleanLoads cleanSections =
      .ok ([⟨0x80000000, 0x1000⟩, ⟨0x80001000, 0x0400⟩], [⟨0x80002000, 0x0200⟩]) := rfl

theorem elfRejectsRodataInWritableLoad :
    (validateLoadLayout cleanLoads
      (cleanSections ++
        [{ name := ".rodata.str", range := ⟨0x80002040, 0x20⟩, writable := false, executable := false }])).isOk = false := by
  decide

theorem elfRejectsOverlappingProtectedAndWritableLoad :
    (validateLoadLayout
      [ { address := 0x80001000, size := 0x1000, offset := 0x1000, fileSize := 0x1000, flags := ['R'] }
      , { address := 0x80001800, size := 0x1000, offset := 0x2000, fileSize := 0x0800, flags := ['R', 'W'] } ]
      []).isOk = false := by
  decide

theorem elfRejectsIdenticalProtectedAndWritableLoad :
    (validateLoadLayout
      [ { address := 0x80000000, size := 0x1000, offset := 0x1000, fileSize := 0x1000, flags := ['R', 'E'] }
      , { address := 0x80000000, size := 0x1000, offset := 0x1000, fileSize := 0x1000, flags := ['R', 'W'] } ]
      []).isOk = false := by
  decide

theorem elfRejectsOverlappingWritableLoads :
    (validateLoadLayout
      [ { address := 0x80002000, size := 0x0200, offset := 0x2000, fileSize := 0x0100, flags := ['R', 'W'] }
      , { address := 0x80002100, size := 0x0200, offset := 0x2100, fileSize := 0x0100, flags := ['R', 'W'] } ]
      []).isOk = false := by
  decide

theorem elfRejectsWritableExecutableLoad :
    (validateLoadLayout
      [{ address := 0x80000000, size := 0x1000, offset := 0x1000, fileSize := 0x1000, flags := ['R', 'W', 'E'] }]
      []).isOk = false := by
  decide

theorem elfRejectsUnsupportedLoadFlags :
    (validateLoadLayout
      [{ address := 0x80002000, size := 0x0200, offset := 0x2000, fileSize := 0x0100, flags := ['W'] }]
      []).isOk = false := by
  decide

theorem elfRejectsWritableExecutableSection :
    (validateLoadLayout cleanLoads
      (cleanSections ++
        [{ name := ".text.rw", range := ⟨0x80002040, 0x20⟩, writable := true, executable := true }])).isOk = false := by
  decide

end Riscfree.RV32.StaticStorage
