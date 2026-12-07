import HelperExperiments.CallerGlue
import HelperExperiments.MoveWords.Code
import Helpers.Memmove.Certificate

/-!
# Synthetic caller `move_words` citing the `memmove` certificate (Step 5 Part 1)

Experiment only: measures what one call site costs using only non-trap
`proof/Riscfree` building blocks, with no new shared infrastructure inside
`proof/Riscfree`.

Sections are labeled with the three-way classification requested by Chat 1:
- `[Routine-specific]`: code and proof specific to `move_words`.
- `[Certificate adaptation]`: lines spent matching `Helpers.Memmove.call`'s
  interface and combining its postcondition with the caller's stack frame.
(Generic caller-side glue lives in `HelperExperiments.CallerGlue`.)
-/

namespace HelperExperiments.MoveWords

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree Riscfree.RV32 Riscfree.Helpers HelperExperiments.CallerGlue

abbrev Word := BitVec 32

/-! ## [Routine-specific] Images, stack, policy, and register snapshots -/

/-- The caller's own linked image at `base`. -/
def callerImage (base : Word) : LinkedImage := ⟨base, caller⟩

/-- The caller's 48-byte stack: 16 bytes for `move_words` plus 32 for `memmove`. -/
def stack (sp : Word) : StackRange := StackRange.below sp 48

/-- The caller's access policy: naturally aligned reads of the 48-byte stack or
source, and writes of the 48-byte stack or destination. -/
def policy (sp dst src count : Word) : AccessPolicy :=
  ⟨fun address width => width ∈ [1, 2, 4] ∧ address % width = 0 ∧
      ((stack sp).contains address width ∨ (Memmove.source src count).contains address width),
    fun address width => width ∈ [1, 2, 4] ∧ address % width = 0 ∧
      ((stack sp).contains address width ∨ (Memmove.destination dst count).contains address width)⟩

theorem callerUncompressed :
    ∀ entry ∈ caller, isRVC (entry.1.extractLsb' 0 16) = false := by
  decide +kernel

/-- Snapshot tracking `ra` (`x1`) and `sp` (`x2`) across the caller's prologue,
call setup, and epilogue `lw`/`addi`. -/
structure CallerView where
  pc : Word
  ra : Word
  sp : Word

instance : RegisterView CallerView where
  tracked := [1, 2]
  pc := fun s => s.pc
  value := fun s r => if r = 1 then s.ra else s.sp
  distinct := by decide
  nonzero := by decide

/-- Snapshot tracking only `sp` (`x2`) so `WordContext.ret` sees `1 ∉ tracked`. -/
structure RetView where
  pc : Word
  sp : Word

instance : RegisterView RetView where
  tracked := [2]
  pc := fun s => s.pc
  value := fun s _ => s.sp
  distinct := by decide
  nonzero := by decide

private theorem callerSpWithin {base : Word} {frame : Machine} {range : StackRange}
    (s : CallerView) (low : range.low ≤ s.sp.toNat) (high : s.sp.toNat ≤ range.high) :
    range.spWithin (sync base frame s) :=
  ⟨s.sp, readXReg_succ (reg := 2) |>.mp (syncRead s (index := 2) (by decide)), low, high⟩

private theorem retSpWithin {base : Word} {frame : Machine} {range : StackRange}
    (s : RetView) (low : range.low ≤ s.sp.toNat) (high : s.sp.toNat ≤ range.high) :
    range.spWithin (sync base frame s) :=
  ⟨s.sp, readXReg_succ (reg := 2) |>.mp (syncRead s (index := 2) (by decide)), low, high⟩

/-- Drop `ra` from `CallerView` once `ra` matches the base machine's `x1`. -/
private theorem callerToRet (base : Word) (frame : Machine) (pc ra sp : Word)
    (raAt : frame.regs.get? Register.x1 = some ra) :
    sync base frame ({ pc := pc, ra := ra, sp := sp } : CallerView) =
      sync base frame ({ pc := pc, sp := sp } : RetView) := by
  apply machineEqOfRegs
  · intro key
    by_cases hpc : key = Register.PC
    · subst hpc
      exact (readReg_succ.mp (syncReadPC (base := base) (frame := frame) ({ pc := pc, ra := ra, sp := sp } : CallerView))).trans
        (readReg_succ.mp (syncReadPC (base := base) (frame := frame) ({ pc := pc, sp := sp } : RetView))).symm
    by_cases hnpc : key = Register.nextPC
    · subst hnpc
      exact (syncNextPC base frame ({ pc := pc, ra := ra, sp := sp } : CallerView)).trans
        (syncNextPC base frame ({ pc := pc, sp := sp } : RetView)).symm
    by_cases hx1 : key = Register.x1
    · subst hx1
      have left := readXReg_succ (reg := 1) |>.mp
        (syncRead (base := base) (frame := frame) ({ pc := pc, ra := ra, sp := sp } : CallerView)
          (index := 1) (by decide))
      have right : (sync base frame ({ pc := pc, sp := sp } : RetView)).regs.get? Register.x1 =
          frame.regs.get? Register.x1 :=
        syncFrame ({ pc := pc, sp := sp } : RetView) Register.x1 (by decide) (by decide)
          (by intro idx mem; simp [tracked] at mem; subst mem; decide)
      exact left.trans (raAt.symm.trans right.symm)
    by_cases hx2 : key = Register.x2
    · subst hx2
      have left := readXReg_succ (reg := 2) |>.mp
        (syncRead (base := base) (frame := frame) ({ pc := pc, ra := ra, sp := sp } : CallerView)
          (index := 2) (by decide))
      have right := readXReg_succ (reg := 2) |>.mp
        (syncRead (base := base) (frame := frame) ({ pc := pc, sp := sp } : RetView)
          (index := 2) (by decide))
      exact left.trans right.symm
    have left := syncFrame (base := base) (frame := frame)
      ({ pc := pc, ra := ra, sp := sp } : CallerView) key hpc hnpc (by
        intro idx mem
        simp [tracked] at mem
        rcases mem with rfl | rfl
        · exact fun eq => hx1 eq.symm
        · exact fun eq => hx2 eq.symm)
    have right := syncFrame (base := base) (frame := frame)
      ({ pc := pc, sp := sp } : RetView) key hpc hnpc (by
        intro idx mem
        simp [tracked] at mem
        subst mem
        exact fun eq => hx2 eq.symm)
    exact left.trans right.symm
  · rfl
  · rfl
  · rfl
  · rfl

/-- Build `WordContext` for `move_words` from its `CallEntry` and range
permissions. -/
private theorem callerWordContext {base resume sp dst src count : Word} {machine : Machine}
    (entry : CallEntry program base resume sp 48 machine)
    (multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1)
    (sourceReadable : Memmove.RangePermission machine (Memmove.source src count) false)
    (destinationWritable : Memmove.RangePermission machine (Memmove.destination dst count) true)
    (codeApart : ∀ byte, program.text base byte → ¬ (Memmove.destination dst count).contains byte 1) :
    WordContext (callerImage base) (policy sp dst src count) resume machine where
  mode := entry.mode
  multiply := multiply
  loaded := entry.loaded (callerImage base) (Program.mainMember program base)
  decodeWords := callerDecodes
  uncompressed := callerUncompressed
  stopOutside := entry.beforeResume (Program.mainMember program base)
  readable := by
    intro address ⟨widths, aligned, inside⟩
    rcases inside with onStack | inSrc
    · obtain ⟨regions, region, read, matched, readable, _⟩ :=
        entry.stackAccessible address 4 widths aligned onStack
      exact ⟨regions, region, readReg_succ.mp read, matched, readable, aligned⟩
    · obtain ⟨regions, region, read, matched, readable⟩ :=
        sourceReadable address 4 widths aligned inSrc
      exact ⟨regions, region, readReg_succ.mp read, matched, readable, aligned⟩
  writable := by
    intro address ⟨widths, aligned, inside⟩
    rcases inside with onStack | inDst
    · obtain ⟨regions, region, read, matched, _, writable⟩ :=
        entry.stackAccessible address 4 widths aligned onStack
      exact ⟨regions, region, readReg_succ.mp read, matched, writable, aligned⟩
    · obtain ⟨regions, region, read, matched, writable⟩ :=
        destinationWritable address 4 widths aligned inDst
      exact ⟨regions, region, readReg_succ.mp read, matched, writable, aligned⟩
  immutable := by
    intro address ⟨_, _, inside⟩ byte low high
    by_contra! overlap
    have inText : program.text base byte :=
      ⟨callerImage base, Program.mainMember program base, low, high⟩
    rcases inside with onStack | inDst
    · apply entry.textOutsideStack byte inText
      simp only [stack, StackRange.below, StackRange.contains] at onStack ⊢
      omega
    · apply codeApart byte inText
      simp only [Memmove.destination, ByteRange.contains] at inDst ⊢
      omega

/-- Any write permitted by `move_words`'s policy misses `callerImage base`. -/
private theorem callerImmutableAll {base resume sp dst src count : Word} {machine : Machine}
    (entry : CallEntry program base resume sp 48 machine)
    (codeApart : ∀ byte, program.text base byte → ¬ (Memmove.destination dst count).contains byte 1)
    (address width : Nat) (allowed : (policy sp dst src count).write address width)
    (byte : Nat) (low : base.toNat ≤ byte) (high : byte < base.toNat + 4 * caller.length) :
    byte < address ∨ address + width ≤ byte := by
  obtain ⟨_, _, inside⟩ := allowed
  by_contra! overlap
  have inText : program.text base byte :=
    ⟨callerImage base, Program.mainMember program base, low, high⟩
  rcases inside with onStack | inDst
  · apply entry.textOutsideStack byte inText
    simp only [stack, StackRange.below, StackRange.contains] at onStack ⊢
    omega
  · apply codeApart byte inText
    simp only [Memmove.destination, ByteRange.contains] at inDst ⊢
    omega

/-! ## [Certificate adaptation] Bridging `move_words` to `Helpers.Memmove.call` -/

private theorem shimLinkReaches (base : Word) :
    (base + 0x1c#32) + Memmove.shimTarget hi lo = base + 0x294#32 := by
  change (base + 0x1c#32) + ((0#20 ++ 0#12) + (0x278#12).signExtend 32) = base + 0x294#32
  have offset : (0x1c#32 : Word) + ((0#20 ++ 0#12) + (0x278#12).signExtend 32) = 0x294#32 := by
    decide
  rw [BitVec.add_assoc, offset]

private theorem shimPlaced (base : Word) :
    (base + 0x1c#32) + BitVec.ofInt 32 0x278 = base + 0x294#32 := by
  have offset : (0x1c#32 : Word) + BitVec.ofInt 32 0x278 = 0x294#32 := by decide
  rw [BitVec.add_assoc, offset]

private theorem calleeImagesSubset (base : Word) :
    ∀ image ∈ (Memmove.program hi lo 0x278).images (base + 0x1c#32),
      image ∈ program.images base := by
  intro image member
  simp only [Memmove.program, program, Program.images, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at member ⊢
  rcases member with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    change ({ base := (base + 0x1c#32) + BitVec.ofInt 32 0x278, code := Memmove.body } : LinkedImage) =
      { base := base + BitVec.ofInt 32 0x294, code := Memmove.body }
    rw [shimPlaced]
    rfl

private theorem calleeImagesEqTail (base : Word) :
    (Memmove.program hi lo 0x278).images (base + 0x1c#32) = (program.images base).tail := by
  have bodyEq : LinkedImage.mk ((base + 0x1c#32) + BitVec.ofInt 32 0x278) Memmove.body =
      LinkedImage.mk (base + BitVec.ofInt 32 0x294) Memmove.body := by
    rw [shimPlaced]
    rfl
  change [LinkedImage.mk (base + 0x1c#32) (Memmove.shimAt hi lo),
      LinkedImage.mk ((base + 0x1c#32) + BitVec.ofInt 32 0x278) Memmove.body] =
    [LinkedImage.mk (base + BitVec.ofInt 32 0x1c) (Memmove.shimAt hi lo),
      LinkedImage.mk (base + BitVec.ofInt 32 0x294) Memmove.body]
  rw [bodyEq]
  rfl

private theorem calleeDisjoint {base : Word} (disjoint : program.Disjoint base) :
    (Memmove.program hi lo 0x278).Disjoint (base + 0x1c#32) := by
  unfold Program.Disjoint
  rw [calleeImagesEqTail]
  exact (List.pairwise_cons.mp disjoint).2

private theorem continuationOutsideCallee {base : Word} {machine : Machine}
    (callerLoaded : (callerImage base).loaded machine)
    (disjoint : program.Disjoint base) :
    ¬ (Memmove.program hi lo 0x278).text (base + 0x1c#32) (base + 16#32).toNat := by
  intro ⟨image, member, low, high⟩
  have headDisjoint := (List.pairwise_cons.mp disjoint).1
  rw [calleeImagesEqTail] at member
  have apart := headDisjoint image member
  have fits : base.toNat + 28 ≤ 2 ^ 32 := by
    have h := callerLoaded.fits
    have len : caller.length = 7 := rfl
    simp only [callerImage, len] at h
    omega
  have contNat : (base + 16#32).toNat = base.toNat + 16 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  have len : caller.length = 7 := rfl
  simp only [program, len] at apart
  omega

private theorem calleePolicyRefines {sp dst src count : Word}
    (fits : 48 ≤ sp.toNat) (aligned : sp.toNat % 16 = 0) :
    (Memmove.policy (sp - 16#32) dst src count).refines (policy sp dst src count) := by
  have nested := (childAtBelow (callerBytes := 16) (calleeBytes := 32) fits aligned (by decide)).1
  refine ⟨?_, ?_⟩ <;> intro address width ⟨widths, mod0, inside⟩
  · refine ⟨widths, mod0, ?_⟩
    rcases inside with inFrame | inSrc
    · exact Or.inl (StackRange.containsParent nested inFrame)
    · exact Or.inr inSrc
  · refine ⟨widths, mod0, ?_⟩
    rcases inside with inFrame | inDst
    · exact Or.inl (StackRange.containsParent nested inFrame)
    · exact Or.inr inDst

private theorem transportRangePermission {first second : Machine} {range : ByteRange} {write : Bool}
    (perm : Memmove.RangePermission first range write)
    (pmaSame : second.regs.get? Register.pma_regions = first.regs.get? Register.pma_regions) :
    Memmove.RangePermission second range write := by
  intro address width widths aligned inside
  obtain ⟨regions, region, read, matched, allowed⟩ := perm address width widths aligned inside
  exact ⟨regions, region, readReg_succ.mpr (pmaSame.trans (readReg_succ.mp read)), matched, allowed⟩

/-! ## [Routine-specific] Prologue, call site, epilogue, and `CallResult` theorem -/

/-- `move_words(dst, src, count)` calls the certified `memmove`, returns `dst`
in `a0`, uses a literal 48-byte stack, and matches `Mem.move` outside the stack. -/
theorem call {base resume sp dst src count : Word} {machine : Machine}
    (entry : CallEntry program base resume sp 48 machine)
    (multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1)
    (dstRead : machine.regs.get? Register.x10 = some dst)
    (srcRead : machine.regs.get? Register.x11 = some src)
    (countRead : machine.regs.get? Register.x12 = some count)
    (aligned : Memmove.Aligned dst src count)
    (destinationFits : Memmove.DestinationFits dst count)
    (sourceFits : Memmove.SourceFits src count)
    (sourcePresent : ∀ offset < count.toNat, ∃ byte, machine.mem[src.toNat + offset]? = some byte)
    (sourceReadable : Memmove.RangePermission machine (Memmove.source src count) false)
    (destinationWritable : Memmove.RangePermission machine (Memmove.destination dst count) true)
    (stackApartSource : ∀ offset < count.toNat, ¬ (stack sp).contains (src.toNat + offset) 1)
    (stackApartDestination : ∀ offset < count.toNat, ¬ (stack sp).contains (dst.toNat + offset) 1)
    (codeApart : ∀ byte, program.text base byte → ¬ (Memmove.destination dst count).contains byte 1) :
    ∃ (steps : Nat) (final : Machine),
      CallResult (program.images base) (stack sp) (policy sp dst src count)
        resume steps machine final ∧
      final.regs.get? Register.x10 = some dst ∧
      (∀ address, ¬ (stack sp).contains address 1 →
        final.mem[address]? = (Mem.move machine.mem dst.toNat src.toNat count.toNat)[address]?) ∧
      IntegerRegistersPresent final := by
  have stackFits := entry.stackFits
  have spAligned := entry.stackAligned
  have callerLoaded := entry.loaded (callerImage base) (Program.mainMember program base)
  have baseAligned : base.toNat % 4 = 0 := callerLoaded.aligned
  have baseFits : base.toNat + 28 ≤ 2 ^ 32 := by
    have h := callerLoaded.fits
    have len : caller.length = 7 := rfl
    simp only [callerImage, len] at h
    omega
  let sp' : Word := sp - 16#32
  let spillAddr : Nat := (sp' + 12#32).toNat
  let spilled : Machine := setWord machine spillAddr resume
  let cont : Word := base + 16#32
  let shimBase : Word := base + 0x1c#32
  have sp'Nat : sp'.toNat = sp.toNat - 16 := by
    change (sp - 16#32).toNat = sp.toNat - 16
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
    simp only [BitVec.toNat_ofNat]
  have spillNat : spillAddr = sp.toNat - 4 := by
    change (sp' + 12#32).toNat = sp.toNat - 4
    rw [BitVec.toNat_add, sp'Nat]
    simp only [BitVec.toNat_ofNat]
    have := sp.isLt
    omega
  have spillInStack : (stack sp).contains spillAddr 4 := by
    simp only [stack, StackRange.below, StackRange.contains, spillNat]
    omega
  have writeSpill : (policy sp dst src count).write spillAddr 4 :=
    ⟨by simp, by rw [spillNat]; omega, Or.inl spillInStack⟩
  have readSpill : (policy sp dst src count).read spillAddr 4 :=
    ⟨by simp, by rw [spillNat]; omega, Or.inl spillInStack⟩
  have spLow : (stack sp).low ≤ sp.toNat := Nat.sub_le _ _
  have spHigh : sp.toNat ≤ (stack sp).high := Nat.le_refl _
  have sp'Low : (stack sp).low ≤ sp'.toNat := by simp only [stack, StackRange.below, sp'Nat]; omega
  have sp'High : sp'.toNat ≤ (stack sp).high := by simp only [stack, StackRange.below, sp'Nat]; omega
  have ctx := callerWordContext entry multiply sourceReadable destinationWritable codeApart
  -- Snapshots for the caller's first four instructions (addi, sw, auipc, jalr).
  let s0 : CallerView := ⟨0, resume, sp⟩
  let s1 : CallerView := ⟨4, resume, sp'⟩
  let s2 : CallerView := ⟨8, resume, sp'⟩
  let s3 : CallerView := ⟨12, base + 8#32, sp'⟩
  let sEnter : CallerView := ⟨0x1c, cont, sp'⟩
  have initEq : sync base machine s0 = machine := by
    apply syncSelf
    · intro reg member
      simp only [tracked, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact readXReg_succ (reg := 1) |>.mpr (readReg_succ.mp entry.mode.ra)
      · exact readXReg_succ (reg := 2) |>.mpr entry.sp
    · change machine.regs.get? Register.PC = some (base + 0#32)
      rw [BitVec.add_zero]; exact entry.pc
    · change machine.regs.get? Register.nextPC = some (base + 0#32)
      rw [BitVec.add_zero]; exact entry.nextPC
  -- Instruction 0: addi sp, sp, -16
  have step0 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base machine s0) (sync base machine s1) := by
    apply ctx.addi (state := s0) (next := s1) (value := sp) (imm := 0xff0)
      (src := .Regidx 2) (dst := .Regidx 2) ⟨0, by change 0 < caller.length; decide⟩ rfl rfl
      (syncRead s0 (index := 2) (by decide)) (by decide)
      ⟨rfl, fun r mem => by
        simp only [tracked, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · rfl
        · change sp - 16#32 = sp + (0xff0#12).signExtend 32
          rw [BitVec.sub_eq_add_neg]; rfl⟩
      (callerSpWithin s0 spLow spHigh) (callerSpWithin s1 sp'Low sp'High)
  -- Instruction 1: sw ra, 12(sp)
  have step1 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base machine s1) (sync base spilled s2) := by
    apply ctx.sw (state := s1) (next := s2) (pointer := sp') (value := resume) (imm := 12)
      (address := .Regidx 2) (src := .Regidx 1) ⟨1, by change 1 < caller.length; decide⟩ rfl rfl
      (syncRead s1 (index := 2) (by decide)) (syncRead s1 (index := 1) (by decide)) writeSpill
      ⟨rfl, fun _ _ => rfl⟩
      (callerSpWithin s1 sp'Low sp'High) (callerSpWithin s2 sp'Low sp'High)
  -- Instruction 2: auipc ra, 0x0
  have ctxSpilled : WordContext (callerImage base) (policy sp dst src count) resume spilled :=
    ctx.afterStore resume writeSpill
  have step2 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base spilled s2) (sync base spilled s3) := by
    apply ctxSpilled.auipc (state := s2) (next := s3) (imm := 0) (dst := .Regidx 1)
      ⟨2, by change 2 < caller.length; decide⟩ rfl rfl (by decide)
      ⟨rfl, fun r _ => by
        change (if r = 1 then base + 8#32 else sp') =
          (if r = 1 then base + 8#32 + (0#20 ++ 0#12) else if r = 1 then resume else sp')
        by_cases h : r = 1
        · subst h; simp
        · simp [h]⟩
      (callerSpWithin s2 sp'Low sp'High) (callerSpWithin s3 sp'Low sp'High)
  -- Instruction 3: jalr 0x14(ra) -> enters shimBase with ra = cont
  have targetSum : (base + 8#32) + (20#12).signExtend 32 = shimBase := by
    have c : (8#32 : Word) + (20#12).signExtend 32 = 0x1c#32 := by decide
    change (base + 8#32) + (20#12).signExtend 32 = base + 0x1c#32
    rw [BitVec.add_assoc, c]
  have shimAligned : shimBase.toNat % 4 = 0 := by
    change (base + 0x1c#32).toNat % 4 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32)]
    simp only [BitVec.toNat_ofNat]
    omega
  have step3 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base spilled s3) (sync base spilled sEnter) := by
    apply ctxSpilled.jalrLink (state := s3) (next := sEnter) (imm := 20)
      (src := .Regidx 1) (dst := .Regidx 1) (value := base + 8#32) (target := 0x1c#32)
      ⟨3, by change 3 < caller.length; decide⟩ rfl rfl
      (syncRead s3 (index := 1) (by decide))
      (by
        change BitVec.ofBool ((base + 8#32) + (20#12).signExtend 32)[1] = 0#1
        rw [targetSum]
        have bit1 : shimBase[1] = false := by
          have := BitVec.getElem_eq_testBit_toNat shimBase 1
          rw [this, Nat.testBit_eq_decide_div_mod_eq]
          simp; omega
        simp [bit1])
      (by
        change base + 0x1c#32 = 0xfffffffe#32 &&& ((base + 8#32) + (20#12).signExtend 32)
        rw [targetSum]
        have even : shimBase[0] = false := by
          have := BitVec.getElem_eq_testBit_toNat shimBase 0
          rw [this, Nat.testBit_eq_decide_div_mod_eq]
          simp; omega
        have mask := maskEven shimBase even
        exact mask.symm)
      (by decide) rfl
      (fun r _ => by
        change (if r = 1 then cont else sp') =
          (if r = 1 then base + 12#32 + 4#32 else if r = 1 then base + 8#32 else sp')
        by_cases h : r = 1
        · subst h
          change cont = base + 12#32 + 4#32
          have c : (12#32 : Word) + 4#32 = 16#32 := by decide
          rw [BitVec.add_assoc, c]
        · simp [h])
      (callerSpWithin s3 sp'Low sp'High) (callerSpWithin sEnter sp'Low sp'High)
  -- [Certificate adaptation] Prepare `CallSite` and `Memmove.call` premises on `entered`.
  let entered : Machine := sync base spilled sEnter
  have enteredPC : entered.regs.get? Register.PC = some shimBase := by
    exact readReg_succ.mp (syncReadPC (base := base) (frame := spilled) sEnter)
  have enteredNextPC : entered.regs.get? Register.nextPC = some shimBase :=
    syncNextPC base spilled sEnter
  have enteredRa : entered.regs.get? Register.x1 = some cont :=
    readXReg_succ (reg := 1) |>.mp (syncRead (base := base) (frame := spilled) sEnter (index := 1) (by decide))
  have enteredSp : entered.regs.get? Register.x2 = some sp' :=
    readXReg_succ (reg := 2) |>.mp (syncRead (base := base) (frame := spilled) sEnter (index := 2) (by decide))
  have enteredPma : entered.regs.get? Register.pma_regions = machine.regs.get? Register.pma_regions :=
    syncFrame sEnter Register.pma_regions (by decide) (by decide) (fun _ _ => reg_of_fin_neq_pma_regions)
  have contAligned : cont.toNat % 4 = 0 := by
    change (base + 16#32).toNat % 4 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32)]
    simp only [BitVec.toNat_ofNat]
    omega
  have enteredMode : MachineMode entered cont :=
    { toMachineState := entry.mode.toMachineState.withMemory spilled.mem |>.atSync base sEnter
      returnLow := by
        have even : cont[0] = false := by
          have := BitVec.getElem_eq_testBit_toNat cont 0
          rw [this, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
        exact (BitVec.and_comm _ _).trans (maskEven cont even)
      returnNext := by
        have := BitVec.getElem_eq_testBit_toNat cont 1
        rw [this, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
      ra := readReg_succ.mpr enteredRa }
  have calleeLoaded : ∀ image ∈ (Memmove.program hi lo 0x278).images shimBase, image.loaded entered := by
    intro image member
    have outerMem := calleeImagesSubset base image member
    have orig := entry.loaded image outerMem
    have afterStore : image.loaded spilled :=
      orig.withMemory spilled.mem fun byte low high =>
        storeWordOutside machine.mem spillAddr resume byte (by
          by_contra! overlap
          apply entry.textOutsideStack byte ⟨image, outerMem, low, high⟩
          simp only [StackRange.below, StackRange.contains]
          rw [spillNat] at overlap
          omega)
    exact afterStore.atSync base sEnter
  have calleeEntry : CallEntry (Memmove.program hi lo 0x278) shimBase cont sp' 32 entered :=
    subprogramCallEntry (outer := program) (callee := Memmove.program hi lo 0x278)
      (callerBytes := 16) (calleeBytes := 32) entry enteredPC enteredNextPC enteredMode
      (syncRegistersPresent base spilled sEnter entry.registers)
      enteredSp enteredPma (calleeImagesSubset base) (calleeDisjoint entry.disjoint)
      (continuationOutsideCallee callerLoaded entry.disjoint) calleeLoaded (by decide)
  have enteredMultiply : ∃ misa, Sail.readReg Register.misa entered = .ok misa entered ∧ _get_Misa_M misa = 1#1 := by
    obtain ⟨misa, read, ext⟩ := multiply
    have same : entered.regs.get? Register.misa = machine.regs.get? Register.misa :=
      syncFrame sEnter Register.misa (by decide) (by decide) (fun idx mem => by
        simp [tracked] at mem; rcases mem with rfl | rfl <;> decide)
    exact ⟨misa, readReg_succ.mpr (same.trans (readReg_succ.mp read)), ext⟩
  have enteredDst : entered.regs.get? Register.x10 = some dst := by
    have same : entered.regs.get? Register.x10 = machine.regs.get? Register.x10 :=
      syncFrame sEnter Register.x10 (by decide) (by decide) (fun idx mem => by
        simp [tracked] at mem; rcases mem with rfl | rfl <;> decide)
    exact same.trans dstRead
  have enteredSrc : entered.regs.get? Register.x11 = some src := by
    have same : entered.regs.get? Register.x11 = machine.regs.get? Register.x11 :=
      syncFrame sEnter Register.x11 (by decide) (by decide) (fun idx mem => by
        simp [tracked] at mem; rcases mem with rfl | rfl <;> decide)
    exact same.trans srcRead
  have enteredCount : entered.regs.get? Register.x12 = some count := by
    have same : entered.regs.get? Register.x12 = machine.regs.get? Register.x12 :=
      syncFrame sEnter Register.x12 (by decide) (by decide) (fun idx mem => by
        simp [tracked] at mem; rcases mem with rfl | rfl <;> decide)
    exact same.trans countRead
  have enteredSrcPresent : ∀ offset < count.toNat, ∃ byte, entered.mem[src.toNat + offset]? = some byte := by
    intro offset inside
    rw [syncMem]
    change ∃ byte, (storeWord machine.mem spillAddr resume)[src.toNat + offset]? = some byte
    rw [storeWordOutside machine.mem spillAddr resume (src.toNat + offset) (by
      have apart := stackApartSource offset inside
      simp only [stack, StackRange.below, StackRange.contains] at apart
      rw [spillNat]; omega)]
    exact sourcePresent offset inside
  have nested := childAtBelow (callerBytes := 16) (calleeBytes := 32) stackFits spAligned (by decide)
  have childFrameApartSource : ∀ offset < count.toNat, ¬ (Memmove.frame sp').contains (src.toNat + offset) 1 :=
    fun offset inside inChild => stackApartSource offset inside (StackRange.containsParent nested.1 inChild)
  have childFrameApartDst : ∀ offset < count.toNat, ¬ (Memmove.frame sp').contains (dst.toNat + offset) 1 :=
    fun offset inside inChild => stackApartDestination offset inside (StackRange.containsParent nested.1 inChild)
  have childCodeApart : ∀ byte, (Memmove.program hi lo 0x278).text shimBase byte →
      ¬ (Memmove.destination dst count).contains byte 1 := by
    intro byte ⟨img, mem, low, high⟩
    exact codeApart byte ⟨img, calleeImagesSubset base img mem, low, high⟩
  -- Invoke the version-1 `memmove` certificate!
  obtain ⟨childSteps, returned, childResult, returnedA0, returnedMem, returnedPresent⟩ :=
    Memmove.call (shimLinkReaches base) (shimPlaced base) calleeEntry enteredMultiply
      enteredDst enteredSrc enteredCount aligned destinationFits sourceFits enteredSrcPresent
      (transportRangePermission sourceReadable enteredPma)
      (transportRangePermission destinationWritable enteredPma)
      childFrameApartSource childFrameApartDst childCodeApart
  -- [Routine-specific] Epilogue: lw ra, 12(sp); addi sp, sp, 16; ret
  let retFrame : Machine := withRa returned resume
  have ctxAfter : WordContext (callerImage base) (policy sp dst src count) resume retFrame :=
    wordContextAfterCall ctxSpilled
      (fun key notX notPC notNPC => syncFrame sEnter key notPC notNPC (fun idx _ => notX idx))
      (syncMem sEnter) childResult.registers childResult.memory
      (calleePolicyRefines stackFits spAligned) (callerImmutableAll entry codeApart)
  obtain ⟨retRa, retRaRead⟩ := returnedPresent 1 (by decide)
  let retRaW : Word := retRa
  have retRaReadW : returned.regs.get? Register.x1 = some retRaW := retRaRead
  let e0 : CallerView := ⟨16, retRaW, sp'⟩
  let e1 : CallerView := ⟨20, resume, sp'⟩
  let e2 : CallerView := ⟨24, resume, sp⟩
  let r2 : RetView := ⟨24, sp⟩
  let r3 : RetView := ⟨resume - base, sp⟩
  have returnedSp : returned.regs.get? Register.x2 = some sp' :=
    childResult.registers.stack.trans enteredSp
  have e0Eq : sync base retFrame e0 = returned := by
    apply machineEqOfRegs
    · intro key
      by_cases hpc : key = Register.PC
      · subst hpc
        have : (sync base retFrame e0).regs.get? Register.PC = some cont :=
          readReg_succ.mp (syncReadPC (base := base) (frame := retFrame) e0)
        exact this.trans childResult.returnPC.symm
      by_cases hnpc : key = Register.nextPC
      · subst hnpc
        exact (syncNextPC base retFrame e0).trans childResult.returnNextPC.symm
      by_cases hx1 : key = Register.x1
      · subst hx1
        have left := readXReg_succ (reg := 1) |>.mp (syncRead (base := base) (frame := retFrame) e0 (index := 1) (by decide))
        exact left.trans retRaReadW.symm
      by_cases hx2 : key = Register.x2
      · subst hx2
        have left := readXReg_succ (reg := 2) |>.mp (syncRead (base := base) (frame := retFrame) e0 (index := 2) (by decide))
        exact left.trans returnedSp.symm
      have left := syncFrame (base := base) (frame := retFrame) e0 key hpc hnpc (by
        intro idx mem; simp [tracked] at mem
        rcases mem with rfl | rfl
        · exact fun eq => hx1 eq.symm
        · exact fun eq => hx2 eq.symm)
      exact left.trans (withRaGetOther returned resume hx1)
    · rfl
    · rfl
    · rfl
    · rfl
  have savedWord : WordAt retFrame.mem spillAddr resume := by
    rw [withRaMem]
    apply wordAtAfterMemoryFrame childResult.memory
    · rw [syncMem]
      exact wordAtStore machine.mem spillAddr resume
    · intro writeAddr width ⟨_, _, inside⟩ byte
      have bLt := byte.isLt
      rcases inside with inChild | inDst
      · simp only [Memmove.frame, StackRange.below, StackRange.contains] at inChild
        rw [sp'Nat] at inChild
        rw [spillNat]; omega
      · by_contra! overlap
        apply stackApartDestination (spillAddr + byte.val - dst.toNat) (by
          simp only [Memmove.destination, ByteRange.contains] at inDst; omega)
        simp only [stack, StackRange.below, StackRange.contains]
        simp only [Memmove.destination, ByteRange.contains] at inDst
        rw [spillNat] at *; omega
  have step4 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base retFrame e0) (sync base retFrame e1) := by
    apply ctxAfter.lw (state := e0) (next := e1) (pointer := sp') (value := resume) (imm := 12)
      (src := .Regidx 2) (dst := .Regidx 1) ⟨4, by change 4 < caller.length; decide⟩ rfl rfl
      (syncRead e0 (index := 2) (by decide)) readSpill savedWord (by decide)
      ⟨rfl, fun r _ => by
        change (if r = 1 then resume else sp') = (if r = 1 then resume else if r = 1 then retRaW else sp')
        by_cases h : r = 1 <;> simp [h]⟩
      (callerSpWithin e0 sp'Low sp'High) (callerSpWithin e1 sp'Low sp'High)
  have spRestore : sp' + 16#32 = sp := BitVec.sub_add_cancel sp 16#32
  have step5 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base retFrame e1) (sync base retFrame e2) := by
    apply ctxAfter.addi (state := e1) (next := e2) (value := sp') (imm := 16)
      (src := .Regidx 2) (dst := .Regidx 2) ⟨5, by change 5 < caller.length; decide⟩ rfl rfl
      (syncRead e1 (index := 2) (by decide)) (by decide)
      ⟨rfl, fun r mem => by
        simp only [tracked, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · rfl
        · exact spRestore.symm⟩
      (callerSpWithin e1 sp'Low sp'High) (callerSpWithin e2 spLow spHigh)
  have step6 : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 1
      (sync base retFrame r2) (sync base retFrame r3) := by
    apply ctxAfter.ret (state := r2) (next := r3) ⟨6, by change 6 < caller.length; decide⟩ rfl rfl (by decide)
      ⟨rfl, fun _ _ => rfl⟩
      (retSpWithin r2 spLow spHigh) (retSpWithin r3 spLow spHigh)
  have e2EqR2 : sync base retFrame e2 = sync base retFrame r2 :=
    callerToRet base retFrame 24 resume sp (withRaGetX1 returned resume)
  have epilogueSingle : LinkedTrace [callerImage base] (stack sp) (policy sp dst src count) resume 3
      returned (sync base retFrame r3) := by
    rw [← e0Eq]
    exact step4.append (step5.append (e2EqR2 ▸ step6))
  have callerMem := Program.mainMember program base
  have callerAvoid := entry.beforeResume callerMem
  have prologueTrace : LinkedTrace (program.images base) (stack sp) (policy sp dst src count) resume 3
      machine (sync base spilled s3) :=
    weakenImage (initEq ▸ step0.append (step1.append step2)) callerMem callerAvoid
  have epilogueTrace : LinkedTrace (program.images base) (stack sp) (policy sp dst src count) resume 3
      returned (sync base retFrame r3) :=
    weakenImage epilogueSingle callerMem callerAvoid
  have site : CallSite (program.images base) (stack sp) (policy sp dst src count) resume cont
      (Memmove.shimText shimBase hi lo) (sync base spilled s3) entered :=
    { knownImage := calleeImagesSubset base _ (Program.mainMember (Memmove.program hi lo 0x278) shimBase)
      transfer := weakenImage step3 callerMem callerAvoid
      entryPC := enteredPC
      entryNextPC := enteredNextPC
      link := enteredRa
      stackUnchanged := by
        have left := readXReg_succ (reg := 2) |>.mp (syncRead (base := base) (frame := spilled) s3 (index := 2) (by decide))
        exact enteredSp.trans left.symm }
  have ⟨composedTrace, _⟩ := CallSite.compose site childResult epilogueTrace
    (calleeImagesSubset base) enteredSp nested (calleePolicyRefines stackFits spAligned)
    (fun img mem idx => entry.beforeResume (calleeImagesSubset base img mem) idx)
  let final : Machine := sync base retFrame r3
  have fullTrace : LinkedTrace (program.images base) (stack sp) (policy sp dst src count) resume
      (3 + (1 + childSteps + 3)) machine final :=
    prologueTrace.append composedTrace
  -- Assemble `CallResult`, `a0 = dst`, `Mem.move` outside the 48-byte stack, and `IntegerRegistersPresent`.
  have finalRegs : RegisterFrame machine final := by
    intro key saved
    by_cases hx2 : key = Register.x2
    · subst hx2
      have left := readXReg_succ (reg := 2) |>.mp (syncRead (base := base) (frame := retFrame) r3 (index := 2) (by decide))
      exact left.trans entry.sp.symm
    have nePC : key ≠ Register.PC := fun h => saved (h ▸ by decide)
    have neNPC : key ≠ Register.nextPC := fun h => saved (h ▸ by decide)
    have neX1 : key ≠ Register.x1 := fun h => saved (h ▸ by decide)
    have hFinal : final.regs.get? key = retFrame.regs.get? key :=
      syncFrame r3 key nePC neNPC (fun idx mem => by simp [tracked] at mem; subst mem; exact fun eq => hx2 eq.symm)
    have hRet : retFrame.regs.get? key = returned.regs.get? key := withRaGetOther returned resume neX1
    have hChild : returned.regs.get? key = entered.regs.get? key := childResult.registers key saved
    have hEnt : entered.regs.get? key = machine.regs.get? key :=
      syncFrame sEnter key nePC neNPC (fun idx mem => by
        simp [tracked] at mem
        rcases mem with rfl | rfl
        · exact fun eq => neX1 eq.symm
        · exact fun eq => hx2 eq.symm)
    exact hFinal.trans (hRet.trans (hChild.trans hEnt))
  have finalA0 : final.regs.get? Register.x10 = some dst := by
    have hFinal : final.regs.get? Register.x10 = retFrame.regs.get? Register.x10 :=
      syncFrame r3 Register.x10 (by decide) (by decide) (fun idx mem => by simp [tracked] at mem; subst mem; decide)
    exact hFinal.trans ((withRaGetOther returned resume (by decide)).trans returnedA0)
  have finalPresent : IntegerRegistersPresent final := by
    apply syncRegistersPresent base retFrame r3
    intro idx nz
    by_cases h1 : idx = 1
    · subst h1; exact ⟨resume, withRaGetX1 returned resume⟩
    · have neX1 : reg_of_fin idx ≠ Register.x1 := by
        intro eq
        exact h1 (by have := regOfFinInjective nz (by decide : (1 : Fin 32) ≠ 0); by_contra ne; exact this ne eq)
      rw [withRaGetOther returned resume neX1]
      exact returnedPresent idx nz
  refine ⟨3 + (1 + childSteps + 3), final, ?_, finalA0, ?_, finalPresent⟩
  · refine
      { positive := by omega
        trace := fullTrace
        returnPC := by
          have := readReg_succ.mp (syncReadPC (base := base) (frame := retFrame) r3)
          change (sync base retFrame r3).regs.get? Register.PC = some resume
          rw [this]
          change some (base + (resume - base)) = some resume
          rw [BitVec.add_comm, BitVec.sub_add_cancel]
        returnNextPC := by
          have := syncNextPC base retFrame r3
          change (sync base retFrame r3).regs.get? Register.nextPC = some resume
          rw [this]
          change some (base + (resume - base)) = some resume
          rw [BitVec.add_comm, BitVec.sub_add_cancel]
        registers := finalRegs }
  · -- [Certificate adaptation] Combine `Memmove.call`'s `Mem.move` postcondition with the caller's spill.
    intro address outsideStack
    have outsideChild : ¬ (Memmove.frame sp').contains address 1 :=
      fun inChild => outsideStack (StackRange.containsParent nested.1 inChild)
    have hMem : final.mem = returned.mem := by simp [final, syncMem, retFrame, withRaMem]
    rw [hMem, returnedMem address outsideChild, Mem.moveByte, Mem.moveByte]
    split
    · next inside =>
      rw [syncMem]
      change (storeWord machine.mem spillAddr resume)[src.toNat + (address - dst.toNat)]? = _
      exact storeWordOutside machine.mem spillAddr resume (src.toNat + (address - dst.toNat)) (by
        have apart := stackApartSource (address - dst.toNat) (by omega)
        simp only [stack, StackRange.below, StackRange.contains] at apart
        rw [spillNat]; omega)
    · next outside =>
      rw [syncMem]
      change (storeWord machine.mem spillAddr resume)[address]? = _
      exact storeWordOutside machine.mem spillAddr resume address (by
        simp only [stack, StackRange.below, StackRange.contains] at outsideStack
        rw [spillNat]; omega)

end HelperExperiments.MoveWords
