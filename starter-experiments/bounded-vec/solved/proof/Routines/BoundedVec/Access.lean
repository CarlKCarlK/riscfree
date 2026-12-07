import Routines.BoundedVec.Exec
import Routines.BoundedVec.PanicCode
import Riscfree.BoundedVec.Spec
import Riscfree.RV32.ConcreteContract

/-!
# Data accesses of the insertion routines

Every load and store of an insertion is to the call's stack or to a caller
region of the reviewed statement. These lemmas give each access the
statement's policy together with its physical permission.
-/

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

section

variable {image : ExecutableImage} {regions : List CallerRegion} {resume sp : Word}
  {stackBytes : Nat} {m : Machine}

abbrev Policy (image : ExecutableImage) (sp : Word) (stackBytes : Nat) (regions : List CallerRegion)
    (m : Machine) : AccessPolicy :=
  PmaPolicy m (callPolicy image (StackRange.below sp stackBytes) regions)

theorem physical (address : Nat) (fits : address < 2 ^ 32) :
    (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)]

theorem stackPermission (entry : MachineEntry image resume sp stackBytes regions m)
    {address width : Nat} (size : width ∈ [1, 2, 4]) (low : sp.toNat - stackBytes ≤ address)
    (high : address + width ≤ sp.toNat) (aligned : address % width = 0) (write : Bool) :
    AccessPermission m address width write := by
  have fits := sp.isLt
  have positive : 0 < width := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at size
    omega
  obtain ⟨found, region, read, matched, readable, writable⟩ :=
    entry.call.stackAccessible (BitVec.ofNat 32 address) width size
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show address < 2 ^ 32 by omega)]; exact aligned)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show address < 2 ^ 32 by omega)]
          exact ⟨positive, low, high⟩)
  refine ⟨aligned, by omega, found, region, readReg_succ.mp read, ?_, ?_⟩
  · rwa [physical address (by omega)] at matched
  · cases write <;> assumption

theorem stackRead (entry : MachineEntry image resume sp stackBytes regions m)
    {address width : Nat} (size : width ∈ [1, 2, 4]) (low : sp.toNat - stackBytes ≤ address)
    (high : address + width ≤ sp.toNat) (aligned : address % width = 0) :
    (Policy image sp stackBytes regions m).read address width := by
  refine ⟨⟨size, Or.inl fun byte first last => Or.inl ?_⟩,
    stackPermission entry size low high aligned false⟩
  exact ⟨by decide, by simp only [StackRange.below]; omega, by simp only [StackRange.below]; omega⟩

theorem stackWrite (entry : MachineEntry image resume sp stackBytes regions m)
    {address width : Nat} (size : width ∈ [1, 2, 4]) (low : sp.toNat - stackBytes ≤ address)
    (high : address + width ≤ sp.toNat) (aligned : address % width = 0) :
    (Policy image sp stackBytes regions m).write address width := by
  have positive : 0 < width := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at size
    omega
  exact ⟨⟨size, Or.inl ⟨positive, by simp only [StackRange.below]; omega,
    by simp only [StackRange.below]; omega⟩⟩, stackPermission entry size low high aligned true⟩

/-- A caller region whose physical permissions the statement binds. -/
theorem regionPermission {region : CallerRegion} (access : BoundedVec.accessible m region)
    {address width : Nat} (size : width ∈ [1, 4]) (aligned : address % width = 0)
    (inside : region.range.contains address width) (fits : region.range.start + region.range.size ≤ 2 ^ 32)
    (write : Bool) (selected : if write then region.write = true else region.read = true) :
    AccessPermission m address width write := by
  have used : region.read = true ∨ region.write = true := by
    cases write
    · exact Or.inl selected
    · exact Or.inr selected
  obtain ⟨found, pma, read, matched, readable, writable⟩ := access used address width size aligned inside
  obtain ⟨_, _, last⟩ := inside
  refine ⟨aligned, by omega, found, pma, readReg_succ.mp read, matched, ?_⟩
  cases write
  · exact readable selected
  · exact writable selected

theorem regionRead (entry : MachineEntry image resume sp stackBytes regions m)
    {region : CallerRegion} (member : region ∈ regions) (access : BoundedVec.accessible m region)
    (readable : region.read = true)
    {address width : Nat} (size : width ∈ [1, 4]) (aligned : address % width = 0)
    (inside : region.range.contains address width) :
    (Policy image sp stackBytes regions m).read address width := by
  refine ⟨⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at size ⊢; omega,
    Or.inl fun byte first last => Or.inr ⟨region, member, readable, ?_⟩⟩,
    regionPermission access size aligned inside (entry.callerOwned region member).1 false readable⟩
  obtain ⟨_, low, high⟩ := inside
  exact ⟨by decide, by omega, by omega⟩

theorem regionWrite (entry : MachineEntry image resume sp stackBytes regions m)
    {region : CallerRegion} (member : region ∈ regions) (access : BoundedVec.accessible m region)
    (writable : region.write = true)
    {address width : Nat} (size : width ∈ [1, 4]) (aligned : address % width = 0)
    (inside : region.range.contains address width) :
    (Policy image sp stackBytes regions m).write address width :=
  ⟨⟨by simp only [List.mem_cons, List.not_mem_nil, or_false] at size ⊢; omega,
    Or.inr ⟨region, member, writable, inside⟩⟩,
    regionPermission access size aligned inside (entry.callerOwned region member).1 true writable⟩

/-- A caller region and the call's stack are disjoint. -/
theorem regionOffStack (entry : MachineEntry image resume sp stackBytes regions m)
    {region : CallerRegion} (member : region ∈ regions) {byte : Nat}
    (inside : region.range.contains byte 1) :
    byte < sp.toNat - stackBytes ∨ sp.toNat ≤ byte := by
  have fits := entry.call.stackFits
  obtain ⟨_, low, high⟩ := inside
  have apart := (entry.callerOwned region member).2.1
  unfold ByteRange.disjoint at apart
  dsimp only at apart
  omega

end

/-! ## Memory that only stack stores change -/

/-- Outside the call's stack, `frame` holds the entry memory. -/
def StackOnly (m frame : Machine) (sp : Word) (stackBytes : Nat) : Prop :=
  ∀ byte, byte < sp.toNat - stackBytes ∨ sp.toNat ≤ byte → frame.mem[byte]? = m.mem[byte]?

theorem StackOnly.refl (m : Machine) (sp : Word) (stackBytes : Nat) : StackOnly m m sp stackBytes :=
  fun _ _ => rfl

theorem StackOnly.store {m frame : Machine} {sp : Word} {stackBytes : Nat}
    (only : StackOnly m frame sp stackBytes) {address : Nat} (value : Word)
    (low : sp.toNat - stackBytes ≤ address) (high : address + 4 ≤ sp.toNat) :
    StackOnly m (setWord frame address value) sp stackBytes := by
  intro byte outside
  change (storeWord frame.mem address value)[byte]? = _
  rw [storeWordOutside _ _ _ _ (by omega)]
  exact only byte outside

theorem StackOnly.storeHalf {m frame : Machine} {sp : Word} {stackBytes : Nat}
    (only : StackOnly m frame sp stackBytes) {address : Nat} (value : BitVec 16)
    (low : sp.toNat - stackBytes ≤ address) (high : address + 2 ≤ sp.toNat) :
    StackOnly m (setHalf frame address value) sp stackBytes := by
  intro byte outside
  change (Riscfree.RV32.storeHalf frame.mem address value)[byte]? = _
  rw [storeHalfOutside _ _ _ _ (by omega)]
  exact only byte outside

theorem StackOnly.word {m frame : Machine} {sp : Word} {stackBytes : Nat}
    (only : StackOnly m frame sp stackBytes) {address : Nat} {value : Word}
    (data : WordAt m.mem address value)
    (outside : address + 4 ≤ sp.toNat - stackBytes ∨ sp.toNat ≤ address) :
    WordAt frame.mem address value :=
  data.congr fun byte low high => only byte (by omega)

end Routines.BoundedVec

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-! ## Contexts for listed images and their prefixes -/

theorem ReservedText.ofPrefix {image : ExecutableImage} {small large : LinkedImage}
    (isPrefix : small.PrefixOf large) (reserved : ReservedText image large) :
    ReservedText image small := by
  obtain ⟨range, member, inside⟩ := reserved
  refine ⟨range, member, fun byte low high => inside byte (isPrefix.1 ▸ low) ?_⟩
  have := isPrefix.2.length_le
  rw [← isPrefix.1]
  omega

theorem CodeImage.take {code : Code} {base : Word} {frame : Machine} (loaded : CodeImage code base frame)
    (count : Nat) : CodeImage (code.take count) base frame := by
  have whole : CodeImage (code.take count ++ code.drop count) base frame := by
    rw [List.take_append_drop]; exact loaded
  exact whole.left

/-- A context for a listed image or the prefix of its first `count` instructions. -/
theorem takeContext {image : ExecutableImage} {regions : List CallerRegion}
    {resume sp : Word} {stackBytes : Nat} {origin frame : Machine}
    (entry : MachineEntry image resume sp stackBytes regions origin)
    {large : LinkedImage} (member : large ∈ image.program.images image.entry) (count : Nat)
    (reserved : ReservedText image large) (mode : MachineMode frame resume)
    (multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1)
    (loaded : large.loaded frame) (decodes : TableDecodes large.code)
    (uncompressed : ∀ word ∈ large.code, isRVC (word.1.extractLsb' 0 16) = false)
    (samePma : frame.regs.get? Register.pma_regions = origin.regs.get? Register.pma_regions) :
    Riscfree.RV32.WordContext ⟨large.base, large.code.take count⟩
      (Policy image sp stackBytes regions origin) resume frame :=
  have isPrefix : LinkedImage.PrefixOf ⟨large.base, large.code.take count⟩ large :=
    ⟨rfl, List.take_prefix _ _⟩
  pmaContext entry member isPrefix (ReservedText.ofPrefix isPrefix reserved) mode multiply
    (CodeImage.take loaded count)
    (fun state privilege landingPad _ misaRead multiply entry inside =>
      decodes state privilege landingPad misaRead multiply entry (List.mem_of_mem_take inside))
    (fun word inside => uncompressed word (List.mem_of_mem_take inside)) samePma

end Routines.BoundedVec

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

/-! ## Frames under which the listed images stay loaded -/

/-- A frame on which every listed image is loaded and that keeps the entry
machine's processor state and PMA map. -/
structure FrameOK (image : ExecutableImage) (m : Machine) (resume : Word) (frame : Machine) : Prop where
  mode : MachineMode frame resume
  multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1
  loaded : ∀ text ∈ image.program.images image.entry, text.loaded frame
  pma : frame.regs.get? Register.pma_regions = m.regs.get? Register.pma_regions

theorem FrameOK.start {image : ExecutableImage} {regions : List CallerRegion} {resume sp : Word}
    {stackBytes : Nat} {m : Machine} (entry : MachineEntry image resume sp stackBytes regions m) :
    FrameOK image m resume m :=
  ⟨entry.call.mode, entry.multiply, entry.call.loaded, rfl⟩

theorem FrameOK.withMemory {image : ExecutableImage} {m frame : Machine} {resume : Word}
    (ok : FrameOK image m resume frame) (memory : ByteMemory)
    (text : ∀ t ∈ image.program.images image.entry, ∀ byte, t.base.toNat ≤ byte →
      byte < t.base.toNat + 4 * t.code.length → memory[byte]? = frame.mem[byte]?) :
    FrameOK image m resume { frame with mem := memory } where
  mode := ok.mode.withMemory _
  multiply := by
    obtain ⟨misa, read, ext⟩ := ok.multiply
    exact ⟨misa, readReg_succ.mpr ((readReg_succ (state := frame)).mp read :
      frame.regs.get? Register.misa = some misa), ext⟩
  loaded := fun t member => (ok.loaded t member).withMemory _ (text t member)
  pma := ok.pma

theorem FrameOK.store {image : ExecutableImage} {regions : List CallerRegion} {resume sp : Word}
    {stackBytes : Nat} {m frame : Machine} (entry : MachineEntry image resume sp stackBytes regions m)
    (reservedAll : ∀ t ∈ image.program.images image.entry, ReservedText image t)
    (ok : FrameOK image m resume frame) {address : Nat}
    (allowed : (Policy image sp stackBytes regions m).write address 4) (value : Word) :
    FrameOK image m resume (setWord frame address value) :=
  ok.withMemory _ fun t member byte low high => storeWordOutside _ _ _ _
    (callPolicyImmutable entry member (LinkedImage.prefixOfSelf t) (reservedAll t member) address
      allowed.1 byte low high)

end Routines.BoundedVec

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

theorem FrameOK.afterCall {S : Type} [RegisterView S]
    {image : ExecutableImage} {regions : List CallerRegion} {resume sp base : Word}
    {stackBytes : Nat} {m frame final : Machine}
    (entry : MachineEntry image resume sp stackBytes regions m)
    (reservedAll : ∀ text ∈ image.program.images image.entry, ReservedText image text)
    (ok : FrameOK image m resume frame) (snapshot : S)
    (saved : RegisterFrame (sync base frame snapshot) final)
    (memory : MemoryFrame (Policy image sp stackBytes regions m) (sync base frame snapshot) final) :
    FrameOK image m resume (resumeFrame final resume) := by
  let start := sync base frame snapshot
  let resumed := resumeFrame final resume
  have samePma : resumed.regs.get? Register.pma_regions = start.regs.get? Register.pma_regions :=
    (readUnchanged _ (writeKey := Register.x1) _ (by decide)).trans (saved _ (by decide))
  have sameMisa : resumed.regs.get? Register.misa = frame.regs.get? Register.misa :=
    (readUnchanged _ (writeKey := Register.x1) _ (by decide)).trans <|
      (saved _ (by decide)).trans (syncFrame snapshot _ (by decide) (by decide) (fun i _ =>
        (by decide : ∀ j : Fin 32, reg_of_fin j ≠ Register.misa) i))
  refine ⟨?_, ?_, ?_, samePma.trans ((syncFrame snapshot _ (by decide) (by decide) (fun _ _ => reg_of_fin_neq_pma_regions)).trans ok.pma)⟩
  · have state := saved.machineState (ok.mode.toMachineState.atSync base snapshot)
    refine ⟨state.resumeFrame resume,
      ok.mode.returnLow, ok.mode.returnNext, readReg_succ.mpr (writeReg_get_same _)⟩
  · obtain ⟨misa, read, ext⟩ := ok.multiply
    exact ⟨misa, readReg_succ.mpr (sameMisa.trans (readReg_succ.mp read)), ext⟩
  · intro text member
    have loaded := (ok.loaded text member).atSync base snapshot
    exact (loaded.withMemory final.mem (callTextPreserved entry memory member (reservedAll text member))).transfer
      samePma rfl

end Routines.BoundedVec
