import Riscfree.RV32.Instructions
import Riscfree.RV32.Entry
import Riscfree.RV32.WordCalls
import Riscfree.BorrowedRawVec.Spec

namespace Routines.BorrowedExecution

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

abbrev Word := BitVec 32

@[ext] structure Snapshot where
  pc : Word
  value : Fin 32 → Word

instance : RegisterView Snapshot where
  tracked := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17]
  pc := Snapshot.pc
  value := Snapshot.value
  distinct := by decide
  nonzero := by decide

def Snapshot.jump (s : Snapshot) (pc : Word) : Snapshot := { s with pc }

def Snapshot.write (s : Snapshot) (dst : Fin 32) (value : Word) : Snapshot :=
  ⟨s.pc + 4, fun reg => if reg = dst then value else s.value reg⟩

theorem Snapshot.writes (s : Snapshot) (dst : Fin 32) (value : Word) :
    Writes s (s.write dst value) dst value :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Snapshot.jumps (s : Snapshot) (target : Word) :
    Jumps s (s.jump target) target :=
  ⟨rfl, fun _ _ => rfl⟩

abbrev Trace (text : LinkedImage) (policy : AccessPolicy) (resume sp : Word) :=
  LinkedTrace [text] (StackRange.below sp 0) policy resume

theorem within (s : Snapshot) {base sp : Word} {frame : Machine}
    (reg : frame.regs.get? Register.x2 = some sp) :
    (StackRange.below sp 0).spWithin (sync base frame s) := by
  refine ⟨sp, ?_, ?_, Nat.le_refl _⟩
  · exact (syncFrame s Register.x2 (by decide) (by decide) (by decide)).trans reg
  · simp [StackRange.below]

theorem read (s : Snapshot) (base : Word) (frame : Machine) (index : Fin 32) (h : index ∈ tracked Snapshot) :
    read_xreg index (sync base frame s) = .ok (s.value index) (sync base frame s) :=
  syncRead s h

theorem readZero (s : Snapshot) (base : Word) (frame : Machine) :
    read_xreg 0 (sync base frame s) = .ok 0 (sync base frame s) := rfl

def WordPolicy (frame : Machine) (policy : AccessPolicy) : AccessPolicy :=
  ⟨fun address width => policy.read address width ∧
      ∃ ptr : Word, ptr.toNat = address ∧ WordPermission frame ptr false,
   fun address width => policy.write address width ∧
      ∃ ptr : Word, ptr.toNat = address ∧ WordPermission frame ptr true⟩

theorem wordPolicyRefines (frame : Machine) (policy : AccessPolicy) :
    (WordPolicy frame policy).refines policy := ⟨fun _ _ h => h.1, fun _ _ h => h.1⟩

theorem wordPolicyRead {frame : Machine} {policy : AccessPolicy} {pointer : Word}
    (allowed : policy.read pointer.toNat 4) (physical : WordPermission frame pointer false) :
    (WordPolicy frame policy).read pointer.toNat 4 := ⟨allowed, pointer, rfl, physical⟩

theorem wordPolicyWrite {frame : Machine} {policy : AccessPolicy} {pointer : Word}
    (allowed : policy.write pointer.toNat 4) (physical : WordPermission frame pointer true) :
    (WordPolicy frame policy).write pointer.toNat 4 := ⟨allowed, pointer, rfl, physical⟩

theorem context {image : ExecutableImage} {regions : List CallerRegion} {resume sp : Word}
    {frame : Machine} (entry : MachineEntry image resume sp 0 regions frame)
    (text : LinkedImage) (member : text ∈ image.program.images image.entry)
    (decodes : TableDecodes text.code)
    (uncompressed : ∀ word ∈ text.code, isRVC (word.1.extractLsb' 0 16) = false)
    (reserved : ByteRange) (reservedMember : reserved ∈ image.reserved)
    (contains : ∀ byte, text.base.toNat ≤ byte →
      byte < text.base.toNat + 4 * text.code.length → reserved.contains byte 1) :
    WordContext text (WordPolicy frame (callPolicy image (StackRange.below sp 0) regions)) resume frame := by
  refine ⟨entry.call.mode, entry.multiply, entry.call.loaded text member, decodes, uncompressed,
    entry.call.beforeResume member, ?_, ?_, ?_⟩
  · rintro pointer ⟨_, ptr, equal, permission⟩
    exact (BitVec.eq_of_toNat_eq equal) ▸ permission
  · rintro pointer ⟨_, ptr, equal, permission⟩
    exact (BitVec.eq_of_toNat_eq equal) ▸ permission
  · rintro address ⟨⟨_, onStack | writable⟩, _⟩ byte low high
    · change 0 < 4 ∧ sp.toNat - 0 ≤ address ∧ address + 4 ≤ sp.toNat at onStack
      omega
    · obtain ⟨region, listed, allowed, owns⟩ := writable
      obtain ⟨positive, first, last⟩ := owns
      obtain ⟨loaded, loadFirst, loadLast⟩ := contains byte low high
      have disjoint := (entry.callerOwned region listed).2.2 allowed reserved reservedMember
      rcases disjoint with h | h | h | h <;> omega

theorem allowRead {image : ExecutableImage} {sp pointer : Word} {regions : List CallerRegion}
    {region : CallerRegion}
    (listed : region ∈ regions) (readable : region.read = true)
    (owns : region.range.contains pointer.toNat 4) :
    (callPolicy image (StackRange.below sp 0) regions).read pointer.toNat 4 := by
  refine ⟨by simp, Or.inl fun byte low high => Or.inr ⟨region, listed, readable, ?_⟩⟩
  obtain ⟨_, first, last⟩ := owns
  exact ⟨by decide, by omega, by omega⟩

theorem allowWrite {image : ExecutableImage} {sp pointer : Word} {regions : List CallerRegion}
    {region : CallerRegion}
    (listed : region ∈ regions) (writable : region.write = true)
    (owns : region.range.contains pointer.toNat 4) :
    (callPolicy image (StackRange.below sp 0) regions).write pointer.toNat 4 :=
  ⟨by simp, Or.inr ⟨region, listed, writable, owns⟩⟩

open BorrowedRawVec hiding Word

theorem physical {m : Machine} {address : Nat} {rd wr : Bool}
    (access : wordAccess m address rd wr) (fits : address < 2 ^ 32) (align : address % 4 = 0)
    (selected : if write then wr = true else rd = true) :
    WordPermission m (BitVec.ofNat 32 address) write := by
  obtain ⟨map, region, loaded, matched, readable, writable⟩ := access
  have nat : (BitVec.ofNat 32 address).toNat = address := Nat.mod_eq_of_lt fits
  refine ⟨map, region, readReg_succ.mp loaded, ?_, ?_, nat.symm ▸ align⟩
  · rw [← matched]
    have eq : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, nat, BitVec.toNat_ofNat]
    rw [eq]
  · cases write
    · exact readable selected
    · exact writable selected

theorem readGrant {m : Machine} {image : ExecutableImage} {regions : List CallerRegion} {sp : Word} {address : Nat}
    (fits : address < 2 ^ 32) (align : address % 4 = 0) (access : wordAccess m address true write)
    (region : CallerRegion) (member : region ∈ regions) (mode : region.read = true)
    (owned : region.range.contains address 4) :
    (WordPolicy m (callPolicy image (StackRange.below sp 0) regions)).read address 4 := by
  let ptr := BitVec.ofNat 32 address
  have nat : ptr.toNat = address := Nat.mod_eq_of_lt fits
  rw [← nat]
  exact wordPolicyRead (allowRead member mode (nat.symm ▸ owned)) (physical access fits align rfl)

theorem writeGrant {m : Machine} {image : ExecutableImage} {regions : List CallerRegion} {sp : Word} {address : Nat} {readable : Bool}
    (fits : address < 2 ^ 32) (align : address % 4 = 0) (access : wordAccess m address readable true)
    (region : CallerRegion) (member : region ∈ regions) (mode : region.write = true)
    (owned : region.range.contains address 4) :
    (WordPolicy m (callPolicy image (StackRange.below sp 0) regions)).write address 4 := by
  let ptr := BitVec.ofNat 32 address
  have nat : ptr.toNat = address := Nat.mod_eq_of_lt fits
  rw [← nat]
  exact wordPolicyWrite (allowWrite member mode (nat.symm ▸ owned)) (physical access fits align rfl)

theorem callResult {image : ExecutableImage} {text : LinkedImage} {regions : List CallerRegion}
    (onlyText : image.program.images image.entry = [text]) {resume sp : Word} {frame origin : Machine}
    {last : Snapshot} {count : Nat}
    (entry : CallEntry image.program image.entry resume sp 0 origin)
    (registers : frame.regs = origin.regs)
    (trace : Trace text (WordPolicy origin (callPolicy image (StackRange.below sp 0) regions)) resume sp count origin (sync text.base frame last))
    (positive : 0 < count) (returned : last.pc = resume - text.base) :
    CallResult (image.program.images image.entry) (StackRange.below sp 0)
      (callPolicy image (StackRange.below sp 0) regions) resume count
      origin (sync text.base frame last) := by
  have target : text.base + last.pc = resume := by
    rw [returned, BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨positive, ?_, ?_, ?_, ?_⟩
  · rw [onlyText]
    exact trace.weaken (fun image member => member) ⟨Nat.le_refl _, Nat.le_refl _⟩
      (wordPolicyRefines _ _) (fun _ member index => entry.beforeResume (onlyText.symm ▸ member) index)
  · exact (readReg_succ.mp (syncReadPC last)).trans (congrArg some target)
  · unfold sync
    rw [readUnchanged _ _ (by decide : Register.PC ≠ Register.nextPC), writeReg_get_same]
    exact congrArg some target
  · intro reg saved
    have pc : reg ≠ .PC := fun eq => saved (eq ▸ (by decide : Register.PC ∈ CallClobbered))
    have nextPC : reg ≠ .nextPC := fun eq => saved (eq ▸ (by decide : Register.nextPC ∈ CallClobbered))
    rw [syncFrame last reg pc nextPC ?_, registers]
    intro index member eq
    apply saved
    rw [← eq]
    change index ∈ ([5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 32)) at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def entrySnapshot (machine : Machine) : Snapshot :=
  ⟨0, fun idx => match read_xreg idx machine with
    | .ok word _ => word
    | .error .. => 0⟩

theorem entryValue {machine : Machine} {idx : Fin 32} {word : Word}
    (loaded : read_xreg idx machine = .ok word machine) : (entrySnapshot machine).value idx = word := by
  change (match read_xreg idx machine with | .ok result _ => result | .error .. => 0) = word
  rw [loaded]

theorem syncEntry {program : Program} {base stop sp : Word} {machine : Machine}
    (entry : CallEntry program base stop sp 0 machine) :
    sync base machine (entrySnapshot machine) = machine := by
  apply syncSelf
  · intro idx member
    have nonzero : idx ≠ 0 := fun eq => RegisterView.nonzero (Snapshot := Snapshot) (eq ▸ member)
    obtain ⟨val, reg⟩ := entry.registers idx nonzero
    have stored : ∃ word, read_xreg idx machine = .ok word machine := by
      change idx ∈ ([5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 32)) at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨val, readXReg_succ.mpr reg⟩
    obtain ⟨word, loaded⟩ := stored
    change read_xreg idx machine = .ok ((entrySnapshot machine).value idx) machine
    rwa [entryValue loaded]
  · change machine.regs.get? Register.PC = some (base + 0#32)
    rw [BitVec.add_zero]; exact entry.pc
  · change machine.regs.get? Register.nextPC = some (base + 0#32)
    rw [BitVec.add_zero]; exact entry.nextPC

theorem offsetNat (pointer : Word) (offset : Nat)
    (fits : pointer.toNat + offset < 2 ^ 32) :
    (pointer + BitVec.ofNat 32 offset).toNat = pointer.toNat + offset := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show offset < 2 ^ 32 by omega), Nat.mod_eq_of_lt fits]

theorem storeAt {text : LinkedImage} {policy : AccessPolicy} {frame : Machine} {resume sp : Word}
    (ctx : WordContext text policy resume frame)
    (stack : frame.regs.get? Register.x2 = some sp)
    (s next : Snapshot) (index : Fin text.code.length)
    {imm : BitVec 12} {src dst : regidx} {ptr value : Word} {address : Nat}
    (op : text.code[index.val].2 = .STORE (imm, src, dst, 4))
    (pc : s.pc = BitVec.ofNat 32 (index.val * 4))
    (dstRead : read_xreg (regidx_to_fin dst) (sync text.base frame s) = .ok ptr (sync text.base frame s))
    (srcRead : read_xreg (regidx_to_fin src) (sync text.base frame s) = .ok value (sync text.base frame s))
    (addr : (ptr + imm.signExtend 32).toNat = address)
    (allowed : policy.write address 4)
    (jumps : Jumps s next (s.pc + 4#32)) :
    Trace text policy resume sp 1 (sync text.base frame s)
      (sync text.base (setWord frame address value) next) := by
  have t := ctx.sw index op pc dstRead srcRead
    (by rwa [addr]) jumps (within s stack) (by rw [addr]; exact within next stack)
  rwa [addr] at t

end Routines.BorrowedExecution
