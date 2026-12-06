import Routines.BoundedVec.Access

/-!
# The intentional panic path

Both insertions reach the canonical trap through the linked
`core::panicking::panic_fmt`. It allocates 32 bytes, stores its frame and
argument record there, and calls the panic handler, whose first word is the
canonical `unimp`. These lemmas follow that path from the first instruction
of `panic_fmt` to the trap word.
-/

namespace Routines.BoundedVec

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

def panicBase : Word := 0x8000297c
def handlerBase : Word := 0x8000016c

def panicImage : LinkedImage := ⟨panicBase, panicFmt⟩
def handlerImage : LinkedImage := ⟨handlerBase, handler⟩

/-- `panic_fmt` without its final link-writing call. -/
abbrev panicPrefix : LinkedImage := ⟨panicImage.base, panicImage.code.take 13⟩

theorem panicPrefixOf : panicPrefix.PrefixOf panicImage := ⟨rfl, List.take_prefix _ _⟩

theorem upNat {x : Word} {imm : BitVec 12} {off : Nat} (value : imm.signExtend 32 = BitVec.ofNat 32 off)
    (fits : x.toNat + off < 2 ^ 32) : (x + imm.signExtend 32).toNat = x.toNat + off := by
  rw [value, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)]
  exact Nat.mod_eq_of_lt fits

theorem downNat {x : Word} {imm : BitVec 12} {down : Nat}
    (value : imm.signExtend 32 = BitVec.ofNat 32 (2 ^ 32 - down)) (positive : 0 < down)
    (le : down ≤ x.toNat) : (x + imm.signExtend 32).toNat = x.toNat - down := by
  have := x.isLt
  rw [value, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ 32 - down < 2 ^ 32)]
  omega

theorem panicUncompressed : ∀ word ∈ panicFmt, isRVC (word.1.extractLsb' 0 16) = false := by
  decide

/-- The canonical trap word is fetched at the first handler word. -/
theorem trapFetch {frame : Machine} {resume : Word} (mode : MachineMode frame resume)
    (loaded : handlerImage.loaded frame) (value : Fin 32 → Word) :
    fetch () (sync handlerBase frame (⟨0, value⟩ : Regs)) =
        .ok (.F_Base trapWord) (sync handlerBase frame (⟨0, value⟩ : Regs)) ∧
      Sail.readReg Register.cur_privilege (sync handlerBase frame (⟨0, value⟩ : Regs)) =
        .ok .Machine (sync handlerBase frame (⟨0, value⟩ : Regs)) ∧
      get_xLPE .Machine (sync handlerBase frame (⟨0, value⟩ : Regs)) =
        .ok false (sync handlerBase frame (⟨0, value⟩ : Regs)) := by
  let platform : Platform Regs handler handlerBase frame [] resume (fun _ => 0) :=
    Platform.ofCodeImage mode loaded (by simp)
  obtain ⟨misa, read⟩ := platform.misaAt ⟨0, value⟩
  have word := platform.code ⟨0, value⟩ ⟨0, by decide⟩ rfl
  exact ⟨word.fetch (syncReadPC _) read (by decide), platform.privilegeAt _, platform.landingPadAt _⟩

theorem trapPC (frame : Machine) (value : Fin 32 → Word) :
    (sync handlerBase frame (⟨0, value⟩ : Regs)).regs.get? Register.PC = some handlerBase := by
  have pc := readReg_succ.mp (syncReadPC (base := handlerBase) (frame := frame) (⟨0, value⟩ : Regs))
  simpa using pc

section

variable {image : ExecutableImage} {regions : List CallerRegion} {resume spE : Word}
  {stackBytes : Nat} {m frame : Machine}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- `panic_fmt` from its first instruction to the canonical trap word. Its
stores stay in the 32 bytes below the caller's stack pointer. -/
theorem panicRun (entry : MachineEntry image resume spE stackBytes regions m)
    (member : panicImage ∈ image.program.images image.entry)
    (reserved : ReservedText image panicImage)
    (mode : MachineMode frame resume)
    (multiply : ∃ misa, Sail.readReg Register.misa frame = .ok misa frame ∧ _get_Misa_M misa = 1#1)
    (loaded : panicImage.loaded frame)
    (samePma : frame.regs.get? Register.pma_regions = m.regs.get? Register.pma_regions)
    (value : Fin 32 → Word)
    (low : spE.toNat - stackBytes + 32 ≤ (value 2).toNat) (high : (value 2).toNat ≤ spE.toNat)
    (aligned : (value 2).toNat % 16 = 0) :
    ∃ (memory : ByteMemory) (last : Regs) (final : Fin 32 → Word),
      LinkedTrace [panicPrefix] (StackRange.below spE stackBytes) (Policy image spE stackBytes regions m)
        resume 13 (sync panicBase frame (⟨0, value⟩ : Regs))
        (sync panicBase { frame with mem := memory } last) ∧
      LinkedTrace [panicImage] (StackRange.below spE stackBytes) (Policy image spE stackBytes regions m)
        resume 1 (sync panicBase { frame with mem := memory } last)
        (sync handlerBase { frame with mem := memory } (⟨0, final⟩ : Regs)) ∧
      (∀ pc, (sync panicBase { frame with mem := memory } last).regs.get? Register.PC = some pc →
        pc + 4 ≠ handlerBase) ∧
      ∀ byte, byte < (value 2).toNat - 32 ∨ (value 2).toNat ≤ byte → memory[byte]? = frame.mem[byte]? := by
  have spLt := (value 2).isLt
  let P := Policy image spE stackBytes regions m
  let R := StackRange.below spE stackBytes
  have ctxOf : ∀ {current : Machine}, current.regs = frame.regs → MachineMode current resume →
      panicImage.loaded current →
      Riscfree.RV32.WordContext panicPrefix P resume current := by
    intro current regs currentMode currentLoaded
    refine takeContext entry member 13 reserved currentMode ?_ currentLoaded panicFmtDecodes
      panicUncompressed (by rw [regs]; exact samePma)
    obtain ⟨misa, read, ext⟩ := multiply
    exact ⟨misa, readReg_succ.mpr (by rw [regs]; exact readReg_succ.mp read), ext⟩
  let q : Word := value 2 + (0xfe0 : BitVec 12).signExtend 32
  have qNat : q.toNat = (value 2).toNat - 32 := downNat (by decide) (by decide) (by omega)
  have write : ∀ (imm : BitVec 12) (off width : Nat), width ∈ [1, 2, 4] →
      imm.signExtend 32 = BitVec.ofNat 32 off → off + width ≤ 32 → off % width = 0 →
      P.write (q + imm.signExtend 32).toNat width ∧
        AccessPermission m (q + imm.signExtend 32).toNat width true := by
    intro imm off width size immValue fits offAligned
    rw [upNat immValue (by omega)]
    have alignedAt : (q.toNat + off) % width = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at size
      rcases size with rfl | rfl | rfl <;> omega
    exact ⟨stackWrite entry size (by omega) (by omega) alignedAt,
      stackPermission entry size (by omega) (by omega) alignedAt true⟩
  have inRange : ∀ {s : Regs}, s.value 2 = value 2 ∨ s.value 2 = q → SpIn R s := by
    intro s current
    rcases current with same | same <;> rw [SpIn, same] <;> simp only [R, StackRange.below] <;> omega
  -- The text of `panic_fmt` is outside the call's stack.
  have textApart : ∀ byte, spE.toNat - stackBytes ≤ byte → byte < spE.toNat →
      byte < panicBase.toNat ∨ panicBase.toNat + 4 * panicFmt.length ≤ byte := by
    intro byte first last
    by_contra inside
    apply entry.call.textOutsideStack byte ⟨panicImage, member, by
      simp only [LinkedImage.contains, panicImage]; omega⟩
    exact ⟨by decide, first, by simp only [StackRange.below]; omega⟩
  have b0 : q.toNat + 0 = (value 2).toNat - 32 := by omega
  let b := q.toNat
  let s0 : Regs := ⟨0, value⟩
  let s1 : Regs := s0.put 2 q
  let s2 : Regs := s1.go 8
  let f1 := setWord frame (b + 28) (value 1)
  let s3 : Regs := s2.go 12
  let f2 := setWord f1 (b + 24) (value 8)
  let s4 : Regs := s3.put 8 (q + (32 : BitVec 12).signExtend 32)
  let s5 : Regs := s4.go 20
  let f3 := setWord f2 (b + 8) (value 11)
  let s6 : Regs := s5.go 24
  let f4 := setWord f3 (b + 4) (value 10)
  let s7 : Regs := s6.put 10 (q + (4 : BitVec 12).signExtend 32)
  let s8 : Regs := s7.put 11 (0 + (1 : BitVec 12).signExtend 32)
  let s9 : Regs := s8.go 36
  let f5 := setWord f4 (b + 12) (q + (4 : BitVec 12).signExtend 32)
  let s10 : Regs := s9.go 40
  let f6 := setWord f5 (b + 16) (value 12)
  let s11 : Regs := s10.go 44
  let f7 := setHalf f6 (b + 20) ((0 + (1 : BitVec 12).signExtend 32).setWidth 16)
  let s12 : Regs := s11.put 10 (q + (12 : BitVec 12).signExtend 32)
  let s13 : Regs := s12.put 1 0x7ffff9ac
  let target : Word := handlerBase - panicBase
  let s14 : Regs := (s13.put 1 (panicImage.base + s13.pc + 4)).go target
  have spq : ∀ {s : Regs}, s.value 2 = q → SpIn R s := fun same => inRange (Or.inr same)
  have at2 : ∀ (s : Regs), s.value 2 = q → ∀ (imm : BitVec 12) (off : Nat),
      imm.signExtend 32 = BitVec.ofNat 32 off → off < 32 →
      (s.get (regidx_to_fin (reg 2)) + imm.signExtend 32).toNat = b + off := by
    intro s same imm off immValue small
    rw [fin2, Regs.get, if_neg (by decide), same]
    exact upNat immValue (by omega)
  have st : ∀ (imm : BitVec 12) (off : Nat), imm.signExtend 32 = BitVec.ofNat 32 off →
      off + 4 ≤ 32 → off % 4 = 0 → P.write (b + off) 4 := by
    intro imm off immValue fits offAligned
    have allowed := (write imm off 4 (by decide) immValue fits offAligned).1
    rwa [upNat immValue (by omega)] at allowed
  have ctx0 := ctxOf rfl mode loaded
  have t1 :=
    Run.addi ctx0 (s := s0) ⟨0, by decide⟩ rfl rfl (by decide) (by decide)
      (inRange (Or.inl rfl)) (spq rfl)
  have w1 := st 28 28 (by decide) (by decide) (by decide)
  have t2 :=
    Run.sw ctx0 (s := s1) ⟨1, by decide⟩ rfl rfl (at2 s1 rfl 28 28 (by decide) (by decide)) (value := value 1) rfl w1 (spq rfl)
  have ctx1 := ctx0.afterStore (address := b + 28) (value 1) w1
  have w2 := st 24 24 (by decide) (by decide) (by decide)
  have t3 :=
    Run.sw ctx1 (s := s2) ⟨2, by decide⟩ rfl rfl (at2 s2 rfl 24 24 (by decide) (by decide)) (value := value 8) rfl w2 (spq rfl)
  have ctx2 := ctx1.afterStore (address := b + 24) (value 8) w2
  have t4 :=
    Run.addi ctx2 (s := s3) ⟨3, by decide⟩ rfl rfl (by decide) (by decide) (spq rfl) (spq rfl)
  have w3 := st 8 8 (by decide) (by decide) (by decide)
  have t5 :=
    Run.sw ctx2 (s := s4) ⟨4, by decide⟩ rfl rfl (at2 s4 rfl 8 8 (by decide) (by decide)) (value := value 11) rfl w3 (spq rfl)
  have ctx3 := ctx2.afterStore (address := b + 8) (value 11) w3
  have w4 := st 4 4 (by decide) (by decide) (by decide)
  have t6 :=
    Run.sw ctx3 (s := s5) ⟨5, by decide⟩ rfl rfl (at2 s5 rfl 4 4 (by decide) (by decide)) (value := value 10) rfl w4 (spq rfl)
  have ctx4 := ctx3.afterStore (address := b + 4) (value 10) w4
  have t7 :=
    Run.addi ctx4 (s := s6) ⟨6, by decide⟩ rfl rfl (by decide) (by decide) (spq rfl) (spq rfl)
  have t8 :=
    Run.addi ctx4 (s := s7) ⟨7, by decide⟩ rfl rfl (by decide) (by decide) (spq rfl) (spq rfl)
  have w5 := st 12 12 (by decide) (by decide) (by decide)
  have t9 :=
    Run.sw ctx4 (s := s8) ⟨8, by decide⟩ rfl rfl (at2 s8 rfl 12 12 (by decide) (by decide)) (value := q + (4 : BitVec 12).signExtend 32) rfl w5 (spq rfl)
  have ctx5 := ctx4.afterStore (address := b + 12) (q + (4 : BitVec 12).signExtend 32) w5
  have w6 := st 16 16 (by decide) (by decide) (by decide)
  have t10 :=
    Run.sw ctx5 (s := s9) ⟨9, by decide⟩ rfl rfl (at2 s9 rfl 16 16 (by decide) (by decide)) (value := value 12) rfl w6 (spq rfl)
  have ctx6 := ctx5.afterStore (address := b + 16) (value 12) w6
  have w7 := write 20 20 2 (by decide) (by decide) (by decide) (by decide)
  rw [upNat (show (20 : BitVec 12).signExtend 32 = BitVec.ofNat 32 20 by decide) (by omega)] at w7
  have t11 :=
    Run.sh ctx6 (s := s10) ⟨10, by decide⟩ rfl rfl (at2 s10 rfl 20 20 (by decide) (by decide)) w7.1 w7.2
      samePma (spq rfl)
  have ctx7 := ctx6.afterHalfStore (b + 20) ((0 + (1 : BitVec 12).signExtend 32).setWidth 16) (by
    have bNat : b = (value 2).toNat - 32 := qNat
    have apart := textApart (b + 20) (by omega) (by omega)
    have apart' := textApart (b + 21) (by omega) (by omega)
    have length : panicFmt.length = 14 := rfl
    show b + 20 + 2 ≤ panicBase.toNat ∨ panicBase.toNat + 4 * 13 ≤ b + 20
    omega)
  have t12 :=
    Run.addi ctx7 (s := s11) ⟨11, by decide⟩ rfl rfl (by decide) (by decide) (spq rfl) (spq rfl)
  have t13 :=
    Run.auipc ctx7 (s := s12) (value := 0x7ffff9ac) ⟨12, by decide⟩ rfl rfl (by decide) (spq rfl) (spq rfl)
  -- The memory left by these stores.
  have kept : ∀ byte, byte < (value 2).toNat - 32 ∨ (value 2).toNat ≤ byte →
      f7.mem[byte]? = frame.mem[byte]? := by
    intro byte outside
    change (Riscfree.RV32.storeHalf (storeWord (storeWord (storeWord (storeWord (storeWord
      (storeWord frame.mem (b + 28) (value 1)) (b + 24) (value 8)) (b + 8) (value 11)) (b + 4) (value 10))
      (b + 12) _) (b + 16) (value 12)) (b + 20) _)[byte]? = _
    rw [storeHalfOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
      storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
      storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
      storeWordOutside _ _ _ _ (by omega)]
  have fullLoaded : panicImage.loaded f7 := by
    refine loaded.withMemory _ fun byte first last => kept byte ?_
    have apart := textApart
    simp only [panicImage] at first last
    by_contra inside
    have := apart byte (by omega) (by omega)
    omega
  have fullCtx : Riscfree.RV32.WordContext panicImage P resume f7 :=
    pmaContext entry member (LinkedImage.prefixOfSelf _) reserved (mode.withMemory _)
      (by
        obtain ⟨misa, read, ext⟩ := multiply
        exact ⟨misa, readReg_succ.mpr ((readReg_succ (state := frame)).mp read :
          f7.regs.get? Register.misa = some misa), ext⟩)
      fullLoaded panicFmtDecodes panicUncompressed samePma
  have ra : s13.value 1 = 0x7ffff9ac#32 := rfl
  have t14 :=
    Run.call fullCtx (s := s13) (target := target) ⟨13, by decide⟩ rfl rfl
      (by rw [ra]; decide) (by rw [ra]; decide) (spq rfl)
  have rebased : sync panicBase f7 s14 = sync handlerBase f7 (⟨0, s14.value⟩ : Regs) :=
    syncRebase f7 (fun _ _ => rfl) (show panicBase + target = handlerBase + 0 by decide)
  refine ⟨f7.mem, s13, s14.value, ?_, rebased ▸ t14, ?_, kept⟩
  · exact t1.append (t2.append (t3.append (t4.append (t5.append (t6.append (t7.append (t8.append
      (t9.append (t10.append (t11.append (t12.append t13)))))))))))
  · intro pc atPC
    have actual := readReg_succ.mp (syncReadPC (base := panicBase) (frame := f7) s13)
    have same : some (panicBase + RegisterView.pc s13) = some pc := actual.symm.trans atPC
    rw [Option.some.injEq] at same
    subst same
    change panicBase + (52 : Word) + 4 ≠ handlerBase
    decide
end

end Routines.BoundedVec
