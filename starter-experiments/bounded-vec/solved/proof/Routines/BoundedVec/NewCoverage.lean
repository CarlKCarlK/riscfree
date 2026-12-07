import Routines.BoundedVec.New

namespace Routines.BoundedVecNew

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 BorrowedRawVec

private def callerArgs (capacity : Word) : Storage := ⟨0x90000000, 4, capacity⟩

private def state (base capacity : Word) : Concrete.Snapshot :=
  ⟨base, fun reg => if reg = 1 then 0x2000 else if reg = 2 then 0x90001000 else
    if reg = 10 then 0x90000000 else if reg = 11 then 4 else if reg = 12 then capacity else 0⟩

private def frame (base : Word) : Machine :=
  Witness.machine program.main [] [] base

private theorem system (base : Word) : Concrete.System (frame base) :=
  Concrete.witnessSystem program.main [] base

private theorem access (base capacity : Word) (address : Nat) (fits : address + 4 ≤ 2 ^ 32) :
    wordAccess (sync 0 (frame base) (state base capacity)) address false true := by
  refine ⟨[wholeSpaceRegion], wholeSpaceRegion, (system base).pmaAt (state base capacity), ?_,
    fun _ => rfl, fun _ => rfl⟩
  have logical : (BitVec.ofNat 32 address).toNat = address := Nat.mod_eq_of_lt (by omega)
  have matched := wholeSpaceMatches (BitVec.ofNat 32 address) 4 (by decide)
    (by rw [logical]; exact fits)
  have eq : (BitVec.ofNat 32 address).setWidth 34 = BitVec.ofNat 34 address := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, logical, BitVec.toNat_ofNat]
  simpa only [eq] using matched

set_option maxRecDepth 4096 in
theorem covers {Element : Type} (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop)
    (base : Word) (aligned : base.toNat % 4 = 0)
    (lower : 0x80000000 ≤ base.toNat) (upper : base.toNat + 16 ≤ 0x8000381c) :
    CoversDomain (BoundedVec.newBehavior stride elementAt) (image base) 0 := by
  intro cap domain
  change stride * cap.toNat < 2 ^ 31 at domain
  let m := sync 0 (frame base) (state base cap)
  refine ⟨callerArgs cap, 0x2000, 0x90001000, m, domain, ?_, ?_⟩
  · refine ⟨⟨(readReg_succ (reg := Register.x10)).mp (syncRead (state base cap) (index := 10) (by decide)),
      (readReg_succ (reg := Register.x11)).mp (syncRead (state base cap) (index := 11) (by decide)),
      (readReg_succ (reg := Register.x12)).mp (syncRead (state base cap) (index := 12) (by decide)),
      rfl, ?_, access _ _ _ (by simp [callerArgs]), access _ _ _ (by simp [callerArgs]),
      access _ _ _ (by simp [callerArgs])⟩, ?_⟩
    rotate_left
    · change 4 + stride * cap.toNat < 2 ^ 32
      omega
    refine ⟨by simp [callerArgs], by simp [callerArgs], by simp [callerArgs],
      by simp [callerArgs], by simp [callerArgs], ?_, ?_⟩
    · change 4 + stride * cap.toNat ≤ 2 ^ 32
      omega
    · right; right; right
      change 4 + stride * cap.toNat ≤ 0x90000000
      omega
  · have unowned : ∀ region ∈ (BoundedVec.newBehavior stride elementAt).regions (callerArgs cap),
        region.owned = false := by
      simp [BoundedVec.newBehavior, BorrowedRawVec.newSpec]
    have allocations := MachineEntry.allocations_of_unowned (image := image base) (machine := m) unowned
    refine ⟨?_, ⟨_, Concrete.System.misaAt (system base) (state base cap), by decide⟩,
      by simp [image], fun _ _ => Or.inr (Or.inl rfl), ?_, allocations.1, allocations.2⟩
    · apply (system base).callEntry (state base cap) program 0
      · intro text member
        change text ∈ [Routines.BoundedVecNew.text base] at member
        rw [List.mem_singleton.mp member]
        have valid : Witness.Valid [] := by intro entry h; cases h
        apply Witness.image _ [] valid _ aligned
        change base.toNat + 16 ≤ 2 ^ 32
        omega
      · simp [Program.Disjoint, Program.images, BoundedVecU32New.program]
      · intro ⟨text, member, inside⟩
        change text ∈ [Routines.BoundedVecNew.text base] at member
        rw [List.mem_singleton.mp member] at inside
        change base.toNat ≤ 0x2000 ∧ _ at inside
        omega
      · simp [state]
      · exact Nat.zero_le _
      · intro byte _ inside
        change 0 < 1 ∧ 0x90001000 ≤ byte ∧ byte + 1 ≤ 0x90001000 at inside
        omega
      · change (0x2000 : Word) &&& 4294967294 = 0x2000; decide
      · have ra : (state base cap).value 1 = 0x2000 := rfl
        rw [ra]
        exact (show getElem (0x2000#32) 1 (of_decide_eq_true rfl) = false by decide)
    · intro region member
      change region ∈ [⟨headerRange (callerArgs cap), false, true, false⟩,
        ⟨backingRange stride (callerArgs cap), false, false, false⟩] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · refine ⟨by simp [headerRange, callerArgs], Or.inr (Or.inl rfl), ?_⟩
        intro _ claimed member
        simp only [image, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact Or.inr (Or.inr (Or.inl (by simp [headerRange, callerArgs])))
      · refine ⟨?_, Or.inr (Or.inl rfl), by simp⟩
        change 4 + stride * cap.toNat ≤ 2 ^ 32
        omega

end Routines.BoundedVecNew
