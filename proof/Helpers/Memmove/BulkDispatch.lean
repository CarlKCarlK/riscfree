import Helpers.Memmove.ShortDispatch

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/BulkDispatch.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

private abbrev Trace (base : Word) (range : StackRange) (policy : AccessPolicy) (stop : Word) :=
  LinkedTrace [text base] range policy stop

private theorem readZero (s : Cursor) (base : Word) (frame : Machine) :
    read_xreg 0 (sync base frame s) = .ok 0 (sync base frame s) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem forwardBulk {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 148)
    (bulk : 16 ≤ (s.value 12).toNat)
    (positive : (s.value 10).toNat < (s.value 10 + s.value 12).toNat)
    (negAligned : (-s.value 10) &&& 3#32 = 0)
    (srcAligned : s.value 11 &&& 3#32 = 0)
    (countAligned : s.value 12 &&& 0xfffffffc#32 = s.value 12) :
    ∃ (next : Cursor), next.pc = 364 ∧ next.value 10 = s.value 10 ∧
      next.value 16 = s.value 11 ∧ next.value 14 = s.value 10 ∧
      next.value 13 = s.value 10 + s.value 12 ∧ next.value 12 = s.value 12 ∧
      next.value 15 = s.value 12 ∧ next.value 11 = s.value 11 ∧
      Trace base range policy stop 14 (sync base frame s) (sync base frame next) := by
  have w := fun snapshot => within (base := base) snapshot stack
  let s1 := put s 13 (16)
  have edge1 : Trace base range policy stop 1 (sync base frame s) (sync base frame s1) := by
    refine ctx.addi ⟨37, by change 37 < body.length; decide⟩ rfl pc
      (readZero s base frame) (by decide) (show Writes s s1 13 (0#32 + 16#32) from by
        exact putWrites _ _ _) (w _) (w _)
  have p1 : s1.pc = 152 := by simp [s1, put, pc ]
  let s2 := jump s1 156
  have edge2 : Trace base range policy stop 1 (sync base frame s1) (sync base frame s2) := by
    let index : Fin (text base).code.length := ⟨38, by change 38 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s1 index p1
    apply ctx.pureOne index p1 _ (w _) (w _) (by rfl)
    have taken : Jumps s1 s2 (if (s.value 12).toNat < 16 then s1.pc + 144#32 else s1.pc + 4#32) := by
      rw [if_neg (Nat.not_lt_of_ge bulk), p1]
      exact jumpWrites _ _
    exact ctx.platform.bltu fetch decode (syncRead s1 (index := 12) (by decide)) (syncRead s1 (index := 13) (by decide))
      (by change (s1.pc + 144#32).toNat % 4 = 0; rw [p1]; decide) taken
  have p2 : s2.pc = 156 := by rfl
  let s3 := put s2 13 (-s.value 10)
  have edge3 : Trace base range policy stop 1 (sync base frame s2) (sync base frame s3) := by
    let index : Fin (text base).code.length := ⟨39, by change 39 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s2 index p2
    apply ctx.pureOne index p2 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (readZero s2 base frame) (syncRead s2 (index := 10) (by decide)) (by decide)
      (show Writes s2 s3 13 ((0#32 - s.value 10)) from by
        rw [BitVec.zero_sub]
        exact putWrites _ _ _)
  have p3 : s3.pc = 160 := by simp [s3, put, p2 ]
  let s4 := put s3 13 (0)
  have edge4 : Trace base range policy stop 1 (sync base frame s3) (sync base frame s4) := by
    let index : Fin (text base).code.length := ⟨40, by change 40 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s3 index p3
    apply ctx.pureOne index p3 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s3 (index := 13) (by decide)) (by decide)
      (show Writes s3 s4 13 ((-s.value 10) &&& 3#32) from by
        rw [negAligned]
        exact putWrites _ _ _)
  have p4 : s4.pc = 164 := by simp [s4, put, p3 ]
  let s5 := put s4 14 (s.value 10)
  have edge5 : Trace base range policy stop 1 (sync base frame s4) (sync base frame s5) := by
    let index : Fin (text base).code.length := ⟨41, by change 41 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s4 index p4
    apply ctx.pureOne index p4 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s4 (index := 10) (by decide)) (syncRead s4 (index := 13) (by decide)) (by decide)
      (show Writes s4 s5 14 ((s.value 10 + 0#32)) from by
        rw [BitVec.add_zero]
        exact putWrites _ _ _)
  have p5 : s5.pc = 168 := by simp [s5, put, p4 ]
  let s6 := jump s5 208
  have edge6 : Trace base range policy stop 1 (sync base frame s5) (sync base frame s6) := by
    let index : Fin (text base).code.length := ⟨42, by change 42 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s5 index p5
    apply ctx.pureOne index p5 _ (w _) (w _) (by rfl)
    have taken : Jumps s5 s6 (if (s.value 10).toNat ≤ (s.value 10).toNat then s5.pc + 40#32 else s5.pc + 4#32) := by
      rw [if_pos (Nat.le_refl _), p5]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead s5 (index := 10) (by decide)) (syncRead s5 (index := 14) (by decide))
      (by change (s5.pc + 40#32).toNat % 4 = 0; rw [p5]; decide) taken
  have p6 : s6.pc = 208 := by rfl
  let s7 := put s6 11 (s.value 11)
  have edge7 : Trace base range policy stop 1 (sync base frame s6) (sync base frame s7) := by
    let index : Fin (text base).code.length := ⟨52, by change 52 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s6 index p6
    apply ctx.pureOne index p6 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s6 (index := 11) (by decide)) (syncRead s6 (index := 13) (by decide)) (by decide)
      (show Writes s6 s7 11 ((s.value 11 + 0#32)) from by
        rw [BitVec.add_zero]
        exact putWrites _ _ _)
  have p7 : s7.pc = 212 := by simp [s7, put, p6 ]
  let s8 := put s7 12 (s.value 12)
  have edge8 : Trace base range policy stop 1 (sync base frame s7) (sync base frame s8) := by
    let index : Fin (text base).code.length := ⟨53, by change 53 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s7 index p7
    apply ctx.pureOne index p7 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (syncRead s7 (index := 12) (by decide)) (syncRead s7 (index := 13) (by decide)) (by decide)
      (show Writes s7 s8 12 ((s.value 12 - 0#32)) from by
        rw [BitVec.sub_zero]
        exact putWrites _ _ _)
  have p8 : s8.pc = 216 := by simp [s8, put, p7 ]
  let s9 := put s8 15 (s.value 12)
  have edge9 : Trace base range policy stop 1 (sync base frame s8) (sync base frame s9) := by
    let index : Fin (text base).code.length := ⟨54, by change 54 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s8 index p8
    apply ctx.pureOne index p8 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s8 (index := 12) (by decide)) (by decide)
      (show Writes s8 s9 15 (s.value 12 &&& 0xfffffffc#32) from by
        rw [countAligned]
        exact putWrites _ _ _)
  have p9 : s9.pc = 220 := by simp [s9, put, p8 ]
  let s10 := put s9 5 (0)
  have edge10 : Trace base range policy stop 1 (sync base frame s9) (sync base frame s10) := by
    let index : Fin (text base).code.length := ⟨55, by change 55 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s9 index p9
    apply ctx.pureOne index p9 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s9 (index := 11) (by decide)) (by decide)
      (show Writes s9 s10 5 (s.value 11 &&& 3#32) from by
        rw [srcAligned]
        exact putWrites _ _ _)
  have p10 : s10.pc = 224 := by simp [s10, put, p9 ]
  let s11 := put s10 13 (s.value 10 + s.value 12)
  have edge11 : Trace base range policy stop 1 (sync base frame s10) (sync base frame s11) := by
    let index : Fin (text base).code.length := ⟨56, by change 56 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s10 index p10
    apply ctx.pureOne index p10 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s10 (index := 14) (by decide)) (syncRead s10 (index := 15) (by decide)) (by decide)
      (putWrites _ _ _)
  have p11 : s11.pc = 228 := by simp [s11, put, p10 ]
  let s12 := jump s11 356
  have edge12 : Trace base range policy stop 1 (sync base frame s11) (sync base frame s12) := by
    let index : Fin (text base).code.length := ⟨57, by change 57 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s11 index p11
    apply ctx.pureOne index p11 _ (w _) (w _) (by rfl)
    have taken : Jumps s11 s12 (if 0#32 = 0#32 then s11.pc + 128#32 else s11.pc + 4#32) := by
      rw [if_pos rfl, p11]
      exact jumpWrites _ _
    exact ctx.platform.beq fetch decode (syncRead s11 (index := 5) (by decide)) (readZero s11 base frame)
      (by intro _; change (s11.pc + 128#32).toNat % 4 = 0; rw [p11]; decide) taken
  have p12 : s12.pc = 356 := by rfl
  let s13 := jump s12 360
  have edge13 : Trace base range policy stop 1 (sync base frame s12) (sync base frame s13) := by
    let index : Fin (text base).code.length := ⟨89, by change 89 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s12 index p12
    apply ctx.pureOne index p12 _ (w _) (w _) (by rfl)
    have taken : Jumps s12 s13 (if (s.value 10 + s.value 12).toNat ≤ (s.value 10).toNat then s12.pc + 576#32 else s12.pc + 4#32) := by
      rw [if_neg (Nat.not_le_of_lt positive), p12]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead s12 (index := 14) (by decide)) (syncRead s12 (index := 13) (by decide))
      (by change (s12.pc + 576#32).toNat % 4 = 0; rw [p12]; decide) taken
  have p13 : s13.pc = 360 := by rfl
  let s14 := put s13 16 (s.value 11)
  have edge14 : Trace base range policy stop 1 (sync base frame s13) (sync base frame s14) := by
    refine ctx.addi ⟨90, by change 90 < body.length; decide⟩ rfl p13
      (syncRead s13 (index := 11) (by decide)) (by decide) (show Writes s13 s14 16 (s.value 11 + 0#32) from by
        rw [BitVec.add_zero]
        exact putWrites _ _ _) (w _) (w _)
  exact ⟨s14, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    edge1.append (edge2.append (edge3.append (edge4.append (edge5.append (edge6.append (edge7.append (edge8.append (edge9.append (edge10.append (edge11.append (edge12.append (edge13.append (edge14)))))))))))))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem backwardBulk {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 16)
    (bulk : 16 ≤ (s.value 12).toNat)
    (positive : (s.value 10).toNat < (s.value 10 + s.value 12).toNat)
    (endLow : (s.value 10 + s.value 12) &&& 3#32 = 0)
    (endHigh : (s.value 10 + s.value 12) &&& 0xfffffffc#32 = s.value 10 + s.value 12)
    (srcEndLow : (s.value 11 + s.value 12) &&& 3#32 = 0)
    (countAligned : s.value 12 &&& 0xfffffffc#32 = s.value 12) :
    ∃ (next : Cursor), next.pc = 328 ∧ next.value 10 = s.value 10 ∧
      next.value 11 = s.value 11 + s.value 12 - 4 ∧ next.value 12 = s.value 10 + s.value 12 ∧
      next.value 7 = s.value 10 ∧ next.value 13 = s.value 10 + s.value 12 ∧
      next.value 14 = s.value 11 + s.value 12 ∧ next.value 15 = s.value 12 ∧
      next.value 16 = -s.value 12 ∧
      Trace base range policy stop 19 (sync base frame s) (sync base frame next) := by
  have w := fun snapshot => within (base := base) snapshot stack
  let s1 := put s 13 (16)
  have edge1 : Trace base range policy stop 1 (sync base frame s) (sync base frame s1) := by
    refine ctx.addi ⟨4, by change 4 < body.length; decide⟩ rfl pc
      (readZero s base frame) (by decide) (show Writes s s1 13 (0#32 + 16#32) from by
        exact putWrites _ _ _) (w _) (w _)
  have p1 : s1.pc = 20 := by simp [s1, put, pc ]
  let s2 := put s1 17 (s.value 10 + s.value 12)
  have edge2 : Trace base range policy stop 1 (sync base frame s1) (sync base frame s2) := by
    let index : Fin (text base).code.length := ⟨5, by change 5 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s1 index p1
    apply ctx.pureOne index p1 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s1 (index := 10) (by decide)) (syncRead s1 (index := 12) (by decide)) (by decide)
      (putWrites _ _ _)
  have p2 : s2.pc = 24 := by simp [s2, put, p1 ]
  let s3 := put s2 14 (s.value 11 + s.value 12)
  have edge3 : Trace base range policy stop 1 (sync base frame s2) (sync base frame s3) := by
    let index : Fin (text base).code.length := ⟨6, by change 6 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s2 index p2
    apply ctx.pureOne index p2 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s2 (index := 11) (by decide)) (syncRead s2 (index := 12) (by decide)) (by decide)
      (putWrites _ _ _)
  have p3 : s3.pc = 28 := by simp [s3, put, p2 ]
  let s4 := jump s3 32
  have edge4 : Trace base range policy stop 1 (sync base frame s3) (sync base frame s4) := by
    let index : Fin (text base).code.length := ⟨7, by change 7 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s3 index p3
    apply ctx.pureOne index p3 _ (w _) (w _) (by rfl)
    have taken : Jumps s3 s4 (if (s.value 12).toNat < 16 then s3.pc + 776#32 else s3.pc + 4#32) := by
      rw [if_neg (Nat.not_lt_of_ge bulk), p3]
      exact jumpWrites _ _
    exact ctx.platform.bltu fetch decode (syncRead s3 (index := 12) (by decide)) (syncRead s3 (index := 13) (by decide))
      (by change (s3.pc + 776#32).toNat % 4 = 0; rw [p3]; decide) taken
  have p4 : s4.pc = 32 := by rfl
  let s5 := put s4 15 (0)
  have edge5 : Trace base range policy stop 1 (sync base frame s4) (sync base frame s5) := by
    let index : Fin (text base).code.length := ⟨8, by change 8 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s4 index p4
    apply ctx.pureOne index p4 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s4 (index := 17) (by decide)) (by decide)
      (show Writes s4 s5 15 ((s.value 10 + s.value 12) &&& 3#32) from by
        rw [endLow]
        exact putWrites _ _ _)
  have p5 : s5.pc = 36 := by simp [s5, put, p4 ]
  let s6 := put s5 13 (s.value 10 + s.value 12)
  have edge6 : Trace base range policy stop 1 (sync base frame s5) (sync base frame s6) := by
    let index : Fin (text base).code.length := ⟨9, by change 9 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s5 index p5
    apply ctx.pureOne index p5 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s5 (index := 17) (by decide)) (by decide)
      (show Writes s5 s6 13 ((s.value 10 + s.value 12) &&& 0xfffffffc#32) from by
        rw [endHigh]
        exact putWrites _ _ _)
  have p6 : s6.pc = 40 := by simp [s6, put, p5 ]
  let s7 := put s6 5 (0)
  have edge7 : Trace base range policy stop 1 (sync base frame s6) (sync base frame s7) := by
    let index : Fin (text base).code.length := ⟨10, by change 10 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s6 index p6
    apply ctx.pureOne index p6 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (readZero s6 base frame) (syncRead s6 (index := 15) (by decide)) (by decide)
      (show Writes s6 s7 5 ((0#32 - 0#32)) from by
        exact putWrites _ _ _)
  have p7 : s7.pc = 44 := by simp [s7, put, p6 ]
  let s8 := jump s7 84
  have edge8 : Trace base range policy stop 1 (sync base frame s7) (sync base frame s8) := by
    let index : Fin (text base).code.length := ⟨11, by change 11 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s7 index p7
    apply ctx.pureOne index p7 _ (w _) (w _) (by rfl)
    have taken : Jumps s7 s8 (if (s.value 10 + s.value 12).toNat ≤ (s.value 10 + s.value 12).toNat then s7.pc + 40#32 else s7.pc + 4#32) := by
      rw [if_pos (Nat.le_refl _), p7]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead s7 (index := 13) (by decide)) (syncRead s7 (index := 17) (by decide))
      (by change (s7.pc + 40#32).toNat % 4 = 0; rw [p7]; decide) taken
  have p8 : s8.pc = 84 := by rfl
  let s9 := put s8 14 (s.value 11 + s.value 12)
  have edge9 : Trace base range policy stop 1 (sync base frame s8) (sync base frame s9) := by
    let index : Fin (text base).code.length := ⟨21, by change 21 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s8 index p8
    apply ctx.pureOne index p8 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s8 (index := 14) (by decide)) (syncRead s8 (index := 5) (by decide)) (by decide)
      (show Writes s8 s9 14 ((s.value 11 + s.value 12 + 0#32)) from by
        rw [BitVec.add_zero]
        exact putWrites _ _ _)
  have p9 : s9.pc = 88 := by simp [s9, put, p8 ]
  let s10 := put s9 15 (s.value 12)
  have edge10 : Trace base range policy stop 1 (sync base frame s9) (sync base frame s10) := by
    let index : Fin (text base).code.length := ⟨22, by change 22 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s9 index p9
    apply ctx.pureOne index p9 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (syncRead s9 (index := 12) (by decide)) (syncRead s9 (index := 15) (by decide)) (by decide)
      (show Writes s9 s10 15 ((s.value 12 - 0#32)) from by
        rw [BitVec.sub_zero]
        exact putWrites _ _ _)
  have p10 : s10.pc = 92 := by simp [s10, put, p9 ]
  let s11 := put s10 7 (s.value 12)
  have edge11 : Trace base range policy stop 1 (sync base frame s10) (sync base frame s11) := by
    let index : Fin (text base).code.length := ⟨23, by change 23 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s10 index p10
    apply ctx.pureOne index p10 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s10 (index := 15) (by decide)) (by decide)
      (show Writes s10 s11 7 (s.value 12 &&& 0xfffffffc#32) from by
        rw [countAligned]
        exact putWrites _ _ _)
  have p11 : s11.pc = 96 := by simp [s11, put, p10 ]
  let s12 := put s11 6 (0)
  have edge12 : Trace base range policy stop 1 (sync base frame s11) (sync base frame s12) := by
    let index : Fin (text base).code.length := ⟨24, by change 24 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s11 index p11
    apply ctx.pureOne index p11 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s11 (index := 14) (by decide)) (by decide)
      (show Writes s11 s12 6 ((s.value 11 + s.value 12) &&& 3#32) from by
        rw [srcEndLow]
        exact putWrites _ _ _)
  have p12 : s12.pc = 100 := by simp [s12, put, p11 ]
  let s13 := put s12 16 (-s.value 12)
  have edge13 : Trace base range policy stop 1 (sync base frame s12) (sync base frame s13) := by
    let index : Fin (text base).code.length := ⟨25, by change 25 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s12 index p12
    apply ctx.pureOne index p12 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (readZero s12 base frame) (syncRead s12 (index := 7) (by decide)) (by decide)
      (show Writes s12 s13 16 ((0#32 - s.value 12)) from by
        rw [BitVec.zero_sub]
        exact putWrites _ _ _)
  have p13 : s13.pc = 104 := by simp [s13, put, p12 ]
  let s14 := put s13 7 (s.value 10)
  have edge14 : Trace base range policy stop 1 (sync base frame s13) (sync base frame s14) := by
    let index : Fin (text base).code.length := ⟨26, by change 26 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s13 index p13
    apply ctx.pureOne index p13 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (syncRead s13 (index := 13) (by decide)) (syncRead s13 (index := 7) (by decide)) (by decide)
      (show Writes s13 s14 7 ((s.value 10 + s.value 12 - s.value 12)) from by
        rw [BitVec.add_sub_cancel]
        exact putWrites _ _ _)
  have p14 : s14.pc = 108 := by simp [s14, put, p13 ]
  let s15 := jump s14 312
  have edge15 : Trace base range policy stop 1 (sync base frame s14) (sync base frame s15) := by
    let index : Fin (text base).code.length := ⟨27, by change 27 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s14 index p14
    apply ctx.pureOne index p14 _ (w _) (w _) (by rfl)
    have taken : Jumps s14 s15 (if 0#32 = 0#32 then s14.pc + 204#32 else s14.pc + 4#32) := by
      rw [if_pos rfl, p14]
      exact jumpWrites _ _
    exact ctx.platform.beq fetch decode (syncRead s14 (index := 6) (by decide)) (readZero s14 base frame)
      (by intro _; change (s14.pc + 204#32).toNat % 4 = 0; rw [p14]; decide) taken
  have p15 : s15.pc = 312 := by rfl
  let s16 := jump s15 316
  have edge16 : Trace base range policy stop 1 (sync base frame s15) (sync base frame s16) := by
    let index : Fin (text base).code.length := ⟨78, by change 78 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s15 index p15
    apply ctx.pureOne index p15 _ (w _) (w _) (by rfl)
    have taken : Jumps s15 s16 (if (s.value 10 + s.value 12).toNat ≤ (s.value 10).toNat then s15.pc + 480#32 else s15.pc + 4#32) := by
      rw [if_neg (Nat.not_le_of_lt positive), p15]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead s15 (index := 7) (by decide)) (syncRead s15 (index := 13) (by decide))
      (by change (s15.pc + 480#32).toNat % 4 = 0; rw [p15]; decide) taken
  have p16 : s16.pc = 316 := by rfl
  let s17 := put s16 11 (s.value 11 + s.value 12)
  have edge17 : Trace base range policy stop 1 (sync base frame s16) (sync base frame s17) := by
    let index : Fin (text base).code.length := ⟨79, by change 79 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s16 index p16
    apply ctx.pureOne index p16 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s16 (index := 15) (by decide)) (syncRead s16 (index := 11) (by decide)) (by decide)
      (show Writes s16 s17 11 ((s.value 12 + s.value 11)) from by
        rw [BitVec.add_comm]
        exact putWrites _ _ _)
  have p17 : s17.pc = 320 := by simp [s17, put, p16 ]
  let s18 := put s17 11 (s.value 11 + s.value 12 - 4)
  have edge18 : Trace base range policy stop 1 (sync base frame s17) (sync base frame s18) := by
    refine ctx.addi ⟨80, by change 80 < body.length; decide⟩ rfl p17
      (syncRead s17 (index := 11) (by decide)) (by decide) (show Writes s17 s18 11 ((s.value 11 + s.value 12) + (-4#32)) from by
        rw [← BitVec.sub_eq_add_neg]
        exact putWrites _ _ _) (w _) (w _)
  have p18 : s18.pc = 324 := by simp [s18, put, p17 ]
  let s19 := put s18 12 (s.value 10 + s.value 12)
  have edge19 : Trace base range policy stop 1 (sync base frame s18) (sync base frame s19) := by
    refine ctx.addi ⟨81, by change 81 < body.length; decide⟩ rfl p18
      (syncRead s18 (index := 13) (by decide)) (by decide) (show Writes s18 s19 12 (s.value 10 + s.value 12 + 0#32) from by
        rw [BitVec.add_zero]
        exact putWrites _ _ _) (w _) (w _)
  exact ⟨s19, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    edge1.append (edge2.append (edge3.append (edge4.append (edge5.append (edge6.append (edge7.append (edge8.append (edge9.append (edge10.append (edge11.append (edge12.append (edge13.append (edge14.append (edge15.append (edge16.append (edge17.append (edge18.append (edge19))))))))))))))))))⟩

set_option maxRecDepth 8192 in
theorem forwardBulkExit {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 384) (remainder : s.value 12 &&& 3#32 = 0) :
    ∃ (next : Cursor), next.pc = 972 ∧ next.value 10 = s.value 10 ∧
      Trace base range policy stop 5 (sync base frame s) (sync base frame next) := by
  have w := fun snapshot => within (base := base) snapshot stack
  let s1 := jump s 932
  have e1 : Trace base range policy stop 1 (sync base frame s) (sync base frame s1) := by
    exact ctx.jump ⟨96, by change 96 < body.length; decide⟩ rfl pc
      (by change (s.pc + 548#32).toNat % 4 = 0; rw [pc]; decide)
      (by change Jumps s s1 (s.pc + 548#32); rw [pc]; exact jumpWrites _ _) (w _) (w _)
  have p1 : s1.pc = 932 := by rfl
  let s2 := put s1 11 (s.value 11 + s.value 15)
  have e2 : Trace base range policy stop 1 (sync base frame s1) (sync base frame s2) := by
    let index : Fin (text base).code.length := ⟨233, by change 233 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s1 index p1
    apply ctx.pureOne index p1 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s1 (index := 11) (by decide)) (syncRead s1 (index := 15) (by decide)) (by decide)
      (putWrites _ _ _)
  have p2 : s2.pc = 936 := by simp [s2, put, p1]
  let s3 := put s2 12 (0)
  have e3 : Trace base range policy stop 1 (sync base frame s2) (sync base frame s3) := by
    let index : Fin (text base).code.length := ⟨234, by change 234 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s2 index p2
    apply ctx.pureOne index p2 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s2 (index := 12) (by decide)) (by decide)
      (show Writes s2 s3 12 (s.value 12 &&& 3#32) from by rw [remainder]; exact putWrites _ _ _)
  have p3 : s3.pc = 940 := by simp [s3, put, p2]
  let s4 := put s3 14 (s.value 13)
  have e4 : Trace base range policy stop 1 (sync base frame s3) (sync base frame s4) := by
    let index : Fin (text base).code.length := ⟨235, by change 235 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s3 index p3
    apply ctx.pureOne index p3 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s3 (index := 13) (by decide)) (syncRead s3 (index := 12) (by decide)) (by decide)
      (show Writes s3 s4 14 (s.value 13 + 0#32) from by rw [BitVec.add_zero]; exact putWrites _ _ _)
  have p4 : s4.pc = 944 := by simp [s4, put, p3]
  let s5 := jump s4 972
  have e5 : Trace base range policy stop 1 (sync base frame s4) (sync base frame s5) := by
    let index : Fin (text base).code.length := ⟨236, by change 236 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s4 index p4
    apply ctx.pureOne index p4 _ (w _) (w _) (by rfl)
    have taken : Jumps s4 s5 (if (s.value 13).toNat ≤ (s.value 13).toNat then s4.pc + 28#32 else s4.pc + 4#32) := by
      rw [if_pos (Nat.le_refl _), p4]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead s4 (index := 13) (by decide)) (syncRead s4 (index := 14) (by decide))
      (by change (s4.pc + 28#32).toNat % 4 = 0; rw [p4]; decide) taken
  exact ⟨s5, rfl, rfl, e1.append (e2.append (e3.append (e4.append (e5))))⟩

set_option maxRecDepth 8192 in
theorem backwardBulkExit {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 352) (remainder : s.value 15 &&& 3#32 = 0) :
    ∃ (next : Cursor), next.pc = 972 ∧ next.value 10 = s.value 10 ∧
      Trace base range policy stop 6 (sync base frame s) (sync base frame next) := by
  have w := fun snapshot => within (base := base) snapshot stack
  let s1 := jump s 792
  have e1 : Trace base range policy stop 1 (sync base frame s) (sync base frame s1) := by
    exact ctx.jump ⟨88, by change 88 < body.length; decide⟩ rfl pc
      (by change (s.pc + 440#32).toNat % 4 = 0; rw [pc]; decide)
      (by change Jumps s s1 (s.pc + 440#32); rw [pc]; exact jumpWrites _ _) (w _) (w _)
  have p1 : s1.pc = 792 := by rfl
  let s2 := put s1 17 (s.value 13 + s.value 16)
  have e2 : Trace base range policy stop 1 (sync base frame s1) (sync base frame s2) := by
    let index : Fin (text base).code.length := ⟨198, by change 198 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s1 index p1
    apply ctx.pureOne index p1 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s1 (index := 13) (by decide)) (syncRead s1 (index := 16) (by decide)) (by decide)
      (putWrites _ _ _)
  have p2 : s2.pc = 796 := by simp [s2, put, p1]
  let s3 := put s2 14 (s.value 14 + s.value 16)
  have e3 : Trace base range policy stop 1 (sync base frame s2) (sync base frame s3) := by
    let index : Fin (text base).code.length := ⟨199, by change 199 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s2 index p2
    apply ctx.pureOne index p2 _ (w _) (w _) (by rfl)
    exact Step.add fetch decode (syncRead s2 (index := 14) (by decide)) (syncRead s2 (index := 16) (by decide)) (by decide)
      (putWrites _ _ _)
  have p3 : s3.pc = 800 := by simp [s3, put, p2]
  let s4 := put s3 12 (0)
  have e4 : Trace base range policy stop 1 (sync base frame s3) (sync base frame s4) := by
    let index : Fin (text base).code.length := ⟨200, by change 200 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s3 index p3
    apply ctx.pureOne index p3 _ (w _) (w _) (by rfl)
    exact Step.andi fetch decode (syncRead s3 (index := 15) (by decide)) (by decide)
      (show Writes s3 s4 12 (s.value 15 &&& 3#32) from by rw [remainder]; exact putWrites _ _ _)
  have p4 : s4.pc = 804 := by simp [s4, put, p3]
  let s5 := put s4 11 (s.value 13 + s.value 16)
  have e5 : Trace base range policy stop 1 (sync base frame s4) (sync base frame s5) := by
    let index : Fin (text base).code.length := ⟨201, by change 201 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s4 index p4
    apply ctx.pureOne index p4 _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (syncRead s4 (index := 17) (by decide)) (syncRead s4 (index := 12) (by decide)) (by decide)
      (show Writes s4 s5 11 (s.value 13 + s.value 16 - 0#32) from by rw [BitVec.sub_zero]; exact putWrites _ _ _)
  have p5 : s5.pc = 808 := by simp [s5, put, p4]
  let s6 := jump s5 972
  have e6 : Trace base range policy stop 1 (sync base frame s5) (sync base frame s6) := by
    let index : Fin (text base).code.length := ⟨202, by change 202 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s5 index p5
    apply ctx.pureOne index p5 _ (w _) (w _) (by rfl)
    have taken : Jumps s5 s6 (if (s.value 13 + s.value 16).toNat ≤ (s.value 13 + s.value 16).toNat then s5.pc + 164#32 else s5.pc + 4#32) := by
      rw [if_pos (Nat.le_refl _), p5]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead s5 (index := 11) (by decide)) (syncRead s5 (index := 17) (by decide))
      (by change (s5.pc + 164#32).toNat % 4 = 0; rw [p5]; decide) taken
  exact ⟨s6, rfl, rfl, e1.append (e2.append (e3.append (e4.append (e5.append (e6)))))⟩

end Riscfree.Helpers.Memmove
