import Helpers.Memmove.WordLoop

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/ShortDispatch.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

private abbrev Trace (base : Word) (range : StackRange) (policy : AccessPolicy) (stop : Word) :=
  LinkedTrace [text base] range policy stop

private theorem readZero (s : Cursor) (base : Word) (frame : Machine) :
    read_xreg 0 (sync base frame s) = .ok 0 (sync base frame s) := rfl

set_option maxRecDepth 8192 in
theorem directionBranch {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 8) :
    ∃ (next : Cursor),
      next.pc = (if (s.value 12).toNat ≤ (s.value 10 - s.value 11).toNat then 148 else 16) ∧
      next.value 10 = s.value 10 ∧ next.value 11 = s.value 11 ∧ next.value 12 = s.value 12 ∧
      Trace base range policy stop 2 (sync base frame s) (sync base frame next) := by
  let a := put s 13 (s.value 10 - s.value 11)
  let b := jump a (if (s.value 12).toNat ≤ (s.value 10 - s.value 11).toNat then 148 else 16)
  have apc : a.pc = 12 := by simp [a, put, pc]
  have first : Trace base range policy stop 1 (sync base frame s) (sync base frame a) := by
    let index : Fin (text base).code.length := ⟨2, by change 2 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s index pc
    exact ctx.pureOne index pc (Step.sub fetch decode (syncRead s (index := 10) (by decide))
      (syncRead s (index := 11) (by decide)) (by decide) (putWrites _ _ _))
      (within s stack) (within a stack) (by rfl)
  have second : Trace base range policy stop 1 (sync base frame a) (sync base frame b) := by
    let index : Fin (text base).code.length := ⟨3, by change 3 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched a index apc
    apply ctx.pureOne index apc _ (within a stack) (within b stack) (by rfl)
    have edge : Jumps a b
        (if (s.value 12).toNat ≤ (s.value 10 - s.value 11).toNat then a.pc + 136#32 else a.pc + 4#32) := by
      constructor
      · rw [apc]
        rfl
      · intros
        rfl
    exact ctx.platform.bgeu fetch decode (syncRead a (index := 13) (by decide))
      (syncRead a (index := 12) (by decide))
      (by change (a.pc + 136#32).toNat % 4 = 0; rw [apc]; decide) edge
  exact ⟨b, rfl, rfl, rfl, rfl, first.append second⟩

set_option maxRecDepth 8192 in
theorem forwardShort {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 148)
    (short : (s.value 12).toNat < 16)
    (positive : (s.value 10).toNat < (s.value 10 + s.value 12).toNat) :
    ∃ (next : Cursor), next.pc = 948 ∧ next.value 13 = s.value 10 ∧
      next.value 10 = s.value 10 ∧ next.value 11 = s.value 11 ∧ next.value 12 = s.value 12 ∧
      Trace base range policy stop 5 (sync base frame s) (sync base frame next) := by
  let a := put s 13 16
  let b := jump a 296
  let c := put b 13 (s.value 10)
  let d := put c 14 (s.value 10 + s.value 12)
  let e := jump d 948
  have apc : a.pc = 152 := by simp [a, put, pc]
  have w := fun snapshot => within (base := base) snapshot stack
  have first : Trace base range policy stop 1 (sync base frame s) (sync base frame a) :=
    ctx.addi ⟨37, by change 37 < body.length; decide⟩ rfl pc
      (readZero s base frame) (by decide) (putWrites _ _ _) (w _) (w _)
  have second : Trace base range policy stop 1 (sync base frame a) (sync base frame b) := by
    let index : Fin (text base).code.length := ⟨38, by change 38 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched a index apc
    apply ctx.pureOne index apc _ (w _) (w _) (by rfl)
    have edge : Jumps a b
        (if (s.value 12).toNat < 16 then a.pc + 144#32 else a.pc + 4#32) := by
      rw [if_pos short, apc]
      exact jumpWrites _ _
    exact ctx.platform.bltu fetch decode (syncRead a (index := 12) (by decide))
      (syncRead a (index := 13) (by decide))
      (by change (a.pc + 144#32).toNat % 4 = 0; rw [apc]; decide) edge
  have third : Trace base range policy stop 1 (sync base frame b) (sync base frame c) :=
    ctx.addi ⟨74, by change 74 < body.length; decide⟩ rfl rfl
      (syncRead b (index := 10) (by decide)) (by decide)
      (by change Writes b c 13 (s.value 10 + 0#32); rw [BitVec.add_zero]; exact putWrites _ _ _) (w _) (w _)
  have fourth : Trace base range policy stop 1 (sync base frame c) (sync base frame d) := by
    let index : Fin (text base).code.length := ⟨75, by change 75 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched c index rfl
    exact ctx.pureOne index rfl (Step.add fetch decode (syncRead c (index := 10) (by decide))
      (syncRead c (index := 12) (by decide)) (by decide) (putWrites _ _ _)) (w _) (w _) (by rfl)
  have fifth : Trace base range policy stop 1 (sync base frame d) (sync base frame e) := by
    let index : Fin (text base).code.length := ⟨76, by change 76 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched d index rfl
    apply ctx.pureOne index rfl _ (w _) (w _) (by rfl)
    have edge : Jumps d e
        (if (s.value 10).toNat < (s.value 10 + s.value 12).toNat then 304#32 + 644#32 else 304#32 + 4#32) := by
      rw [if_pos positive]
      exact jumpWrites _ _
    exact ctx.platform.bltu fetch decode (syncRead d (index := 10) (by decide))
      (syncRead d (index := 14) (by decide)) (by change (304#32 + 644#32).toNat % 4 = 0; decide) edge
  exact ⟨e, rfl, rfl, rfl, rfl, rfl, first.append (second.append (third.append (fourth.append fifth)))⟩

set_option maxRecDepth 8192 in
theorem backwardShort {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 16) (short : (s.value 12).toNat < 16)
    (positive : (s.value 10).toNat < (s.value 10 + s.value 12).toNat) :
    ∃ (next : Cursor), next.pc = 816 ∧ next.value 17 = s.value 10 + s.value 12 ∧
      next.value 14 = s.value 11 + s.value 12 - 1 ∧
      next.value 10 = s.value 10 ∧ next.value 11 = s.value 10 ∧
      Trace base range policy stop 7 (sync base frame s) (sync base frame next) := by
  let dstEnd := s.value 10 + s.value 12
  let srcEnd := s.value 11 + s.value 12
  let a := put s 13 16
  let b := put a 17 dstEnd
  let c := put b 14 srcEnd
  let d := jump c 804
  let e := put d 11 (s.value 10)
  let f := jump e 812
  let g := put f 14 (srcEnd - 1)
  have apc : a.pc = 20 := by simp [a, put, pc]
  have bpc : b.pc = 24 := by simp [b, put, apc]
  have cpc : c.pc = 28 := by simp [c, put, bpc]
  have w := fun snapshot => within (base := base) snapshot stack
  have first : Trace base range policy stop 1 (sync base frame s) (sync base frame a) :=
    ctx.addi ⟨4, by change 4 < body.length; decide⟩ rfl pc
      (readZero s base frame) (by decide) (putWrites _ _ _) (w _) (w _)
  have second : Trace base range policy stop 1 (sync base frame a) (sync base frame b) := by
    let index : Fin (text base).code.length := ⟨5, by change 5 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched a index apc
    exact ctx.pureOne index apc (Step.add fetch decode (syncRead a (index := 10) (by decide))
      (syncRead a (index := 12) (by decide)) (by decide) (putWrites _ _ _)) (w _) (w _) (by rfl)
  have third : Trace base range policy stop 1 (sync base frame b) (sync base frame c) := by
    let index : Fin (text base).code.length := ⟨6, by change 6 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched b index bpc
    exact ctx.pureOne index bpc (Step.add fetch decode (syncRead b (index := 11) (by decide))
      (syncRead b (index := 12) (by decide)) (by decide) (putWrites _ _ _)) (w _) (w _) (by rfl)
  have fourth : Trace base range policy stop 1 (sync base frame c) (sync base frame d) := by
    let index : Fin (text base).code.length := ⟨7, by change 7 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched c index cpc
    apply ctx.pureOne index cpc _ (w _) (w _) (by rfl)
    have edge : Jumps c d
        (if (s.value 12).toNat < 16 then c.pc + 776#32 else c.pc + 4#32) := by
      rw [if_pos short, cpc]
      exact jumpWrites _ _
    exact ctx.platform.bltu fetch decode (syncRead c (index := 12) (by decide))
      (syncRead c (index := 13) (by decide))
      (by change (c.pc + 776#32).toNat % 4 = 0; rw [cpc]; decide) edge
  have fifth : Trace base range policy stop 1 (sync base frame d) (sync base frame e) := by
    let index : Fin (text base).code.length := ⟨201, by change 201 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched d index rfl
    apply ctx.pureOne index rfl _ (w _) (w _) (by rfl)
    refine Step.sub fetch decode (syncRead d (index := 17) (by decide))
      (syncRead d (index := 12) (by decide)) (by decide) ?_
    change Writes d e 11 (s.value 10 + s.value 12 - s.value 12)
    rw [BitVec.add_sub_cancel]
    exact putWrites _ _ _
  have sixth : Trace base range policy stop 1 (sync base frame e) (sync base frame f) := by
    let index : Fin (text base).code.length := ⟨202, by change 202 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched e index rfl
    apply ctx.pureOne index rfl _ (w _) (w _) (by rfl)
    have edge : Jumps e f
        (if dstEnd.toNat ≤ (s.value 10).toNat then 808#32 + 164#32 else 808#32 + 4#32) := by
      rw [if_neg (Nat.not_le_of_lt positive)]
      exact jumpWrites _ _
    exact ctx.platform.bgeu fetch decode (syncRead e (index := 11) (by decide))
      (syncRead e (index := 17) (by decide)) (by change (808#32 + 164#32).toNat % 4 = 0; decide) edge
  have seventh : Trace base range policy stop 1 (sync base frame f) (sync base frame g) :=
    ctx.addi ⟨203, by change 203 < body.length; decide⟩ rfl rfl
      (syncRead f (index := 14) (by decide)) (by decide)
      (by change Writes f g 14 (srcEnd + (-1#32)); rw [← BitVec.sub_eq_add_neg]; exact putWrites _ _ _) (w _) (w _)
  exact ⟨g, rfl, rfl, rfl, rfl, rfl, first.append (second.append (third.append (fourth.append
    (fifth.append (sixth.append seventh)))))⟩

theorem copyDirection (src dst count : Word) (fits : src.toNat + count.toNat < 2 ^ 32) :
    (count.toNat ≤ (dst - src).toNat → dst.toNat ≤ src.toNat ∨ src.toNat + count.toNat ≤ dst.toNat) ∧
    ((dst - src).toNat < count.toNat → src.toNat ≤ dst.toNat) := by
  have srcBound := src.isLt
  have dstBound := dst.isLt
  by_cases order : src.toNat ≤ dst.toNat
  · have distance : (dst - src).toNat = dst.toNat - src.toNat :=
      BitVec.toNat_sub_of_le (show src ≤ dst from order)
    rw [distance]
    omega
  · have distance : (dst - src).toNat = 2 ^ 32 - src.toNat + dst.toNat := by
      rw [BitVec.toNat_sub]
      exact Nat.mod_eq_of_lt (by omega)
    rw [distance]
    omega

private theorem endNat (p n : Word) (fits : p.toNat + n.toNat < 2 ^ 32) :
    (p + n).toNat = p.toNat + n.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt fits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem shortBody {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 8) (short : (s.value 12).toNat < 16)
    (srcFits : (s.value 11).toNat + (s.value 12).toNat < 2 ^ 32)
    (dstFits : (s.value 10).toNat + (s.value 12).toNat < 2 ^ 32)
    (source : ∀ i < (s.value 12).toNat, ∃ value, frame.mem[(s.value 11).toNat + i]? = some value)
    (access : ByteAccess base policy frame (s.value 11).toNat (s.value 10).toNat (s.value 12).toNat) :
    ∃ (steps : Nat) (final : Machine) (last : Cursor),
      Trace base range policy stop steps (sync base frame s) (sync base final last) ∧
      WordContext (text base) policy stop final ∧ final.regs = frame.regs ∧
      last.pc = 972 ∧ last.value 10 = s.value 10 ∧
      Progress frame.mem final.mem (s.value 11).toNat (s.value 10).toNat 0 (s.value 12).toNat := by
  by_cases empty : s.value 12 = 0
  · obtain ⟨last, lastPC, result, trace⟩ := zeroToEpilogue ctx stack s pc empty
    refine ⟨8, frame, last, trace, ctx, rfl, lastPC, result, ?_⟩
    rw [empty]
    exact Progress.empty _ _ _ _
  · have nonzero : 0 < (s.value 12).toNat := by
      by_contra! zero
      apply empty
      apply BitVec.eq_of_toNat_eq
      change (s.value 12).toNat = 0
      omega
    obtain ⟨direct, dpc, dDst, dSrc, dCount, select⟩ := directionBranch ctx stack s pc
    have short' : (direct.value 12).toNat < 16 := dCount.symm ▸ short
    have ends : (direct.value 10 + direct.value 12).toNat =
        (s.value 10).toNat + (s.value 12).toNat := by rw [dDst, dCount, endNat _ _ dstFits]
    have positive : (direct.value 10).toNat < (direct.value 10 + direct.value 12).toNat := by
      rw [ends, dDst]
      omega
    have initial := Progress.empty frame.mem (s.value 11).toNat (s.value 10).toNat
    have direction := copyDirection (s.value 11) (s.value 10) (s.value 12) srcFits
    by_cases forward : (s.value 12).toNat ≤ (s.value 10 - s.value 11).toNat
    · rw [if_pos forward] at dpc
      obtain ⟨ready, rpc, rWrite, rDst, rRead, rCount, setupTrace⟩ :=
        forwardShort ctx stack direct dpc short' positive
      have readPtr : (ready.value 11).toNat = (s.value 11).toNat + 0 := by
        rw [rRead, dSrc, Nat.add_zero]
      have writePtr : (ready.value 13).toNat = (s.value 10).toNat + 0 := by
        rw [rWrite, dDst, Nat.add_zero]
      have remaining : (ready.value 12).toNat = (s.value 12).toNat - 0 := by
        rw [rCount, dCount, Nat.sub_zero]
      obtain ⟨steps, final, last, loop, finalCtx, regs, lastPC, result, copied⟩ :=
        forwardBytes frame _ _ _ srcFits dstFits (direction.1 forward) source access 0 nonzero
          frame rfl ctx stack ready rpc readPtr writePtr remaining (initial 0)
      exact ⟨2 + (5 + steps), final, last, select.append (setupTrace.append loop), finalCtx, regs,
        lastPC, result.trans (rDst.trans dDst), copied⟩
    · rw [if_neg forward] at dpc
      obtain ⟨ready, rpc, rWrite, rRead, rDst, rLimit, setupTrace⟩ :=
        backwardShort ctx stack direct dpc short' positive
      have readPtr : (ready.value 14).toNat = (s.value 11).toNat + ((s.value 12).toNat - 1) := by
        rw [rRead, dSrc, dCount, BitVec.toNat_sub_of_le]
        · rw [endNat _ _ srcFits]
          change (s.value 11).toNat + (s.value 12).toNat - 1 =
            (s.value 11).toNat + ((s.value 12).toNat - 1)
          omega
        · change 1 ≤ (s.value 11 + s.value 12).toNat
          rw [endNat _ _ srcFits]
          omega
      have writePtr : (ready.value 17).toNat = (s.value 10).toNat + (s.value 12).toNat := by
        rw [rWrite, ends]
      have limit := congrArg BitVec.toNat (rLimit.trans dDst)
      obtain ⟨steps, final, last, loop, finalCtx, regs, lastPC, result, copied⟩ :=
        backwardBytes frame _ _ _ (direction.2 (Nat.lt_of_not_ge forward)) source access _
          nonzero (Nat.le_refl _) frame rfl ctx stack ready rpc readPtr writePtr limit (initial _)
      let exit := jump last 972
      have finalStack : range.spWithin final := by
        obtain ⟨sp, value, low, high⟩ := stack
        exact ⟨sp, regs ▸ value, low, high⟩
      have finish : Trace base range policy stop 1 (sync base final last) (sync base final exit) :=
        finalCtx.jump ⟨210, by change 210 < body.length; decide⟩ rfl lastPC
          (by change (last.pc + 132#32).toNat % 4 = 0; rw [lastPC]; decide)
          (by change Jumps last exit (last.pc + 132#32); rw [lastPC]; exact jumpWrites _ _)
          (within last finalStack) (within exit finalStack)
      exact ⟨2 + (7 + (steps + 1)), final, exit, select.append (setupTrace.append (loop.append finish)),
        finalCtx, regs, rfl, result.trans (rDst.trans dDst), copied⟩

end Riscfree.Helpers.Memmove
