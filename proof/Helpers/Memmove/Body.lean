import Helpers.Memmove.BulkDispatch

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Body.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

private theorem lowMask (x : Word) (aligned : x.toNat % 4 = 0) : x &&& 3#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 2 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

private theorem highMask (x : Word) (aligned : x.toNat % 4 = 0) :
    x &&& 0xfffffffc#32 = x := by
  calc
    x &&& 0xfffffffc#32 = (x &&& 3#32) ||| (x &&& 0xfffffffc#32) := by
      rw [lowMask x aligned, BitVec.zero_or]
    _ = x &&& (3#32 ||| 0xfffffffc#32) := BitVec.and_or_distrib_left.symm
    _ = x := BitVec.and_allOnes

private theorem negAligned (x : Word) (aligned : x.toNat % 4 = 0) :
    (-x).toNat % 4 = 0 := by
  have bound := x.isLt
  rw [← BitVec.zero_sub, BitVec.toNat_sub]
  change ((2 ^ 32 - x.toNat + 0) % (2 ^ 32)) % 4 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 32)]
  omega

private theorem endNat (p n : Word) (fits : p.toNat + n.toNat < 2 ^ 32) :
    (p + n).toNat = p.toNat + n.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt fits

/-- Copy permissions and initialized data from the entry state. The word
permissions apply at aligned word offsets. Both buffer ranges may overlap. -/
structure AlignedCopy (base : Word) (policy : AccessPolicy) (frame : Machine)
    (src dst count : Nat) : Prop where
  srcFits : src + count < 2 ^ 32
  dstFits : dst + count < 2 ^ 32
  srcAligned : src % 4 = 0
  dstAligned : dst % 4 = 0
  countAligned : count % 4 = 0
  byteData : ∀ i < count, ∃ value, frame.mem[src + i]? = some value
  wordData : ∀ i, i % 4 = 0 → i + 4 ≤ count → ∃ value, WordAt frame.mem (src + i) value
  byteAccess : ByteAccess base policy frame src dst count
  readWord : ∀ i, i % 4 = 0 → i + 4 ≤ count → policy.read (src + i) 4
  writeWord : ∀ i, i % 4 = 0 → i + 4 ≤ count → policy.write (dst + i) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem alignedBody {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 8)
    (move : AlignedCopy base policy frame (s.value 11).toNat (s.value 10).toNat (s.value 12).toNat) :
    ∃ (steps : Nat) (final : Machine) (last : Cursor),
      LinkedTrace [text base] range policy stop steps (sync base frame s) (sync base final last) ∧
      WordContext (text base) policy stop final ∧ final.regs = frame.regs ∧
      last.pc = 972 ∧ last.value 10 = s.value 10 ∧
      Progress frame.mem final.mem (s.value 11).toNat (s.value 10).toNat 0 (s.value 12).toNat := by
  by_cases short : (s.value 12).toNat < 16
  · exact shortBody ctx stack s pc short move.srcFits move.dstFits move.byteData move.byteAccess
  · have big := Nat.le_of_not_gt short
    obtain ⟨direct, dpc, dDst, dSrc, dCount, select⟩ := directionBranch ctx stack s pc
    have big' : 16 ≤ (direct.value 12).toNat := dCount.symm ▸ big
    have dstEnd : (direct.value 10 + direct.value 12).toNat =
        (s.value 10).toNat + (s.value 12).toNat := by rw [dDst, dCount, endNat _ _ move.dstFits]
    have srcEnd : (direct.value 11 + direct.value 12).toNat =
        (s.value 11).toNat + (s.value 12).toNat := by rw [dSrc, dCount, endNat _ _ move.srcFits]
    have positive : (direct.value 10).toNat < (direct.value 10 + direct.value 12).toNat := by
      rw [dstEnd, dDst]
      omega
    have sizeAligned : (direct.value 12).toNat % 4 = 0 := by rw [dCount]; exact move.countAligned
    have endDstAligned : (direct.value 10 + direct.value 12).toNat % 4 = 0 := by
      rw [dstEnd, Nat.add_mod, move.dstAligned, move.countAligned]
    have endSrcAligned : (direct.value 11 + direct.value 12).toNat % 4 = 0 := by
      rw [srcEnd, Nat.add_mod, move.srcAligned, move.countAligned]
    have direction := copyDirection (s.value 11) (s.value 10) (s.value 12) move.srcFits
    have stackAfter (final : Machine) (regs : final.regs = frame.regs) : range.spWithin final := by
      obtain ⟨sp, value, low, high⟩ := stack
      exact ⟨sp, regs ▸ value, low, high⟩
    have initial := Progress.empty frame.mem (s.value 11).toNat (s.value 10).toNat
    by_cases forward : (s.value 12).toNat ≤ (s.value 10 - s.value 11).toNat
    · rw [if_pos forward] at dpc
      obtain ⟨ready, rpc, rDst, rRead, rWrite, rEnd, rCount, _, _, setupTrace⟩ :=
        forwardBulk ctx stack direct dpc big' positive
          (lowMask _ (negAligned _ (by rw [dDst]; exact move.dstAligned)))
          (lowMask _ (by rw [dSrc]; exact move.srcAligned)) (highMask _ sizeAligned)
      have readPtr : (ready.value 16).toNat = (s.value 11).toNat + 0 := by
        rw [rRead, dSrc, Nat.add_zero]
      have writePtr : (ready.value 14).toNat = (s.value 10).toNat + 0 := by
        rw [rWrite, dDst, Nat.add_zero]
      have limit : (ready.value 13).toNat = (s.value 10).toNat + (s.value 12).toNat := by
        rw [rEnd, dstEnd]
      obtain ⟨steps, final, last, loop, finalCtx, regs, lastPC, result, _, countReg, _, _, copied⟩ :=
        forwardWords frame.mem _ _ _ move.srcFits move.dstFits (direction.1 forward)
          move.wordData move.readWord move.writeWord 0 (by decide) (by omega)
          move.countAligned frame ctx stack ready rpc readPtr writePtr limit (initial 0)
      have remainder : last.value 12 &&& 3#32 = 0#32 := by
        rw [countReg, rCount]
        exact lowMask _ sizeAligned
      obtain ⟨exit, exitPC, output, finish⟩ := forwardBulkExit finalCtx (stackAfter final regs) last lastPC remainder
      exact ⟨2 + (14 + (steps + 5)), final, exit, select.append (setupTrace.append (loop.append finish)),
        finalCtx, regs, exitPC, output.trans (result.trans (rDst.trans dDst)), copied⟩
    · rw [if_neg forward] at dpc
      obtain ⟨ready, rpc, rDst, rRead, rWrite, rLimit, _, _, rCount, _, setupTrace⟩ :=
        backwardBulk ctx stack direct dpc big' positive (lowMask _ endDstAligned)
          (highMask _ endDstAligned) (lowMask _ endSrcAligned) (highMask _ sizeAligned)
      have readPtr : (ready.value 11).toNat = (s.value 11).toNat + ((s.value 12).toNat - 4) := by
        rw [rRead, BitVec.toNat_sub_of_le]
        · rw [srcEnd]
          change (s.value 11).toNat + (s.value 12).toNat - 4 =
            (s.value 11).toNat + ((s.value 12).toNat - 4)
          omega
        · change 4 ≤ (direct.value 11 + direct.value 12).toNat
          rw [srcEnd]
          omega
      have writePtr : (ready.value 12).toNat = (s.value 10).toNat + (s.value 12).toNat := by
        rw [rWrite, dstEnd]
      have limit := congrArg BitVec.toNat (rLimit.trans dDst)
      obtain ⟨steps, final, last, loop, finalCtx, regs, lastPC, result, _, _, countReg, _, copied⟩ :=
        backwardWords frame.mem _ _ _ move.srcFits move.dstFits (direction.2 (Nat.lt_of_not_ge forward))
          move.wordData move.readWord move.writeWord _ move.countAligned (by omega) (Nat.le_refl _)
          frame ctx stack ready rpc readPtr writePtr limit (initial _)
      have remainder : last.value 15 &&& 3#32 = 0#32 := by
        rw [countReg, rCount]
        exact lowMask _ sizeAligned
      obtain ⟨exit, exitPC, output, finish⟩ := backwardBulkExit finalCtx (stackAfter final regs) last lastPC remainder
      exact ⟨2 + (19 + (steps + 6)), final, exit, select.append (setupTrace.append (loop.append finish)),
        finalCtx, regs, exitPC, output.trans (result.trans (rDst.trans dDst)), copied⟩

end Riscfree.Helpers.Memmove
