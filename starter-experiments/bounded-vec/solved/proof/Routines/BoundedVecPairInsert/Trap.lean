import Routines.BoundedVecPairInsert.Prologue

/-!
# The Pair insertion: the intentional panic

With an index past the length, the routine loads the panic arguments and calls
`panic_fmt`, which reaches the canonical trap word at the panic handler.
-/

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

section

variable {args : BoundedVec.InsertArgs} {resume sp : Word} {m frame : Machine}

/-- A trace over one listed image, or a prefix of one, as a trace over the
program's images. -/
theorem lift {small large : LinkedImage} {stop stop' : Word} {count : Nat} {first last : Machine}
    (trace : LinkedTrace [small] (Rng sp) (Pol args sp m) stop count first last)
    (member : large ∈ images) (isPrefix : small.PrefixOf large)
    (separate : ∀ index : Fin small.code.length, small.address index ≠ stop') :
    LinkedTrace images (Rng sp) (Pol args sp m) stop' count first last :=
  trace.widen (by simpa using ⟨large, member, isPrefix⟩) ⟨Nat.le_refl _, Nat.le_refl _⟩
    (AccessPolicy.refines_refl _) (by simpa using separate)

theorem mainTakePrefix (count : Nat) : (mainTake count).PrefixOf mainImage :=
  ⟨rfl, List.take_prefix _ _⟩

/-- The program's text lies outside the call's stack. -/
theorem textOffStack (entry : Entry args resume sp m) {text : LinkedImage}
    (reserved : ReservedText linkedImage text) {byte : Nat} (low : text.base.toNat ≤ byte)
    (high : byte < text.base.toNat + 4 * text.code.length) :
    byte < sp.toNat - 64 ∨ sp.toNat ≤ byte := by
  obtain ⟨range, member, inside⟩ := reserved
  have apart := entry.stackOwned range member
  have contained := inside byte low high
  have fits := entry.call.stackFits
  unfold ByteRange.disjoint at apart
  obtain ⟨_, first, last⟩ := contained
  dsimp only at apart
  omega

/-- A frame whose memory differs from `frame` only on the call's stack. -/
theorem FrameOK.stackOnly (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (memory : ByteMemory)
    (same : ∀ byte, byte < sp.toNat - 64 ∨ sp.toNat ≤ byte → memory[byte]? = frame.mem[byte]?) :
    FrameOK linkedImage m resume { frame with mem := memory } :=
  ok.withMemory memory fun t member byte low high =>
    same byte (textOffStack entry (reservedAll t member) low high)

theorem putSp {s : Regs} {top : Word} (same : s.value 2 = top) (r : Fin 32) (v : Word)
    (other : (2 : Fin 32) ≠ r := by decide) : (s.put r v).value 2 = top := by
  rw [Regs.put_value, if_neg other]; exact same

theorem frameSpAligned (entry : Entry args resume sp m) : (frameSp sp).toNat % 16 = 0 := by
  have := frameSpNat entry
  have := entry.call.stackAligned
  have := entry.call.stackFits
  omega

theorem mainAvoidsHandler (count : Nat) :
    ∀ index : Fin (mainTake count).code.length, (mainTake count).address index ≠ handlerBase := by
  intro index same
  have bound : index.val < 51 := Nat.lt_of_lt_of_le index.isLt (by simp [mainImage, instructionsLength])
  have := congrArg BitVec.toNat same
  simp only [LinkedImage.address, mainTake, mainImage, entryBase, handlerBase] at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index.val * 4 < 2 ^ 32)] at this
  simp at this
  omega

theorem panicPrefixAvoidsHandler :
    ∀ index : Fin panicPrefix.code.length, panicPrefix.address index ≠ handlerBase := by
  decide

theorem panicAvoidsHandler : ∀ index : Fin panicImage.code.length, panicImage.address index ≠ handlerBase := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- From the index-check branch target to the canonical trap word. -/
theorem trapTail (entry : Entry args resume sp m) (ok : FrameOK linkedImage m resume frame)
    (w : Fin 32 → Word) (spValue : w 2 = frameSp sp) :
    ∃ final : Machine,
      LinkedTrace images (Rng sp) (Pol args sp m) handlerBase 21 (sync entryBase frame (⟨176, w⟩ : Regs))
        final ∧
      final.regs.get? Register.PC = some handlerBase ∧
      fetch () final = .ok (.F_Base trapWord) final ∧
      Sail.readReg Register.cur_privilege final = .ok .Machine final ∧
      get_xLPE .Machine final = .ok false final ∧
      (∀ byte, byte < sp.toNat - 64 ∨ sp.toNat ≤ byte → final.mem[byte]? = frame.mem[byte]?) := by
  have ctx := mainCtx entry ok 51
  have fsp := frameSpNat entry
  have fits := entry.call.stackFits
  let s0 : Regs := ⟨176, w⟩
  have h0 : s0.value 2 = frameSp sp := spValue
  let s1 : Regs := s0.put 10 0x80004000
  have h1 : s1.value 2 = frameSp sp := putSp h0 10 _
  have t1 := Run.lui ctx (s := s0) ⟨44, by decide⟩ rfl rfl (value := 0x80004000) (by decide)
    (spInFrame entry h0) (spInFrame entry h1)
  let s2 : Regs := s1.put 10 (s1.get 10 + (0xc5b : BitVec 12).signExtend 32)
  have h2 : s2.value 2 = frameSp sp := putSp h1 10 _
  have t2 := Run.addi ctx (s := s1) ⟨45, by decide⟩ rfl rfl (by decide) (by decide)
    (spInFrame entry h1) (spInFrame entry h2)
  let s3 : Regs := s2.put 12 0x80004000
  have h3 : s3.value 2 = frameSp sp := putSp h2 12 _
  have t3 := Run.lui ctx (s := s2) ⟨46, by decide⟩ rfl rfl (value := 0x80004000) (by decide)
    (spInFrame entry h2) (spInFrame entry h3)
  let s4 : Regs := s3.put 12 (s3.get 12 + (0xc84 : BitVec 12).signExtend 32)
  have h4 : s4.value 2 = frameSp sp := putSp h3 12 _
  have t4 := Run.addi ctx (s := s3) ⟨47, by decide⟩ rfl rfl (by decide) (by decide)
    (spInFrame entry h3) (spInFrame entry h4)
  let s5 : Regs := s4.put 11 (s4.get 0 + (81 : BitVec 12).signExtend 32)
  have h5 : s5.value 2 = frameSp sp := putSp h4 11 _
  have t5 := Run.addi ctx (s := s4) ⟨48, by decide⟩ rfl rfl (by decide) (by decide)
    (spInFrame entry h4) (spInFrame entry h5)
  let s6 : Regs := s5.put 1 0x80002654
  have h6 : s6.value 2 = frameSp sp := putSp h5 1 _
  have t6 := Run.auipc ctx (s := s5) ⟨49, by decide⟩ rfl rfl (value := 0x80002654) (by decide)
    (spInFrame entry h5) (spInFrame entry h6)
  have ra6 : s6.value 1 = 0x80002654 := by rw [Regs.put_value, if_pos rfl]
  let target : Word := 0x8000297c - 0x80001590
  have t7 := Run.call ctx (s := s6) (target := target) ⟨50, by decide⟩ rfl rfl
    (by rw [ra6]; decide) (by rw [ra6]; decide) (spInFrame entry h6)
  let s7 : Regs := (s6.put 1 ((mainTake 51).base + s6.pc + 4)).go target
  have h7 : s7.value 2 = frameSp sp := by
    rw [Regs.go_value]; exact putSp h6 1 _
  have rebase : sync (mainTake 51).base frame s7 = sync panicBase frame (⟨0, s7.value⟩ : Regs) :=
    syncRebase frame (fun _ _ => rfl)
      (show (mainTake 51).base + target = panicBase + 0 by decide)
  obtain ⟨memory, last, final, panicTrace, callTrace, _, kept⟩ :=
    panicRun entry panicMember panicReserved ok.mode ok.multiply (ok.loaded _ panicMember) ok.pma
      s7.value (by rw [h7]; omega) (by rw [h7]; omega) (by rw [h7]; exact frameSpAligned entry)
  have keptWide : ∀ byte, byte < sp.toNat - 64 ∨ sp.toNat ≤ byte → memory[byte]? = frame.mem[byte]? :=
    fun byte outside => kept byte (by rw [h7]; omega)
  have okFinal := FrameOK.stackOnly entry ok memory keptWide
  obtain ⟨fetched, privilege, landingPad⟩ :=
    trapFetch okFinal.mode (okFinal.loaded _ handlerMember) final
  have mainPart := lift (stop' := handlerBase)
    (t1.append (t2.append (t3.append (t4.append (t5.append (t6.append t7))))))
    mainMember (mainTakePrefix 51) (mainAvoidsHandler 51)
  rw [rebase] at mainPart
  refine ⟨_, mainPart.append ((lift panicTrace panicMember panicPrefixOf panicPrefixAvoidsHandler).append
      (lift callTrace panicMember (LinkedImage.prefixOfSelf _) panicAvoidsHandler)),
    trapPC _ _, fetched, privilege, landingPad, ?_⟩
  intro byte outside
  rw [syncMem]
  exact keptWide byte outside

end

end Routines.BoundedVecPairInsert
