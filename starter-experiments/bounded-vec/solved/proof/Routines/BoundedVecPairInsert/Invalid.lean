import Routines.BoundedVecPairInsert.Trap
import Routines.BoundedVec.InsertAccess

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

private theorem awayFrom {text : LinkedImage} {target : Word}
    (fits : text.base.toNat + 4 * text.code.length ≤ 2 ^ 32)
    (apart : target.toNat < text.base.toNat ∨
      text.base.toNat + 4 * text.code.length ≤ target.toNat)
    (index : Fin text.code.length) : text.address index ≠ target := by
  intro same
  have position := text.addressToNat fits index
  rw [same] at position
  have bound := index.isLt
  rcases apart with below | above <;> omega

set_option maxRecDepth 65536 in
theorem avoidsPanicContinuations :
    ∀ text ∈ images, ∀ index : Fin text.code.length,
      ∀ link ∈ finalLinkAddresses images, text.address index ≠ link + 4 := by
  intro text member index link inLinks
  rw [imagesEq] at member
  rw [finalLinks] at inLinks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member inLinks
  rcases member with rfl | rfl | rfl | rfl | rfl <;> rcases inLinks with rfl | rfl
  all_goals
    apply awayFrom _ _ index
    all_goals
      first
      | change bodyBase.toNat + 4 * Memmove.body.length ≤ 2 ^ 32
        rw [bodyLength]
        decide
      | change _ < bodyBase.toNat ∨ bodyBase.toNat + 4 * Memmove.body.length ≤ _
        rw [bodyLength]
        decide
      | decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3500000 in
/-- A bad index reaches the designated trap and preserves the caller's objects. -/
theorem invalidCall {args : BoundedVec.InsertArgs} {input : BorrowedRawVec.InsertInput BorrowedRawVec.Pair}
    {resume sp : Word} {m : Machine}
    (admissible : OutcomeAdmissible Spec linkedImage 64 args input resume sp m)
    (invalid : BoundedVec.invalid args) :
    ∃ final, OutcomeResult images (Rng sp) (callPolicy linkedImage (Rng sp) (Regions args))
        resume handlerBase .trapped 31 m final ∧
      Spec.post args input .trapped m final := by
  obtain ⟨_, ⟨⟨_, header, index, _, _⟩, _, _, len, rep, _, access⟩, entry⟩ := admissible
  have shape := rep.1.1
  let v := (capture m 0).value
  have vsp : v 2 = sp := captureValue ((readXReg_succ (reg := 2)).mpr entry.call.sp)
  have vh : v 11 = args.header := captureValue ((readXReg_succ (reg := 11)).mpr header)
  have vi : v 12 = args.index := captureValue ((readXReg_succ (reg := 12)).mpr index)
  have member : lengthReader args ∈ Regions args := lengthReaderMember
  have allowed : (Pol args sp m).read (args.header.toNat + 8) 4 :=
    regionRead entry member (access _ member) rfl (by decide) (by have := shape.2.1; omega)
      ⟨by decide, by rfl, by rfl⟩
  have lenWord : WordAt m.mem (args.header.toNat + 8) args.length := by
    have word := rep.1.2.2.1.2.2
    rwa [← len, BitVec.ofNat_toNat] at word
  have stackOnly : StackOnly m (savedFrame m sp v) sp 64 := by
    intro byte outside
    exact savedFrameOutside entry v byte (by omega)
  have savedLength := lenWord.congr fun byte lo hi =>
    stackOnly byte (regionOffStack entry member ⟨by decide, lo, by change byte + 1 ≤ args.header.toNat + 8 + 4; omega⟩)
  obtain ⟨s, pro, atPC, values⟩ := prologue entry v vsp vh vi allowed savedLength shape.2.2.1
  change args.length.toNat < args.index.toNat at invalid
  rw [if_pos invalid] at atPC
  have spValue : s.value 2 = frameSp sp := by rw [values]; rfl
  obtain ⟨final, tail, pc, fetched, privilege, landing, kept⟩ :=
    trapTail entry (savedFrameOK entry v) s.value spValue
  have atTrap : s = ⟨176, s.value⟩ := Regs.ext atPC rfl
  have tail' := (congrArg (fun state =>
    LinkedTrace images (Rng sp) (Pol args sp m) handlerBase 21 (sync entryBase (savedFrame m sp v) state)
      final) atTrap.symm).mp tail
  have initial : sync entryBase m (⟨0, v⟩ : Regs) = m :=
    syncCapture entry.call.registers (by simpa using entry.call.pc) (by simpa using entry.call.nextPC)
  have trace := (lift pro mainMember (mainTakePrefix 10) (mainAvoidsHandler 10)).append tail'
  have checked := ((congrArg (fun start => LinkedTrace images (Rng sp) (Pol args sp m) handlerBase
    31 start final) initial).mp trace).forgetPma
  refine ⟨final, ⟨?_, checked, pc, fetched, privilege, landing⟩, ?_⟩
  · apply finalLinksAvoidContinuations checked pc avoidsPanicContinuations
    intro link member
    rw [finalLinks] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  · exact preservesCallerOfStackOnly entry (fun byte outside => (kept byte outside).trans (stackOnly byte outside))

end Routines.BoundedVecPairInsert
