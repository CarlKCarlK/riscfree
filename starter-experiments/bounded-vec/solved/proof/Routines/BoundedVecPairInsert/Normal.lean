import Routines.BoundedVecPairInsert.Return
import Routines.BoundedVec.Finish
import Routines.BoundedVec.InsertPost

namespace Routines.BoundedVecPairInsert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

set_option maxRecDepth 65536

abbrev returningImages : List LinkedImage :=
  [mainTake 44, Memmove.shimText shimBase shimOffset, Memmove.text bodyBase]

private theorem mainBefore {args resume sp m} (entry : Entry args resume sp m)
    {n : Nat} (index : Fin (mainTake n).code.length) : (mainTake n).address index ≠ resume :=
  fun same => entry.call.beforeResume mainMember ⟨index.val,
    Nat.lt_of_lt_of_le index.isLt (mainTakePrefix n).2.length_le⟩ same

private theorem innerTrace {args resume sp m count first last n} (entry : Entry args resume sp m)
    (small : n ≤ 44)
    (trace : LinkedTrace [mainTake n] (Rng sp) (Pol args sp m) resume count first last) :
    LinkedTrace returningImages (Rng sp) (Pol args sp m) resume count first last :=
  trace.widen (by
    intro text member
    rw [List.mem_singleton.mp member]
    refine ⟨mainTake 44, List.mem_cons_self, rfl, ?_⟩
    change instructions.take n <+: instructions.take 44
    have eq := List.take_take (l := instructions) (i := n) (j := 44)
    rw [Nat.min_eq_left small] at eq
    exact eq ▸ List.take_prefix _ _)
    ⟨Nat.le_refl _, Nat.le_refl _⟩ (AccessPolicy.refines_refl _) (by
      intro text member
      rcases List.mem_singleton.mp member with rfl
      exact mainBefore entry)


private theorem returnedAvoids : AvoidsFinalLinks returningImages images := by
  apply avoidsFinalLinksOfRanges
  · intro text member
    simp only [returningImages, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · decide
    · decide
    · change bodyBase.toNat + 4 * Memmove.body.length ≤ 2 ^ 32
      rw [bodyLength]
      decide
  · intro text member addr linked
    rw [finalLinks] at linked
    simp only [returningImages, List.mem_cons, List.not_mem_nil, or_false] at member linked
    rcases member with rfl | rfl | rfl <;> rcases linked with rfl | rfl
    all_goals first
      | change _ < bodyBase.toNat ∨ bodyBase.toNat + 4 * Memmove.body.length ≤ _
        rw [bodyLength]
        decide
      | decide

private theorem liftReturn {args resume sp m count first last} (entry : Entry args resume sp m)
    (trace : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume count first last) :
    LinkedTrace images (Rng sp) (callPolicy linkedImage (Rng sp) (Regions args)) resume count first last := by
  apply trace.widen _ ⟨Nat.le_refl _, Nat.le_refl _⟩ (PmaPolicy.refines _ _) _
  · intro text member
    simp only [returningImages, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨_, mainMember, mainTakePrefix 44⟩
    · exact ⟨_, shimMember, LinkedImage.prefixOfSelf _⟩
    · exact ⟨_, bodyMember, LinkedImage.prefixOfSelf _⟩
  · intro text member index
    simp only [returningImages, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact mainBefore entry index
    · exact entry.call.beforeResume shimMember index
    · exact entry.call.beforeResume bodyMember index

set_option maxRecDepth 65536 in
/-- Complete a returning trace using the words this invocation saved. -/
private theorem finish {args resume sp m frame n} (entry : Entry args resume sp m)
    (ok : FrameOK linkedImage m resume frame) (w : Fin 32 → Word)
    (spValue : w 2 = frameSp sp)
    (beforeEpilogue : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume n
      m (sync entryBase frame (⟨140, w⟩ : Regs)))
    (stackKept : ∀ byte, (frameSp sp).toNat ≤ byte → byte < sp.toNat →
      frame.mem[byte]? = (savedFrame m sp (capture m 0).value).mem[byte]?)
    (untracked : ∀ key ∉ CallClobbered, (∀ r ∈ regsTracked, reg_of_fin r ≠ key) →
      frame.regs.get? key = m.regs.get? key)
    (unchanged : ∀ r ∈ ([22, 23] : List (Fin 32)), w r = (capture m 0).value r) :
    ∃ final, OutcomeResult images (Rng sp) (callPolicy linkedImage (Rng sp) (Regions args))
        resume handlerBase .returned (n + 9) m final ∧
      final.mem = frame.mem := by
  let v := (capture m 0).value
  have link : v 1 = resume := captureValue ((readXReg_succ (reg := 1)).mpr (readReg_succ.mp entry.call.mode.ra))
  have originalSP : v 2 = sp := captureValue ((readXReg_succ (reg := 2)).mpr entry.call.sp)
  have top := frameSpNat entry
  have fits := entry.call.stackFits
  obtain ⟨ra, s0, s1, s2, s3, s4, s5⟩ := savedWords (m := m) (sp := sp) v
  obtain ⟨last, trace, pc, restoredSp, restored0, restored1, restored2, restored3, restored4, restored5, other⟩ :=
    epilogue entry ok w v spValue link
      (ra.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s0.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s1.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s2.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s3.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s4.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s5.congr fun byte low high => stackKept byte (by omega) (by omega))
  have complete := beforeEpilogue.append (innerTrace entry (by decide) trace)
  have registerFrame : RegisterFrame m (sync entryBase frame last) := by
    apply returnRegisters untracked _ entry.call.registers
    intro r tracked saved
    simp only [regsTracked, List.mem_cons, List.not_mem_nil, or_false] at tracked
    rcases tracked with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (saved (by decide))
      | exact restoredSp.trans originalSP.symm
      | exact restored0
      | exact restored1
      | exact restored2
      | exact restored3
      | exact restored4
      | exact restored5
      | exact (other _ (by decide)).trans (unchanged _ (by decide))
  exact ⟨_, ⟨finalLinksReturned complete returnedAvoids .returned,
    by omega, liftReturn entry complete, (readReg_succ.mp (syncReadPC last)).trans (congrArg some pc),
    (snapshotNextPC last _ _).trans (congrArg some pc), registerFrame⟩, syncMem _⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem returningCall {args : BoundedVec.InsertArgs} {input : BorrowedRawVec.InsertInput BorrowedRawVec.Pair}
    {resume sp : Word} {m : Machine}
    (admissible : OutcomeAdmissible Spec linkedImage 64 args input resume sp m)
    (valid : ¬ BoundedVec.invalid args) :
    ∃ count final, OutcomeResult images (Rng sp) (callPolicy linkedImage (Rng sp) (Regions args))
        resume handlerBase .returned count m final ∧
      Spec.post args input .returned m final := by
  obtain ⟨_, ⟨⟨result, header, index, key, value⟩, sameIndex, _, len, rep, pairResultShape, access⟩, entry⟩ := admissible
  have shape := rep.1.1
  have lenCap := rep.1.2.1
  have leCapacity : args.length.toNat ≤ args.capacity.toNat := by omega
  let v := (capture m 0).value
  let frame := savedFrame m sp v
  have ok : FrameOK linkedImage m resume frame := savedFrameOK entry v
  have vsp : v 2 = sp := captureValue ((readXReg_succ (reg := 2)).mpr entry.call.sp)
  have vr : v 10 = args.resultPointer := captureValue ((readXReg_succ (reg := 10)).mpr result)
  have vh : v 11 = args.header := captureValue ((readXReg_succ (reg := 11)).mpr header)
  have vi : v 12 = args.index := captureValue ((readXReg_succ (reg := 12)).mpr index)
  have vk : v 13 = input.value.key := captureValue ((readXReg_succ (reg := 13)).mpr key)
  have vv : v 14 = input.value.value := captureValue ((readXReg_succ (reg := 14)).mpr value)
  have stackOnly : StackOnly m frame sp 64 := by
    intro byte outside
    exact savedFrameOutside entry v byte (by omega)
  have repFrame : BoundedVec.representation 8 BorrowedRawVec.pairAt frame.mem args.toStorage input.elements :=
    representationCongr pairs rep fun byte inside => by
      apply stackOnly
      rcases inside with h | h
      · exact regionOffStack entry (ownedMembers (stride := 8) (indirect := true)
          ⟨BorrowedRawVec.headerRange args.toStorage, false, false, false⟩ (List.mem_append_left _ List.mem_cons_self)) h
      · exact regionOffStack entry (ownedMembers (stride := 8) (indirect := true)
          ⟨BorrowedRawVec.backingRange 8 args.toStorage, false, false, false⟩
            (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))) h
  have lengthMember : lengthReader args ∈ Regions args := lengthReaderMember
  have lengthRead : (Pol args sp m).read (args.header.toNat + 8) 4 :=
    regionRead entry lengthMember (access _ lengthMember) rfl (by decide) (by have := shape.2.1; omega)
      ⟨by decide, by rfl, by rfl⟩
  have lengthWord : WordAt frame.mem (args.header.toNat + 8) args.length := by
    have word := repFrame.1.2.2.1.2.2
    rwa [← len, BitVec.ofNat_toNat] at word
  obtain ⟨s, pro, proPC, proValues⟩ := prologue entry v vsp vh vi lengthRead lengthWord shape.2.2.1
  have start : sync entryBase m (⟨0, v⟩ : Regs) = m :=
    syncCapture entry.call.registers (by simpa using entry.call.pc) (by simpa using entry.call.nextPC)
  have proPC' : s.pc = 40 := by rwa [if_neg (Nat.le_of_not_gt valid |> Nat.not_lt.mpr)] at proPC
  have sAt : s = ⟨40, s.value⟩ := Regs.ext proPC' rfl
  have capMember : capacityReader args ∈ Regions args := capacityReaderMember valid
  have capRead : (Pol args sp m).read (args.header.toNat + 4) 4 :=
    regionRead entry capMember (access _ capMember) rfl (by decide) (by have := shape.2.1; omega)
      ⟨by decide, by rfl, by rfl⟩
  have spPro : s.value 2 = frameSp sp := by rw [proValues]; rfl
  have headPro : s.value 11 = args.header := by rw [proValues]; exact vh
  have lenPro : s.value 21 = args.length := by rw [proValues]; rfl
  obtain ⟨next, compared, nextPC, nextValues⟩ := compareCapacity entry ok s.value spPro headPro
    lenPro capRead repFrame.1.2.2.1.2.1 shape.2.2.1
  have comparing : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 6
      (sync entryBase frame s) (sync entryBase frame next) :=
    (congrArg (fun snapshot => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 6
      (sync entryBase frame snapshot) (sync entryBase frame next)) sAt.symm).mp
      (innerTrace entry (by decide) compared)
  have first : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 16
      m (sync entryBase frame next) :=
    (congrArg (fun machine => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 16
      machine (sync entryBase frame next)) start).mp ((innerTrace entry (by decide) pro).append comparing)
  have spNext : next.value 2 = frameSp sp := by rw [nextValues]; exact spPro
  have headerNext : next.value 19 = args.header := by rw [nextValues]; rfl
  have lenNext : next.value 21 = args.length := by rw [nextValues]; exact lenPro
  have indexNext : next.value 12 = args.index := by rw [nextValues, proValues]; exact vi
  have resultNext : next.value 8 = args.resultPointer := by rw [nextValues, proValues]; exact vr
  have keyNext : next.value 18 = input.value.key := by rw [nextValues, proValues]; exact vk
  have valNext : next.value 9 = input.value.value := by rw [nextValues, proValues]; exact vv
  have keptNext (r : Fin 32) (member : r ∈ ([22, 23] : List (Fin 32))) :
      next.value r = v r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rw [nextValues, proValues]
    rcases member with rfl | rfl <;> rfl
  have resultLayout := pairResultShape rfl
  have tagWrite : (Pol args sp m).write args.resultPointer.toNat 4 := by
    simpa using resultWriteAllowed entry valid access resultLayout 0 (by decide) (by
      change 4 ≤ (if BoundedVec.full args then 12 else 4)
      split <;> decide)
  have awayResult (byte : Nat) (low : (frameSp sp).toNat ≤ byte) (high : byte < sp.toNat) :
      byte < args.resultPointer.toNat ∨ args.resultPointer.toNat + 12 ≤ byte := by
    by_contra! inside
    have outside := resultOffStack entry
      (⟨by decide, inside.1, by change byte + 1 ≤ args.resultPointer.toNat + 12; omega⟩)
    have := frameSpNat entry
    omega
  by_cases full : args.length = args.capacity
  · have full' : BoundedVec.full args = true := by simp [BoundedVec.full, full]
    have lo := resultWriteAllowed entry valid access resultLayout 4 (by decide)
      (by simp [BoundedVec.pairResultWrite, full'])
    have hi := resultWriteAllowed entry valid access resultLayout 8 (by decide)
      (by simp [BoundedVec.pairResultWrite, full'])
    have fullTrace := capacityError entry ok next.value spNext resultNext resultLayout.2.2.1 lo hi
    have fullState : next = ⟨64, next.value⟩ := Regs.ext (by rwa [if_pos full] at nextPC) rfl
    let w := setv next.value 10 1
    let values := setWord (setWord frame (args.resultPointer.toNat + 4) (next.value 18))
      (args.resultPointer.toNat + 8) (next.value 9)
    let written := setWord values args.resultPointer.toNat 1
    have valuesOK : FrameOK linkedImage m resume values :=
      (ok.store entry reservedAll lo _).store entry reservedAll hi _
    have writtenOK : FrameOK linkedImage m resume written := valuesOK.store entry reservedAll tagWrite _
    have fullPart : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 4
        (sync entryBase frame next) (sync entryBase values (⟨136, w⟩ : Regs)) :=
      (congrArg (fun snapshot => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 4
        (sync entryBase frame snapshot) (sync entryBase values (⟨136, w⟩ : Regs))) fullState.symm).mp
        (innerTrace entry (n := 44) (by decide) fullTrace)
    have tagPart : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 1
        (sync entryBase values (⟨136, w⟩ : Regs)) (sync entryBase written (⟨140, w⟩ : Regs)) :=
      innerTrace entry (n := 44) (by decide) (writeResult entry valuesOK w spNext resultNext tagWrite)
    have frameSame : written.regs = m.regs := by
      simp only [written, values, frame, savedFrame, setWordRegisters]
    obtain ⟨final, done, memory⟩ := finish (frame := written) entry writtenOK w spNext
      ((first.append fullPart).append tagPart)
      (by
        intro byte low high
        have outside := awayResult byte low high
        change (storeWord (storeWord (storeWord frame.mem
          (args.resultPointer.toNat + 4) (next.value 18)) (args.resultPointer.toNat + 8) (next.value 9))
          args.resultPointer.toNat 1)[byte]? = _
        rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
          storeWordOutside _ _ _ _ (by omega)])
      (fun key _ _ => congrArg (fun regs => regs.get? key) frameSame)
      (fun r member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact keptNext 22 (by decide)
        · exact keptNext 23 (by decide))
    have preserved := preservesCallerOfMemoryFrame entry valid done.2.memory
    refine ⟨_, final, done, ?_⟩
    change BoundedVec.pairResult final args (BoundedVec.full args) input.value ∧ _
    rw [full']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [memory]
      exact wordAtStore _ _ _
    · intro _
      rw [memory]
      change BorrowedRawVec.pairAt (storeWord (storeWord (storeWord frame.mem
        (args.resultPointer.toNat + 4) (next.value 18)) (args.resultPointer.toNat + 8) (next.value 9))
        args.resultPointer.toNat 1) (args.resultPointer.toNat + 4) input.value
      rw [keyNext, valNext]
      exact ⟨((wordAtStore _ _ _).storeOther (Or.inl (by omega))).storeOther (Or.inr (by omega)),
        (wordAtStore _ _ _).storeOther (Or.inr (by omega))⟩
    · exact ⟨fullRepresentation pairs rep pairResultShape full' preserved,
        by simpa [returnWrites, full'] using preserved⟩
  · have room : args.length.toNat < args.capacity.toNat := by
      exact lt_of_le_of_ne leCapacity (fun eq => full (BitVec.eq_of_toNat_eq eq))
    have hasRoom : BoundedVec.full args = false := by simp [BoundedVec.full, full]
    have atMove : next.pc = 80 := by rwa [if_neg full] at nextPC
    have dataMember : dataReader args ∈ Regions args := dataReaderMember valid hasRoom
    have dataRead : (Pol args sp m).read args.header.toNat 4 :=
      regionRead entry dataMember (access _ dataMember) rfl (by decide) shape.2.1 ⟨by decide, by rfl, by rfl⟩
    obtain ⟨child, setup, pc, link, childSP, childResult, childVal, childKey, childHeader, childLen, src, slot, dst, count, childKeptMove⟩ :=
      prepareMove entry ok next.value spNext headerNext indexNext lenNext dataRead repFrame.1.2.2.1.1
    have moveState : next = ⟨80, next.value⟩ := Regs.ext atMove rfl
    have setup' : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 9
        (sync entryBase frame next) (sync shimBase frame child) :=
      (congrArg (fun snapshot => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 9
        (sync entryBase frame snapshot) (sync shimBase frame child)) moveState.symm).mp
        (innerTrace entry (n := 44) (by decide) setup)
    have present : IntegerRegistersPresent frame := entry.call.registers.withMem _
    obtain ⟨steps, moved, movedTrace, copy, saved, movedOK, syncMoved, same⟩ :=
      shiftTail entry ok present child pc link childSP src dst count repFrame len valid room access
    have moved' := movedTrace.weaken (other := returningImages) (by simp [returningImages] )
      ⟨Nat.le_refl _, Nat.le_refl _⟩ (AccessPolicy.refines_refl _)
      (by
        intro image member instruction
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact entry.call.beforeResume shimMember instruction
        · exact entry.call.beforeResume bodyMember instruction)
    let w := (capture moved 116).value
    have wSp : w 2 = frameSp sp := (same 2 (by decide) (by decide)).trans childSP
    have wHeader : w 19 = args.header := (same 19 (by decide) (by decide)).trans childHeader
    have wLen : w 21 = args.length := (same 21 (by decide) (by decide)).trans childLen
    have wResult : w 8 = args.resultPointer := (same 8 (by decide) (by decide)).trans
      (childResult.trans resultNext)
    have wKey : w 18 = input.value.key := (same 18 (by decide) (by decide)).trans (childKey.trans keyNext)
    have wVal : w 9 = input.value.value := (same 9 (by decide) (by decide)).trans (childVal.trans valNext)
    have validNat : args.index.toNat ≤ args.length.toNat := Nat.le_of_not_gt valid
    obtain ⟨srcNat, dstNat, countNat⟩ := copyRegisterAddresses (shift := 3) (by decide) validNat room rep.2
    have sourceRead : (child.value 11).toNat = source 8 args := (congrArg BitVec.toNat src).trans srcNat
    have destRead : (child.value 10).toNat = destination 8 args := by rw [dst, src]; exact dstNat
    have countRead : (child.value 12).toNat = copyLength 8 args := (congrArg BitVec.toNat count).trans countNat
    have wSlot : (w 20).toNat = source 8 args := by
      change ((capture moved 116).value 20).toNat = _
      rw [same 20 (by decide) (by decide), slot, sourceRead]
    have slotLo : (Pol args sp m).write (w 20).toNat 4 := by
      rw [wSlot]
      simpa [source] using slotWriteAllowed entry valid hasRoom access shape.2.2.2.2.1
        (by decide : 8 = 4 ∨ 8 = 8) 0 (by decide) (by decide)
    have slotHi : (Pol args sp m).write ((w 20).toNat + 4) 4 := by
      rw [wSlot]
      exact slotWriteAllowed entry valid hasRoom access shape.2.2.2.2.1 (by decide : 8 = 4 ∨ 8 = 8)
        4 (by decide) (by decide)
    have lengthWrite := lengthWriteAllowed entry valid hasRoom access shape.2.1
    let updated := insertedFrame (resumeFrame moved resume) (w 20).toNat args.header.toNat (w 18) (w 9) (w 21)
    let wEnd := setv (setv w 10 0) 21 (w 21 + 1)
    let written := setWord updated args.resultPointer.toNat 0
    have stackFits := entry.call.stackFits
    have geom := copyBounds (stride := 8) (by decide) validNat room rep.2
    have slotEnd : source 8 args + 8 ≤ args.data.toNat + 8 * args.capacity.toNat := by
      unfold source
      omega
    have slotFits : (w 20).toNat + 4 < 2 ^ 32 := by
      have endFits := rep.2
      change args.data.toNat + 8 * args.capacity.toNat < 2 ^ 32 at endFits
      rw [wSlot]
      omega
    have updatedOK : FrameOK linkedImage m resume updated :=
      ((movedOK.store entry reservedAll slotLo (w 18)).store entry reservedAll slotHi (w 9)).store
        entry reservedAll lengthWrite (w 21 + 1)
    have writtenOK : FrameOK linkedImage m resume written := updatedOK.store entry reservedAll tagWrite 0
    have writeTrace := writeInsertion entry movedOK w wSp wHeader shape.2.2.1 slotFits slotLo slotHi lengthWrite
    have afterMove : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 5
        moved (sync entryBase updated (⟨136, wEnd⟩ : Regs)) :=
      (congrArg (fun machine => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 5
        machine (sync entryBase updated (⟨136, wEnd⟩ : Regs))) syncMoved).mp
        (innerTrace entry (n := 44) (by decide) writeTrace)
    have tagPart := innerTrace entry (n := 44) (by decide)
      (writeResult entry updatedOK wEnd wSp wResult tagWrite)
    have headerApart (byte : Nat) (low : args.header.toNat ≤ byte) (high : byte < args.header.toNat + 12) :
        byte < sp.toNat - 64 ∨ sp.toNat ≤ byte :=
      regionOffStack entry (ownedMembers (stride := 8) (indirect := true)
        ⟨BorrowedRawVec.headerRange args.toStorage, false, false, false⟩ (List.mem_append_left _ List.mem_cons_self))
        ⟨by decide, low, by change byte + 1 ≤ args.header.toNat + 12; omega⟩
    have spill := spillAddress (frameSp sp) (by have := frameSpNat entry; omega)
    rw [frameSpNat entry] at spill
    have stackKept : ∀ byte, (frameSp sp).toNat ≤ byte → byte < sp.toNat →
        written.mem[byte]? = frame.mem[byte]? := by
      intro byte low high
      have offHeader : byte < args.header.toNat ∨ args.header.toNat + 12 ≤ byte := by
        by_contra! onHeader
        have := headerApart byte onHeader.1 onHeader.2
        have := frameSpNat entry
        omega
      have offData : byte < args.data.toNat ∨ args.data.toNat + 8 * args.capacity.toNat ≤ byte := by
        by_contra! onData
        have := backingOffStack entry onData.1 onData.2
        have := frameSpNat entry
        omega
      have offResult := awayResult byte low high
      have srcLow : args.data.toNat ≤ source 8 args := by unfold source; omega
      have dstLow : args.data.toNat ≤ destination 8 args := by unfold destination; omega
      change (storeWord (storeWord (storeWord (storeWord moved.mem (w 20).toNat (w 18))
        ((w 20).toNat + 4) (w 9)) (args.header.toNat + 8) (w 21 + 1)) args.resultPointer.toNat 0)[byte]? = _
      rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
        storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega)]
      exact (copy.untouched byte (by rw [destRead, countRead]; omega)
        (by rw [childSP, spill]; have := frameSpNat entry; omega)).trans (by rw [syncMem])
    have keptEnd (r : Fin 32) (member : r ∈ ([22, 23] : List (Fin 32))) :
        wEnd r = v r := by
      have nonclobbered : reg_of_fin r ∉ CallClobbered := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> decide
      have tracked : r ∈ regsTracked := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> decide
      have sameReg := (same r tracked nonclobbered).trans
        ((childKeptMove r member).trans (keptNext r member))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact sameReg
    obtain ⟨final, done, memory⟩ := finish (frame := written) entry writtenOK wEnd wSp
      ((((first.append setup').append moved').append afterMove).append tagPart) stackKept
      (childFrameRegisters (show frame.regs = m.regs by simp only [frame, savedFrame, setWordRegisters]) saved resume) keptEnd
    have preserved := preservesCallerOfMemoryFrame entry valid done.2.memory
    have headerSeparation := shape.2.2.2.2.2.2
    have resultSeparation := resultLayout.2.2.2.2
    have shifted : ∀ i < copyLength 8 args, final.mem[destination 8 args + i]? =
        m.mem[source 8 args + i]? := by
      intro i inside
      have copied := copy.copied i (by rwa [countRead])
      rw [destRead, sourceRead, syncMem] at copied
      have inData : (BorrowedRawVec.backingRange 8 args.toStorage).contains (destination 8 args + i) 1 :=
        ⟨by decide, by change args.data.toNat ≤ destination 8 args + i; unfold destination; omega, by
          change destination 8 args + i + 1 ≤ args.data.toNat + 8 * args.capacity.toNat
          have := geom.2.1
          omega⟩
      have headerOutside := ByteRange.separated (ByteRange.symmDisjoint headerSeparation) inData
        (show 0 < 12 by decide)
      have resultOutside := ByteRange.separated (ByteRange.symmDisjoint resultSeparation) inData
        (show 0 < 12 by decide)
      change destination 8 args + i < args.header.toNat ∨
        args.header.toNat + 12 ≤ destination 8 args + i at headerOutside
      change destination 8 args + i < args.resultPointer.toNat ∨
        args.resultPointer.toNat + 12 ≤ destination 8 args + i at resultOutside
      rw [memory]
      change (storeWord (storeWord (storeWord (storeWord moved.mem (w 20).toNat (w 18))
        ((w 20).toNat + 4) (w 9)) (args.header.toNat + 8) (w 21 + 1))
        args.resultPointer.toNat 0)[destination 8 args + i]? = _
      rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
        storeWordOutside _ _ _ _ (by rw [wSlot]; unfold source destination; omega),
        storeWordOutside _ _ _ _ (by rw [wSlot]; unfold source destination; omega)]
      exact copied.trans (stackOnly _ (backingOffStack entry (by unfold source; omega) (by
        have := geom.1
        have := geom.2.1
        omega)))
    have newValue : BorrowedRawVec.pairAt final.mem (source 8 args) input.value := by
      have outHeader : source 8 args + 8 ≤ args.header.toNat ∨
          args.header.toNat + 12 ≤ source 8 args := by
        rcases headerSeparation with h | h | h | h
        all_goals
          dsimp [BorrowedRawVec.headerRange, BorrowedRawVec.backingRange] at h
          unfold source at *
          omega
      have outResult : source 8 args + 8 ≤ args.resultPointer.toNat ∨
          args.resultPointer.toNat + 12 ≤ source 8 args := by
        rcases resultSeparation with h | h | h | h
        all_goals
          dsimp [BoundedVec.resultRange, BorrowedRawVec.backingRange] at h
          unfold source at *
          omega
      rw [memory]
      change BorrowedRawVec.pairAt (storeWord (storeWord (storeWord (storeWord moved.mem (w 20).toNat (w 18))
        ((w 20).toNat + 4) (w 9)) (args.header.toNat + 8) (w 21 + 1))
        args.resultPointer.toNat 0) (source 8 args) input.value
      rw [wSlot, wKey, wVal]
      exact ⟨(((wordAtStore _ _ _).storeOther (Or.inl (by omega))).storeOther
          (by omega)).storeOther (by omega),
        ((wordAtStore _ _ _).storeOther (by omega)).storeOther (by omega)⟩
    have newLength : WordAt final.mem (args.header.toNat + 8) (BitVec.ofNat 32 (input.elements.length + 1)) := by
      rw [memory]
      have newLen : w 21 + 1 = BitVec.ofNat 32 (input.elements.length + 1) := by
        rw [wLen, ← len, BitVec.ofNat_add, BitVec.ofNat_toNat]
        rfl
      have apart := resultLayout.2.2.2.1
      change WordAt (storeWord (storeWord _ (args.header.toNat + 8) (w 21 + 1))
        args.resultPointer.toNat 0) _ _
      rw [← newLen]
      apply (wordAtStore _ _ _).storeOther
      rcases apart with h | h | h | h <;> dsimp [BoundedVec.resultRange, BorrowedRawVec.headerRange] at h <;> omega
    have resultRep : BoundedVec.representation 8 BorrowedRawVec.pairAt final.mem args.toStorage
        (inserted input.elements input.index.toNat input.value) := by
      rw [← sameIndex]
      exact insertedPostRepresentation pairs rep len validNat room hasRoom pairResultShape
        preserved shifted newValue newLength
    refine ⟨_, final, done, ?_⟩
    change BoundedVec.pairResult final args (BoundedVec.full args) input.value ∧ _
    rw [hasRoom]
    refine ⟨⟨?_, fun impossible => Bool.noConfusion impossible⟩, resultRep, ?_⟩
    · rw [memory]
      exact wordAtStore _ _ _
    · simpa [returnWrites, hasRoom] using preserved

end Routines.BoundedVecPairInsert
