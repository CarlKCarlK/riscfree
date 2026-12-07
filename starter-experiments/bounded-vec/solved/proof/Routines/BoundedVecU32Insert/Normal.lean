import Routines.BoundedVecU32Insert.Move
import Routines.BoundedVec.Finish
import Routines.BoundedVec.InsertPost

namespace Routines.BoundedVecU32Insert

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Routines.BoundedVec

set_option maxRecDepth 65536

abbrev returningImages : List LinkedImage :=
  [mainTake 35, Memmove.shimText shimBase shimOffset, Memmove.text bodyBase]

private theorem mainBefore {args resume sp m} (entry : Entry args resume sp m)
    {n : Nat} (index : Fin (mainTake n).code.length) : (mainTake n).address index ≠ resume :=
  fun same => entry.call.beforeResume mainMember ⟨index.val,
    Nat.lt_of_lt_of_le index.isLt (mainTakePrefix n).2.length_le⟩ same

private theorem innerTrace {args resume sp m count first last n} (entry : Entry args resume sp m)
    (small : n ≤ 35)
    (trace : LinkedTrace [mainTake n] (Rng sp) (Pol args sp m) resume count first last) :
    LinkedTrace returningImages (Rng sp) (Pol args sp m) resume count first last :=
  trace.widen (by
    intro text member
    rw [List.mem_singleton.mp member]
    refine ⟨mainTake 35, List.mem_cons_self, rfl, ?_⟩
    change instructions.take n <+: instructions.take 35
    have eq := List.take_take (l := instructions) (i := n) (j := 35)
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
    · exact ⟨_, mainMember, mainTakePrefix 35⟩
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
      m (sync entryBase frame (⟨108, w⟩ : Regs)))
    (stackKept : ∀ byte, (frameSp sp).toNat ≤ byte → byte < sp.toNat →
      frame.mem[byte]? = (savedFrame m sp (capture m 0).value).mem[byte]?)
    (untracked : ∀ key ∉ CallClobbered, (∀ r ∈ regsTracked, reg_of_fin r ≠ key) →
      frame.regs.get? key = m.regs.get? key)
    (unchanged : ∀ r ∈ ([20, 21, 22, 23] : List (Fin 32)), w r = (capture m 0).value r) :
    ∃ final, OutcomeResult images (Rng sp) (callPolicy linkedImage (Rng sp) (Regions args))
        resume handlerBase .returned (n + 8) m final ∧
      final.mem = frame.mem ∧ final.regs.get? Register.x10 = some (w 10) ∧
      final.regs.get? Register.x11 = some (w 8) := by
  let v := (capture m 0).value
  have link : v 1 = resume := captureValue ((readXReg_succ (reg := 1)).mpr (readReg_succ.mp entry.call.mode.ra))
  have originalSP : v 2 = sp := captureValue ((readXReg_succ (reg := 2)).mpr entry.call.sp)
  have top := frameSpNat entry
  have fits := entry.call.stackFits
  obtain ⟨ra, s0, s1, s2, s3⟩ := savedWords (m := m) (sp := sp) v
  obtain ⟨last, trace, pc, restoredSp, restored0, restored1, restored2, restored3, tag, value, other⟩ :=
    epilogue entry ok w v spValue link
      (ra.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s0.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s1.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s2.congr fun byte low high => stackKept byte (by omega) (by omega))
      (s3.congr fun byte low high => stackKept byte (by omega) (by omega))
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
      | exact (other _ (by decide)).trans (unchanged _ (by decide))
  exact ⟨_, ⟨finalLinksReturned complete returnedAvoids .returned,
    by omega, liftReturn entry complete, (readReg_succ.mp (syncReadPC last)).trans (congrArg some pc),
    (snapshotNextPC last _ _).trans (congrArg some pc), registerFrame⟩, syncMem _,
    ((readXReg_succ (reg := 10)).mp (syncRead last (index := 10) (by decide))).trans (congrArg some tag),
    ((readXReg_succ (reg := 11)).mp (syncRead last (index := 11) (by decide))).trans (congrArg some value)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
theorem returningCall {args : BoundedVec.InsertArgs} {input : BorrowedRawVec.InsertInput Word}
    {resume sp : Word} {m : Machine}
    (admissible : OutcomeAdmissible Spec linkedImage 64 args input resume sp m)
    (valid : ¬ BoundedVec.invalid args) :
    ∃ count final, OutcomeResult images (Rng sp) (callPolicy linkedImage (Rng sp) (Regions args))
        resume handlerBase .returned count m final ∧
      Spec.post args input .returned m final := by
  obtain ⟨_, ⟨⟨header, index, value⟩, sameIndex, _, len, rep, resultShape, access⟩, entry⟩ := admissible
  have shape := rep.1.1
  have lenCap := rep.1.2.1
  have leCapacity : args.length.toNat ≤ args.capacity.toNat := by omega
  let v := (capture m 0).value
  let frame := savedFrame m sp v
  have ok : FrameOK linkedImage m resume frame := savedFrameOK entry v
  have vsp : v 2 = sp := captureValue ((readXReg_succ (reg := 2)).mpr entry.call.sp)
  have vh : v 10 = args.header := captureValue ((readXReg_succ (reg := 10)).mpr header)
  have vi : v 11 = args.index := captureValue ((readXReg_succ (reg := 11)).mpr index)
  have vv : v 12 = input.value := captureValue ((readXReg_succ (reg := 12)).mpr value)
  have stackOnly : StackOnly m frame sp 64 := by
    intro byte outside
    exact savedFrameOutside entry v byte (by omega)
  have repFrame : BoundedVec.representation 4 WordAt frame.mem args.toStorage input.elements :=
    representationCongr words rep fun byte inside => by
      apply stackOnly
      rcases inside with h | h
      · exact regionOffStack entry (ownedMembers (stride := 4) (indirect := false)
          ⟨BorrowedRawVec.headerRange args.toStorage, false, false, false⟩ (List.mem_append_left _ List.mem_cons_self)) h
      · exact regionOffStack entry (ownedMembers (stride := 4) (indirect := false)
          ⟨BorrowedRawVec.backingRange 4 args.toStorage, false, false, false⟩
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
  have proPC' : s.pc = 32 := by rwa [if_neg (Nat.le_of_not_gt valid |> Nat.not_lt.mpr)] at proPC
  have sAt : s = ⟨32, s.value⟩ := Regs.ext proPC' rfl
  have capMember : capacityReader args ∈ Regions args := capacityReaderMember valid
  have capRead : (Pol args sp m).read (args.header.toNat + 4) 4 :=
    regionRead entry capMember (access _ capMember) rfl (by decide) (by have := shape.2.1; omega)
      ⟨by decide, by rfl, by rfl⟩
  have spPro : s.value 2 = frameSp sp := by rw [proValues]; rfl
  have headPro : s.value 10 = args.header := by rw [proValues]; exact vh
  have lenPro : s.value 19 = args.length := by rw [proValues]; rfl
  obtain ⟨next, compared, nextPC, nextValues⟩ := compareCapacity entry ok s.value spPro headPro
    lenPro capRead repFrame.1.2.2.1.2.1 shape.2.2.1
  have comparing : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 4
      (sync entryBase frame s) (sync entryBase frame next) :=
    (congrArg (fun snapshot => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 4
      (sync entryBase frame snapshot) (sync entryBase frame next)) sAt.symm).mp
      (innerTrace entry (by decide) compared)
  have first : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 12
      m (sync entryBase frame next) :=
    (congrArg (fun machine => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 12
      machine (sync entryBase frame next)) start).mp ((innerTrace entry (by decide) pro).append comparing)
  have spNext : next.value 2 = frameSp sp := by rw [nextValues]; exact spPro
  have headerNext : next.value 9 = args.header := by rw [nextValues]; rfl
  have lenNext : next.value 19 = args.length := by rw [nextValues]; exact lenPro
  have indexNext : next.value 11 = args.index := by rw [nextValues, proValues]; exact vi
  have argNext : next.value 8 = input.value := by rw [nextValues, proValues]; exact vv
  have keptNext (r : Fin 32) (member : r ∈ ([20, 21, 22, 23] : List (Fin 32))) :
      next.value r = v r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rw [nextValues, proValues]
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  by_cases full : args.length = args.capacity
  · have full' : BoundedVec.full args = true := by simp [BoundedVec.full, full]
    have fullTrace := capacityError entry ok next (by rwa [if_pos full] at nextPC) spNext
    let w := setv next.value 10 1
    obtain ⟨final, done, memory, tag, returned⟩ := finish entry ok w spNext
      (first.append (innerTrace entry (by decide) fullTrace)) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun r member => by
        have other : r ≠ 10 := fun eq => by subst r; exact absurd member (by decide)
        simpa [w, setv, other] using keptNext r member)
    have preserved := preservesCallerOfMemoryFrame entry valid done.2.memory
    refine ⟨_, final, done, ?_⟩
    change BoundedVec.u32Result final args (BoundedVec.full args) input.value ∧ _
    rw [full']
    refine ⟨⟨tag, fun _ => returned.trans (congrArg some argNext)⟩, ?_⟩
    simp only [if_true]
    exact ⟨memory.symm ▸ repFrame, by simpa [returnWrites, full'] using preserved⟩
  · have room : args.length.toNat < args.capacity.toNat := by
      exact lt_of_le_of_ne leCapacity (fun eq => full (BitVec.eq_of_toNat_eq eq))
    have hasRoom : BoundedVec.full args = false := by simp [BoundedVec.full, full]
    have atMove : next.pc = 56 := by rwa [if_neg full] at nextPC
    have dataMember : dataReader args ∈ Regions args := dataReaderMember valid hasRoom
    have dataRead : (Pol args sp m).read args.header.toNat 4 :=
      regionRead entry dataMember (access _ dataMember) rfl (by decide) shape.2.1 ⟨by decide, by rfl, by rfl⟩
    obtain ⟨child, setup, pc, link, childSP, childValue, childHeader, childLen, src, slot, dst, count, childKeptMove⟩ :=
      prepareMove entry ok next.value spNext headerNext indexNext lenNext dataRead repFrame.1.2.2.1.1
    have moveState : next = ⟨56, next.value⟩ := Regs.ext atMove rfl
    have setup' : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 9
        (sync entryBase frame next) (sync shimBase frame child) :=
      (congrArg (fun snapshot => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 9
        (sync entryBase frame snapshot) (sync shimBase frame child)) moveState.symm).mp
        (innerTrace entry (n := 35) (by decide) setup)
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
    let w := (capture moved 92).value
    have wSp : w 2 = frameSp sp := (same 2 (by decide) (by decide)).trans childSP
    have wHeader : w 9 = args.header := (same 9 (by decide) (by decide)).trans childHeader
    have wLen : w 19 = args.length := (same 19 (by decide) (by decide)).trans childLen
    have wValue : w 8 = input.value := (same 8 (by decide) (by decide)).trans (childValue.trans argNext)
    have validNat : args.index.toNat ≤ args.length.toNat := Nat.le_of_not_gt valid
    obtain ⟨srcNat, dstNat, countNat⟩ := copyRegisterAddresses (shift := 2) (by decide) validNat room rep.2
    have sourceRead : (child.value 11).toNat = source 4 args := (congrArg BitVec.toNat src).trans srcNat
    have destRead : (child.value 10).toNat = destination 4 args := by rw [dst, src]; exact dstNat
    have countRead : (child.value 12).toNat = copyLength 4 args := (congrArg BitVec.toNat count).trans countNat
    have wSlot : (w 18).toNat = source 4 args := by
      change ((capture moved 92).value 18).toNat = _
      rw [same 18 (by decide) (by decide), slot, sourceRead]
    have slotWrite : (Pol args sp m).write (w 18).toNat 4 := by
      rw [wSlot]
      simpa [source] using slotWriteAllowed entry valid hasRoom access shape.2.2.2.2.1
        (by decide : 4 = 4 ∨ 4 = 8) 0 (by decide) (by decide)
    have lengthWrite := lengthWriteAllowed entry valid hasRoom access shape.2.1
    let updated := insertedFrame (resumeFrame moved resume) (w 18).toNat args.header.toNat (w 8) (w 19)
    let wEnd := setv (setv w 10 0) 19 (w 19 + 1)
    have updatedOK : FrameOK linkedImage m resume updated :=
      (movedOK.store entry reservedAll slotWrite (w 8)).store entry reservedAll lengthWrite (w 19 + 1)
    have writeTrace := writeInsertion entry movedOK w wSp wHeader shape.2.2.1 slotWrite lengthWrite
    have afterMove : LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 4
        moved (sync entryBase updated (⟨108, wEnd⟩ : Regs)) :=
      (congrArg (fun machine => LinkedTrace returningImages (Rng sp) (Pol args sp m) resume 4
        machine (sync entryBase updated (⟨108, wEnd⟩ : Regs))) syncMoved).mp
        (innerTrace entry (by decide) writeTrace)
    have headerApart (byte : Nat) (low : args.header.toNat ≤ byte) (high : byte < args.header.toNat + 12) :
        byte < sp.toNat - 64 ∨ sp.toNat ≤ byte :=
      regionOffStack entry (ownedMembers (stride := 4) (indirect := false)
        ⟨BorrowedRawVec.headerRange args.toStorage, false, false, false⟩ (List.mem_append_left _ List.mem_cons_self))
        ⟨by decide, low, by change byte + 1 ≤ args.header.toNat + 12; omega⟩
    have spill := spillAddress (frameSp sp) (by have := frameSpNat entry; have := entry.call.stackFits; omega)
    rw [frameSpNat entry] at spill
    have stackFits := entry.call.stackFits
    have geom := copyBounds (stride := 4) (by decide) validNat room rep.2
    have headerData := shape.2.2.2.2.2.2
    have stackKept : ∀ byte, (frameSp sp).toNat ≤ byte → byte < sp.toNat →
        updated.mem[byte]? = frame.mem[byte]? := by
      intro byte low high
      have offHeader : byte < args.header.toNat ∨ args.header.toNat + 12 ≤ byte := by
        by_contra! onHeader
        have := headerApart byte onHeader.1 onHeader.2
        have := frameSpNat entry
        omega
      have offData : byte < args.data.toNat ∨ args.data.toNat + 4 * args.capacity.toNat ≤ byte := by
        by_contra! onData
        have := backingOffStack entry onData.1 onData.2
        have := frameSpNat entry
        omega
      have sourceEnd : source 4 args + 4 ≤ args.data.toNat + 4 * args.capacity.toNat := by
        unfold source
        omega
      have srcLow : args.data.toNat ≤ source 4 args := by unfold source; omega
      have dstLow : args.data.toNat ≤ destination 4 args := by unfold destination; omega
      change (storeWord (storeWord moved.mem (w 18).toNat (w 8)) (args.header.toNat + 8) (w 19 + 1))[byte]? = _
      rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega)]
      exact (copy.untouched byte (by rw [destRead, countRead]; omega)
        (by rw [childSP, spill]; have := frameSpNat entry; omega)).trans (by rw [syncMem])
    have keptEnd (r : Fin 32) (member : r ∈ ([20, 21, 22, 23] : List (Fin 32))) :
        wEnd r = v r := by
      have nonclobbered : reg_of_fin r ∉ CallClobbered := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide
      have tracked : r ∈ regsTracked := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide
      have childKept : child.value r = next.value r := childKeptMove r member
      have sameReg := (same r tracked nonclobbered).trans (childKept.trans (keptNext r member))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> exact sameReg
    obtain ⟨final, done, memory, tag, _⟩ := finish entry updatedOK wEnd wSp
      (((first.append setup').append moved').append afterMove) stackKept
      (childFrameRegisters (show frame.regs = m.regs from rfl) saved resume) keptEnd
    have preserved := preservesCallerOfMemoryFrame entry valid done.2.memory
    have headerSeparation := shape.2.2.2.2.2.2
    have shifted : ∀ i < copyLength 4 args, final.mem[destination 4 args + i]? =
        m.mem[source 4 args + i]? := by
      intro i inside
      have copied := copy.copied i (by rwa [countRead])
      rw [destRead, sourceRead, syncMem] at copied
      have inData : (BorrowedRawVec.backingRange 4 args.toStorage).contains (destination 4 args + i) 1 :=
        ⟨by decide, by change args.data.toNat ≤ destination 4 args + i; unfold destination; omega, by
          change destination 4 args + i + 1 ≤ args.data.toNat + 4 * args.capacity.toNat
          have := geom.2.1
          omega⟩
      have headerOutside := ByteRange.separated (ByteRange.symmDisjoint headerSeparation) inData
        (show 0 < 12 by decide)
      change destination 4 args + i < args.header.toNat ∨
        args.header.toNat + 12 ≤ destination 4 args + i at headerOutside
      rw [memory]
      change (storeWord (storeWord moved.mem (w 18).toNat (w 8)) (args.header.toNat + 8)
        (w 19 + 1))[destination 4 args + i]? = _
      rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by
        rw [wSlot]; unfold source destination; omega)]
      exact copied.trans (stackOnly _ (backingOffStack entry (by unfold source; omega) (by
        have := geom.1
        have := geom.2.1
        omega)))
    have newValue : WordAt final.mem (source 4 args) input.value := by
      rw [memory]
      change WordAt (storeWord (storeWord moved.mem (w 18).toNat (w 8)) (args.header.toNat + 8)
        (w 19 + 1)) (source 4 args) input.value
      rw [← wSlot, ← wValue]
      apply (wordAtStore _ _ _).storeOther
      rw [wSlot]
      have inBacking : (BorrowedRawVec.backingRange 4 args.toStorage).contains (source 4 args) 4 :=
        ⟨by decide, by change args.data.toNat ≤ source 4 args; unfold source; omega, by
          change source 4 args + 4 ≤ args.data.toNat + 4 * args.capacity.toNat
          unfold source
          omega⟩
      have apart := shape.2.2.2.2.2.2
      have nonempty := inBacking.2.2
      change source 4 args + 4 ≤ args.data.toNat + 4 * args.capacity.toNat at nonempty
      rcases apart with h | h | h | h
      all_goals
        dsimp [BorrowedRawVec.headerRange, BorrowedRawVec.backingRange] at h
        unfold source at *
        omega
    have newLength : WordAt final.mem (args.header.toNat + 8) (BitVec.ofNat 32 (input.elements.length + 1)) := by
      rw [memory]
      have newLen : w 19 + 1 = BitVec.ofNat 32 (input.elements.length + 1) := by
        rw [wLen, ← len, BitVec.ofNat_add, BitVec.ofNat_toNat]
        rfl
      rw [← newLen]
      exact wordAtStore _ _ _
    have resultRep : BoundedVec.representation 4 WordAt final.mem args.toStorage
        (inserted input.elements input.index.toNat input.value) := by
      rw [← sameIndex]
      exact insertedPostRepresentation words rep len validNat room hasRoom resultShape
        preserved shifted newValue newLength
    refine ⟨_, final, done, ?_⟩
    change BoundedVec.u32Result final args (BoundedVec.full args) input.value ∧ _
    rw [hasRoom]
    exact ⟨⟨tag, fun impossible => Bool.noConfusion impossible⟩, resultRep, by simpa [returnWrites, hasRoom] using preserved⟩

end Routines.BoundedVecU32Insert
