import Routines.Borrowed.Execution
import Routines.BoundedVecU32New.Code
import Riscfree.BoundedVec.Spec
import Riscfree.RV32.ConcreteContract

namespace Routines.BoundedVecNew

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 BorrowedRawVec
open Routines.BorrowedExecution hiding Word

abbrev program := BoundedVecU32New.program

def image (base : Word) : ExecutableImage :=
  ⟨base, program, none, [⟨0x80000000, 0x381c⟩, ⟨0x8000381c, 0x5bf⟩]⟩

abbrev text (base : Word) : LinkedImage := ⟨base, program.main⟩

theorem uncompressed (base : Word) :
    ∀ word ∈ (text base).code, isRVC (word.1.extractLsb' 0 16) = false := by
  intro word h
  change word ∈ BoundedVecU32New.instructions at h
  simp only [BoundedVecU32New.instructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

def newHandle (m : Machine) (args : Storage) : Machine :=
  setWord (setWord (setWord m args.header.toNat args.data)
    (args.header.toNat + 4) args.capacity) (args.header.toNat + 8) 0

theorem newHandlePost {Element : Type} (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop)
    (args : Storage) (before : Machine) (valid : layout stride args) :
    represents stride elementAt (newHandle before args).mem args [] ∧
    preservesOutside before (newHandle before args) [headerRange args] := by
  refine ⟨⟨valid, Nat.zero_le _, ⟨?_, ?_, ?_⟩, by simp [elementsAt]⟩, ?_⟩
  · exact ((wordAtStore _ _ _).storeOther (Or.inl (by omega))).storeOther (Or.inl (by omega))
  · exact (wordAtStore _ _ _).storeOther (Or.inl (by omega))
  · exact wordAtStore _ _ _
  · intro byte unchanged
    have outside := unchanged (headerRange args) List.mem_cons_self
    change ¬ (0 < 1 ∧ args.header.toNat ≤ byte ∧ byte + 1 ≤ args.header.toNat + 12) at outside
    change (storeWord (storeWord (storeWord before.mem args.header.toNat args.data)
      (args.header.toNat + 4) args.capacity) (args.header.toNat + 8) 0)[byte]? = _
    rw [storeWordOutside _ _ _ _ (by omega), storeWordOutside _ _ _ _ (by omega),
      storeWordOutside _ _ _ _ (by omega)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem correct {Element : Type} (stride : Nat) (elementAt : ByteMemory → Nat → Element → Prop)
    (base : Word) (lower : 0x80000000 ≤ base.toNat) (upper : base.toNat + 16 ≤ 0x8000381c) :
    CorrectCall (BoundedVec.newBehavior stride elementAt) (image base) 0 := by
  intro args cap resume sp m ⟨_, bind, entry⟩
  obtain ⟨⟨out, data, capacity, capEq, valid, ptrAccess, capacityAccess, lenAccess⟩, endFits⟩ := bind
  have align := valid.2.1
  have fits := valid.2.2.1
  let s := entrySnapshot m
  have initi := syncEntry entry.call
  change sync base m (entrySnapshot m) = m at initi
  have hdr := entryValue (idx := 10) ((readXReg_succ (reg := 10)).mpr out)
  have buf := entryValue (idx := 11) ((readXReg_succ (reg := 11)).mpr data)
  have sizeReg := entryValue (idx := 12) ((readXReg_succ (reg := 12)).mpr capacity)
  change s.value 10 = args.header at hdr
  change s.value 11 = args.data at buf
  change s.value 12 = cap at sizeReg
  rw [← capEq] at sizeReg
  let p := WordPolicy m (callPolicy (image base) (StackRange.below sp 0)
    ((BoundedVec.newBehavior stride elementAt).regions args))
  have ctx : WordContext (text base) p resume m := by
    refine context entry (text base) (program.mainMember _) BoundedVecU32New.linkedWordsDecode
      (uncompressed base) ⟨0x80000000, 0x381c⟩ (by simp [image]) ?_
    intro byte low high
    change base.toNat ≤ byte at low
    change byte < base.toNat + 16 at high
    change 0 < 1 ∧ 0x80000000 ≤ byte ∧ byte + 1 ≤ 0x8000381c
    omega
  let region : CallerRegion := ⟨headerRange args, false, true, false⟩
  have mem : region ∈ (BoundedVec.newBehavior stride elementAt).regions args := List.mem_cons_self
  have writable (offset : Nat) (bound : offset ≤ 8) (aligned : offset % 4 = 0)
      (access : wordAccess m (args.header.toNat + offset) false true) :
      p.write (args.header.toNat + offset) 4 := by
    apply writeGrant (by omega) (by omega) access region mem rfl
    change 0 < 4 ∧ args.header.toNat ≤ args.header.toNat + offset ∧
      args.header.toNat + offset + 4 ≤ args.header.toNat + 12
    omega
  have canPtr : p.write args.header.toNat 4 := writable 0 (by decide) (by decide) ptrAccess
  have canCap := writable 4 (by decide) (by decide) capacityAccess
  have canLen := writable 8 (by decide) (by decide) lenAccess
  let m1 := setWord m args.header.toNat args.data
  let m2 := setWord m1 (args.header.toNat + 4) args.capacity
  let m3 := newHandle m args
  let s1 := s.jump 4
  let s2 := s.jump 8
  let s3 := s.jump 12
  let s4 := s.jump (resume - base)
  have ctx1 := ctx.afterStore args.data canPtr
  have ctx2 := ctx1.afterStore args.capacity canCap
  have ctx3 := ctx2.afterStore (0 : Word) canLen
  have a : Trace (text base) p resume sp 1 (sync base m s) (sync base m1 s1) := by
    apply storeAt ctx entry.call.sp s s1 ⟨0, by change 0 < 4; decide⟩ rfl rfl
      (read s base m 10 (by decide)) (by rw [← buf]; exact read s base m 11 (by decide))
    · change (s.value 10 + 0#32).toNat = args.header.toNat
      rw [BitVec.add_zero, hdr]
    · exact canPtr
    · exact s.jumps _
  have b : Trace (text base) p resume sp 1 (sync base m1 s1) (sync base m2 s2) := by
    apply storeAt ctx1 entry.call.sp s1 s2 ⟨1, by change 1 < 4; decide⟩ rfl rfl
      (read s1 base m1 10 (by decide)) (by change read_xreg 12 (sync base m1 s1) = .ok args.capacity (sync base m1 s1); rw [← sizeReg]; exact read s1 base m1 12 (by decide))
    · change (s.value 10 + BitVec.ofNat 32 4).toNat = _
      rw [hdr, offsetNat _ _ (by omega)]
    · change p.write (args.header.toNat + 4) 4
      exact canCap
    · exact s1.jumps _
  have c : Trace (text base) p resume sp 1 (sync base m2 s2) (sync base m3 s3) := by
    apply storeAt ctx2 entry.call.sp s2 s3 ⟨2, by change 2 < 4; decide⟩ rfl rfl
      (read s2 base m2 10 (by decide)) (readZero s2 base m2)
    · change (s.value 10 + BitVec.ofNat 32 8).toNat = _
      rw [hdr, offsetNat _ _ (by omega)]
    · change p.write (args.header.toNat + 8) 4
      exact canLen
    · exact s2.jumps _
  have returned : Trace (text base) p resume sp 1 (sync base m3 s3) (sync base m3 s4) :=
    ctx3.ret ⟨3, by change 3 < 4; decide⟩ rfl rfl (by decide) (s3.jumps _)
      (within s3 entry.call.sp) (within s4 entry.call.sp)
  have trace := a.append (b.append (c.append returned))
  change Trace (text base) p resume sp 4 (sync base m (entrySnapshot m)) (sync base m3 s4) at trace
  rw [initi] at trace
  have regs : m3.regs = m.regs := rfl
  have result := callResult (image := image base) (text := text base)
    (regions := (BoundedVec.newBehavior stride elementAt).regions args) (frame := m3) (last := s4)
    rfl entry.call regs trace (by decide) rfl
  refine ⟨4, sync base m3 s4, result, ?_⟩
  change BoundedVec.representation stride elementAt (sync base m3 s4).mem args [] ∧
    preservesOutside m (sync base m3 s4) [headerRange args]
  obtain ⟨rep, same⟩ := newHandlePost stride elementAt args m valid
  exact ⟨⟨by simpa only [syncMem] using rep, endFits⟩,
    by intro byte h; rw [syncMem]; exact same byte h⟩

end Routines.BoundedVecNew
