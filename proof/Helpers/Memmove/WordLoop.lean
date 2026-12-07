import Helpers.Memmove.Shim
import Helpers.Memmove.Overlap
import Riscfree.RV32.LinkedCalls
import Riscfree.RV32.ByteCalls

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/WordLoop.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

abbrev Word := BitVec 32

structure Cursor where
  pc : Word
  value : Fin 32 → Word

instance : RegisterView Cursor where
  pc := Cursor.pc
  value := Cursor.value
  tracked := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17]
  distinct := by decide
  nonzero := by decide

def put (state : Cursor) (register : Fin 32) (value : Word) : Cursor :=
  ⟨state.pc + 4, fun index => if index = register then value else state.value index⟩

def jump (state : Cursor) (pc : Word) : Cursor := { state with pc }

theorem putWrites (s : Cursor) (reg : Fin 32) (val : Word) :
    Writes s (put s reg val) reg val := ⟨rfl, fun _ _ => rfl⟩

theorem jumpWrites (s : Cursor) (pc : Word) : Jumps s (jump s pc) pc :=
  ⟨rfl, fun _ _ => rfl⟩

theorem within (s : Cursor) {frame : Machine} {base : Word} {range : StackRange}
    (stack : range.spWithin frame) : range.spWithin (sync base frame s) := by
  obtain ⟨sp, read, low, high⟩ := stack
  exact ⟨sp, (syncFrame s Register.x2 (by decide) (by decide) (by decide)).trans read, low, high⟩

abbrev text (base : Word) : LinkedImage := ⟨base, body⟩

def shimText (base : Word) (hi : BitVec 20) (lo : BitVec 12) : LinkedImage := ⟨base, shimAt hi lo⟩

/-- The linked placement of the shim and the body: the shim's `jr` reaches
the body's first word. -/
structure ShimLink (shimBase bodyBase : Word) (hi : BitVec 20) (lo : BitVec 12) : Prop where
  reaches : shimBase + shimTarget hi lo = bodyBase
  aligned : BitVec.ofBool bodyBase[1] = 0#1
  even : 0xfffffffe#32 &&& bodyBase = bodyBase

set_option maxRecDepth 8192 in
theorem shimSteps {shimBase bodyBase : Word} {hi : BitVec 20} {lo : BitVec 12}
    (link : ShimLink shimBase bodyBase hi lo)
    {stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (shimText shimBase hi lo) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 0) :
    ∃ (last : Cursor), last.pc = 0 ∧
      last.value 10 = s.value 10 ∧ last.value 11 = s.value 11 ∧ last.value 12 = s.value 12 ∧
      LinkedTrace [shimText shimBase hi lo] range policy stop 2 (sync shimBase frame s)
        (sync bodyBase frame last) := by
  let a := put s 6 (shimBase + (hi ++ 0#12))
  let b := jump a (shimTarget hi lo)
  let last := jump a 0
  have apc : a.pc = 4 := by simp [a, put, pc]
  have first : LinkedTrace [shimText shimBase hi lo] range policy stop 1
      (sync shimBase frame s) (sync shimBase frame a) := by
    refine ctx.auipc ⟨0, by simp [shimText, shimAt]⟩ rfl pc (by decide) ?_ (within s stack)
      (within a stack)
    have value : shimBase + s.pc + (hi ++ 0#12) = shimBase + (hi ++ 0#12) := by rw [pc]; simp
    change Writes s a 6 (shimBase + s.pc + (hi ++ 0#12))
    rw [value]
    exact putWrites _ _ _
  have second : LinkedTrace [shimText shimBase hi lo] range policy stop 1
      (sync shimBase frame a) (sync shimBase frame b) := by
    obtain ⟨fetch, decode⟩ := ctx.fetched a ⟨1, by simp [shimText, shimAt]⟩ apc
    apply ctx.pureOne ⟨1, by simp [shimText, shimAt]⟩ apc _ (within a stack) (within b stack) (by rfl)
    obtain ⟨_, misaRead⟩ := ctx.platform.misaAt a
    obtain ⟨_, configRead⟩ := ctx.platform.mseccfgAt a
    have sum : shimBase + (hi ++ 0#12) + lo.signExtend 32 = bodyBase := by
      rw [BitVec.add_assoc]; exact link.reaches
    have aligned : BitVec.ofBool (shimBase + (hi ++ 0#12) + lo.signExtend 32)[1] = 0#1 := by
      rw [sum]; exact link.aligned
    have destination : shimBase + shimTarget hi lo =
        0xfffffffe#32 &&& (shimBase + (hi ++ 0#12) + lo.signExtend 32) := by
      rw [sum, link.reaches]; exact link.even.symm
    have jm : Jumps a b (shimTarget hi lo) := jumpWrites a _
    exact Step.jalr (imm := lo) (sourceValue := shimBase + (hi ++ 0#12)) (target := shimTarget hi lo)
      fetch decode (syncRead a (index := 6) (by decide)) misaRead
      (ctx.platform.privilegeAt a) configRead aligned destination jm
  have rebase : sync shimBase frame b = sync bodyBase frame last := by
    have samePC : shimBase + RegisterView.pc b = bodyBase + RegisterView.pc last := by
      change shimBase + shimTarget hi lo = bodyBase + 0#32
      rw [BitVec.add_zero, link.reaches]
    unfold sync
    dsimp only
    rw [samePC]
    rfl
  exact ⟨last, rfl, rfl, rfl, rfl, rebase ▸ first.append second⟩

def forwardNext (s : Cursor) (value : Word) : Cursor :=
  let next := put (put (put s 17 value) 14 (s.value 14 + 4)) 16 (s.value 16 + 4)
  jump next (if (s.value 14 + 4).toNat < (s.value 13).toNat then 364 else 384)

def backwardNext (s : Cursor) (value : Word) : Cursor :=
  let next := put (put (put (put s 17 value) 5 (s.value 12 - 4))
    11 (s.value 11 - 4)) 12 (s.value 12 - 4)
  jump next (if (s.value 7).toNat < (s.value 12 - 4).toNat then 328 else 352)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem forwardStep {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 364) (value : Word)
    (rd : policy.read (s.value 16).toNat 4)
    (data : WordAt frame.mem (s.value 16).toNat value)
    (wr : policy.write (s.value 14).toNat 4) :
    LinkedTrace [text base] range policy stop 5 (sync base frame s)
      (sync base (setWord frame (s.value 14).toNat value) (forwardNext s value)) := by
  let a := put s 17 value
  let b := jump a 372
  let c := put b 14 (s.value 14 + 4)
  let d := put c 16 (s.value 16 + 4)
  let updated := setWord frame (s.value 14).toNat value
  have wa : range.spWithin updated := stack
  have apc : a.pc = 368 := by simp [a, put, pc]
  have cpc : c.pc = 376 := rfl
  have dpc : d.pc = 380 := rfl
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame s) (sync base frame a) := by
    exact ctx.lw (state := s) (next := a) ⟨91, by change 91 < body.length; decide⟩ rfl pc
      (syncRead s (index := 16) (by decide)) (by change policy.read (s.value 16 + 0#32).toNat 4; rwa [BitVec.add_zero])
      (by change WordAt frame.mem (s.value 16 + 0#32).toNat value; rwa [BitVec.add_zero])
      (by decide) (putWrites _ _ _)
      (within s stack) (within a stack)
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base updated b) := by
    have store := ctx.sw (range := range) (state := a) (next := b)
      ⟨92, by change 92 < body.length; decide⟩ rfl apc
      (syncRead a (index := 14) (by decide)) (syncRead a (index := 17) (by decide))
    have address : (RegisterView.value a 14 + (0 : BitVec 12).signExtend 32).toNat =
        (s.value 14).toNat := by
      change (s.value 14 + 0#32).toNat = _
      rw [BitVec.add_zero]
    rw [address] at store
    exact store wr (by change Jumps a b (a.pc + 4); rw [apc]; exact jumpWrites _ _)
      (within a stack) (within b wa)
  have updatedCtx := ctx.afterStore value wr
  have third : LinkedTrace [text base] range policy stop 1 (sync base updated b) (sync base updated c) :=
    updatedCtx.addi ⟨93, by change 93 < body.length; decide⟩ rfl rfl
      (syncRead b (index := 14) (by decide)) (by decide) (putWrites _ _ _) (within b wa) (within c wa)
  have fourth : LinkedTrace [text base] range policy stop 1 (sync base updated c) (sync base updated d) :=
    updatedCtx.addi ⟨94, by change 94 < body.length; decide⟩ rfl cpc
      (syncRead c (index := 16) (by decide)) (by decide) (putWrites _ _ _) (within c wa) (within d wa)
  have fifth : LinkedTrace [text base] range policy stop 1 (sync base updated d)
      (sync base updated (forwardNext s value)) := by
    let index : Fin (text base).code.length := ⟨95, by change 95 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := updatedCtx.fetched d index dpc
    apply updatedCtx.pureOne index dpc _ (within d wa) (within _ wa) (by rfl)
    refine updatedCtx.platform.bltu fetch decode (syncRead d (index := 14) (by decide))
      (syncRead d (index := 13) (by decide)) (by change (380#32 + 0xfffffff0).toNat % 4 = 0; decide)
      ⟨?_, fun _ _ => rfl⟩
    change (if (s.value 14 + 4).toNat < (s.value 13).toNat then 364#32 else 384) =
      (if (s.value 14 + 4).toNat < (s.value 13).toNat then 380#32 + 0xfffffff0 else 380#32 + 4)
    rfl
  exact first.append (second.append (third.append (fourth.append fifth)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem backwardStep {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 328) (value : Word)
    (rd : policy.read (s.value 11).toNat 4)
    (data : WordAt frame.mem (s.value 11).toNat value)
    (wr : policy.write (s.value 12 - 4).toNat 4) :
    LinkedTrace [text base] range policy stop 6 (sync base frame s)
      (sync base (setWord frame (s.value 12 - 4).toNat value) (backwardNext s value)) := by
  let a := put s 17 value
  let b := put a 5 (s.value 12 - 4)
  let c := jump b 340
  let d := put c 11 (s.value 11 - 4)
  let e := put d 12 (s.value 12 - 4)
  let updated := setWord frame (s.value 12 - 4).toNat value
  have wa : range.spWithin updated := stack
  have apc : a.pc = 332 := by simp [a, put, pc]
  have bpc : b.pc = 336 := by simp [b, put, apc]
  have dpc : d.pc = 344 := rfl
  have epc : e.pc = 348 := rfl
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame s) (sync base frame a) := by
    exact ctx.lw (state := s) (next := a) ⟨82, by change 82 < body.length; decide⟩ rfl pc
      (syncRead s (index := 11) (by decide)) (by change policy.read (s.value 11 + 0#32).toNat 4; rwa [BitVec.add_zero])
      (by change WordAt frame.mem (s.value 11 + 0#32).toNat value; rwa [BitVec.add_zero])
      (by decide) (putWrites _ _ _)
      (within s stack) (within a stack)
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base frame b) :=
    ctx.addi ⟨83, by change 83 < body.length; decide⟩ rfl apc
      (syncRead a (index := 12) (by decide)) (by decide)
      (by
        change Writes a b 5 (s.value 12 + (-4#32))
        rw [← BitVec.sub_eq_add_neg]
        exact putWrites _ _ _)
      (within a stack) (within b stack)
  have third : LinkedTrace [text base] range policy stop 1 (sync base frame b) (sync base updated c) := by
    have store := ctx.sw (range := range) (state := b) (next := c)
      ⟨84, by change 84 < body.length; decide⟩ rfl bpc
      (syncRead b (index := 12) (by decide)) (syncRead b (index := 17) (by decide))
    have address : (RegisterView.value b 12 + (0xffc : BitVec 12).signExtend 32).toNat =
        (s.value 12 - 4).toNat := by
      change (s.value 12 + 0xfffffffc).toNat = (s.value 12 - 4).toNat
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [address] at store
    exact store wr (by change Jumps b c (b.pc + 4); rw [bpc]; exact jumpWrites _ _)
      (within b stack) (within c wa)
  have updatedCtx := ctx.afterStore value wr
  have fourth : LinkedTrace [text base] range policy stop 1 (sync base updated c) (sync base updated d) :=
    updatedCtx.addi ⟨85, by change 85 < body.length; decide⟩ rfl rfl
      (syncRead c (index := 11) (by decide)) (by decide)
      (by
        change Writes c d 11 (s.value 11 + (-4#32))
        rw [← BitVec.sub_eq_add_neg]
        exact putWrites _ _ _)
      (within c wa) (within d wa)
  have fifth : LinkedTrace [text base] range policy stop 1 (sync base updated d) (sync base updated e) :=
    updatedCtx.addi ⟨86, by change 86 < body.length; decide⟩ rfl dpc
      (syncRead d (index := 5) (by decide)) (by decide)
      (by change Writes d e 12 (s.value 12 - 4 + 0#32); rw [BitVec.add_zero]; exact putWrites _ _ _)
      (within d wa) (within e wa)
  have sixth : LinkedTrace [text base] range policy stop 1 (sync base updated e)
      (sync base updated (backwardNext s value)) := by
    let index : Fin (text base).code.length := ⟨87, by change 87 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := updatedCtx.fetched e index epc
    apply updatedCtx.pureOne index epc _ (within e wa) (within _ wa) (by rfl)
    refine updatedCtx.platform.bltu fetch decode (syncRead e (index := 7) (by decide))
      (syncRead e (index := 5) (by decide)) (by change (348#32 + 0xffffffec).toNat % 4 = 0; decide)
      ⟨?_, fun _ _ => rfl⟩
    change (if (s.value 7).toNat < (s.value 12 - 4).toNat then 328#32 else 352) =
      (if (s.value 7).toNat < (s.value 12 - 4).toNat then 348#32 + 0xffffffec else 348#32 + 4)
    rfl
  exact first.append (second.append (third.append (fourth.append (fifth.append sixth))))

private theorem addFour (p : Word) (fits : p.toNat + 4 < 2 ^ 32) :
    (p + 4#32).toNat = p.toNat + 4 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt fits

private theorem subFour (p : Word) (enough : 4 ≤ p.toNat) :
    (p - 4#32).toNat = p.toNat - 4 := by
  have bounds := p.isLt
  simp only [BitVec.toNat_sub]
  change (2 ^ 32 - 4 + p.toNat) % (2 ^ 32) = p.toNat - 4
  rw [show 2 ^ 32 - 4 + p.toNat = (p.toNat - 4) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem forwardWords {base stop : Word} {policy : AccessPolicy} {range : StackRange}
    (entry : ByteMemory) (src dst count : Nat)
    (srcFits : src + count < 2 ^ 32) (dstFits : dst + count < 2 ^ 32)
    (direction : dst ≤ src ∨ src + count ≤ dst)
    (source : ∀ i, i % 4 = 0 → i + 4 ≤ count → ∃ value, WordAt entry (src + i) value)
    (readable : ∀ i, i % 4 = 0 → i + 4 ≤ count → policy.read (src + i) 4)
    (writable : ∀ i, i % 4 = 0 → i + 4 ≤ count → policy.write (dst + i) 4)
    (i : Nat) (aligned : i % 4 = 0) (left : i < count) (multiple : count % 4 = 0)
    (frame : Machine) (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 364)
    (readPtr : (s.value 16).toNat = src + i) (writePtr : (s.value 14).toNat = dst + i)
    (limit : (s.value 13).toNat = dst + count)
    (progress : Progress entry frame.mem src dst 0 i) :
    ∃ (steps : Nat) (final : Machine) (last : Cursor),
      LinkedTrace [text base] range policy stop steps (sync base frame s) (sync base final last) ∧
      WordContext (text base) policy stop final ∧ final.regs = frame.regs ∧
      last.pc = 384 ∧ last.value 10 = s.value 10 ∧
      last.value 11 = s.value 11 ∧ last.value 12 = s.value 12 ∧
      last.value 13 = s.value 13 ∧ last.value 15 = s.value 15 ∧
      Progress entry final.mem src dst 0 count := by
  have fits : i + 4 ≤ count := by omega
  obtain ⟨value, initialized⟩ := source i aligned fits
  have loaded : WordAt frame.mem (src + i) value := initialized.congr fun byte low high => by
    have same := forwardRead progress direction fits (byte := byte - (src + i)) (by omega)
    rwa [show src + i + (byte - (src + i)) = byte by omega] at same
  have readAt : policy.read (s.value 16).toNat 4 := readPtr.symm ▸ readable i aligned fits
  have writeAt : policy.write (s.value 14).toNat 4 := writePtr.symm ▸ writable i aligned fits
  let updated := setWord frame (s.value 14).toNat value
  let next := forwardNext s value
  have trace := forwardStep ctx stack s pc value readAt (readPtr.symm ▸ loaded) writeAt
  have nextRead : (next.value 16).toNat = src + (i + 4) := by
    change (s.value 16 + 4#32).toNat = _
    rw [addFour _ (by omega), readPtr, Nat.add_assoc]
  have nextWrite : (next.value 14).toNat = dst + (i + 4) := by
    change (s.value 14 + 4#32).toNat = _
    rw [addFour _ (by omega), writePtr, Nat.add_assoc]
  have nextLimit : (next.value 13).toNat = dst + count := limit
  have nextPC : next.pc = if i + 4 < count then 364 else 384 := by
    change (if (s.value 14 + 4#32).toNat < (s.value 13).toNat then 364 else 384) = _
    change (s.value 14 + 4#32).toNat = _ at nextWrite
    rw [nextWrite, limit]
    simp
  have nextProgress : Progress entry updated.mem src dst 0 (i + 4) := by
    change Progress entry (storeWord frame.mem (s.value 14).toNat value) src dst 0 (i + 4)
    rw [writePtr]
    exact forwardWord progress direction fits loaded
  have updatedCtx := ctx.afterStore value writeAt
  by_cases more : i + 4 < count
  · obtain ⟨steps, final, last, tail, finalCtx, regs, lastPC, result, srcReg, countReg, endReg,
      sizeReg, copied⟩ :=
      forwardWords entry src dst count srcFits dstFits direction source readable writable
        (i + 4) (by omega) more multiple updated updatedCtx stack next (by simpa [more] using nextPC)
        nextRead nextWrite nextLimit nextProgress
    exact ⟨5 + steps, final, last, trace.append tail, finalCtx, regs, lastPC, result, srcReg,
      countReg, endReg, sizeReg, copied⟩
  · have done : i + 4 = count := by omega
    exact ⟨5, updated, next, trace, updatedCtx, rfl, by simpa [more] using nextPC,
      rfl, rfl, rfl, rfl, rfl, done ▸ nextProgress⟩
termination_by count - i
decreasing_by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem backwardWords {base stop : Word} {policy : AccessPolicy} {range : StackRange}
    (entry : ByteMemory) (src dst count : Nat)
    (srcFits : src + count < 2 ^ 32) (dstFits : dst + count < 2 ^ 32)
    (direction : src ≤ dst)
    (source : ∀ i, i % 4 = 0 → i + 4 ≤ count → ∃ value, WordAt entry (src + i) value)
    (readable : ∀ i, i % 4 = 0 → i + 4 ≤ count → policy.read (src + i) 4)
    (writable : ∀ i, i % 4 = 0 → i + 4 ≤ count → policy.write (dst + i) 4)
    (i : Nat) (aligned : i % 4 = 0) (left : 0 < i) (fits : i ≤ count)
    (frame : Machine) (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 328)
    (readPtr : (s.value 11).toNat = src + (i - 4)) (writePtr : (s.value 12).toNat = dst + i)
    (limit : (s.value 7).toNat = dst)
    (progress : Progress entry frame.mem src dst i count) :
    ∃ (steps : Nat) (final : Machine) (last : Cursor),
      LinkedTrace [text base] range policy stop steps (sync base frame s) (sync base final last) ∧
      WordContext (text base) policy stop final ∧ final.regs = frame.regs ∧
      last.pc = 352 ∧ last.value 10 = s.value 10 ∧
      last.value 13 = s.value 13 ∧ last.value 14 = s.value 14 ∧
      last.value 15 = s.value 15 ∧ last.value 16 = s.value 16 ∧
      Progress entry final.mem src dst 0 count := by
  have enough : 4 ≤ i := by omega
  have split : i - 4 + 4 = i := by omega
  have fits' : i - 4 + 4 ≤ count := by omega
  obtain ⟨value, initialized⟩ := source (i - 4) (by omega) fits'
  have progress' : Progress entry frame.mem src dst (i - 4 + 4) count := split.symm ▸ progress
  have loaded : WordAt frame.mem (src + (i - 4)) value := initialized.congr fun byte low high => by
    have same := backwardRead progress' direction (byte := byte - (src + (i - 4))) (by omega)
    rwa [show src + (i - 4) + (byte - (src + (i - 4))) = byte by omega] at same
  have readAt : policy.read (s.value 11).toNat 4 := readPtr.symm ▸ readable _ (by omega) fits'
  have writeNat : (s.value 12 - 4#32).toNat = dst + (i - 4) := by
    rw [subFour _ (by omega), writePtr]
    omega
  have writeAt : policy.write (s.value 12 - 4#32).toNat 4 :=
    writeNat.symm ▸ writable _ (by omega) fits'
  let updated := setWord frame (s.value 12 - 4#32).toNat value
  let next := backwardNext s value
  have trace := backwardStep ctx stack s pc value readAt (readPtr.symm ▸ loaded) writeAt
  have nextPC : next.pc = if 0 < i - 4 then 328 else 352 := by
    change (if (s.value 7).toNat < (s.value 12 - 4#32).toNat then 328 else 352) = _
    rw [writeNat, limit]
    simp
  have nextProgress : Progress entry updated.mem src dst (i - 4) count := by
    change Progress entry (storeWord frame.mem (s.value 12 - 4#32).toNat value) src dst (i - 4) count
    rw [writeNat]
    exact backwardWord progress' direction fits' loaded
  have updatedCtx := ctx.afterStore value writeAt
  by_cases more : 0 < i - 4
  · have nextRead : (next.value 11).toNat = src + (i - 4 - 4) := by
      change (s.value 11 - 4#32).toNat = _
      rw [subFour _ (by omega), readPtr]
      omega
    obtain ⟨steps, final, last, tail, finalCtx, regs, lastPC, result, endDst, endSrc,
      sizeReg, negSize, copied⟩ :=
      backwardWords entry src dst count srcFits dstFits direction source readable writable
        (i - 4) (by omega) more (by omega) updated updatedCtx stack next (by simpa [more] using nextPC)
        nextRead writeNat limit nextProgress
    exact ⟨6 + steps, final, last, trace.append tail, finalCtx, regs, lastPC, result,
      endDst, endSrc, sizeReg, negSize, copied⟩
  · have done : i - 4 = 0 := by omega
    exact ⟨6, updated, next, trace, updatedCtx, rfl, by simpa [more] using nextPC,
      rfl, rfl, rfl, rfl, rfl, done ▸ nextProgress⟩
termination_by i
decreasing_by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem zeroToEpilogue {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 8) (length : s.value 12 = 0) :
    ∃ (last : Cursor),
      last.pc = 972 ∧ last.value 10 = s.value 10 ∧
      LinkedTrace [text base] range policy stop 8 (sync base frame s) (sync base frame last) := by
  let a := put s 13 (s.value 10 - s.value 11)
  let b := jump a 148
  let c := put b 13 16
  let d := jump c 296
  let e := put d 13 (s.value 10)
  let f := put e 14 (s.value 10)
  let g := jump f 308
  let last := jump g 972
  have apc : a.pc = 12 := by simp [a, put, pc]
  have w := fun snapshot => within (base := base) snapshot stack
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame s) (sync base frame a) := by
    let index : Fin (text base).code.length := ⟨2, by change 2 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched s index pc
    apply ctx.pureOne index pc _ (w _) (w _) (by rfl)
    exact Step.sub fetch decode (syncRead s (index := 10) (by decide))
      (syncRead s (index := 11) (by decide)) (by decide) (putWrites _ _ _)
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base frame b) := by
    let index : Fin (text base).code.length := ⟨3, by change 3 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched a index apc
    apply ctx.pureOne index apc _ (w _) (w _) (by rfl)
    refine ctx.platform.bgeu fetch decode (syncRead a (index := 13) (by decide))
      (syncRead a (index := 12) (by decide))
      (by change (a.pc + 136#32).toNat % 4 = 0; rw [apc]; decide) ⟨?_, fun _ _ => rfl⟩
    change 148#32 = if (s.value 12).toNat ≤ (a.value 13).toNat then a.pc + 136#32 else a.pc + 4#32
    rw [length]
    change 148#32 = if 0 ≤ (a.value 13).toNat then a.pc + 136#32 else a.pc + 4#32
    rw [if_pos (Nat.zero_le _), apc]
    rfl
  have zeroRead : read_xreg 0 (sync base frame b) = .ok 0 (sync base frame b) := rfl
  have third : LinkedTrace [text base] range policy stop 1 (sync base frame b) (sync base frame c) :=
    ctx.addi ⟨37, by change 37 < body.length; decide⟩ rfl rfl
      zeroRead (by decide) (putWrites _ _ _) (w _) (w _)
  have fourth : LinkedTrace [text base] range policy stop 1 (sync base frame c) (sync base frame d) := by
    let index : Fin (text base).code.length := ⟨38, by change 38 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched c index rfl
    apply ctx.pureOne index rfl _ (w _) (w _) (by rfl)
    refine ctx.platform.bltu fetch decode (syncRead c (index := 12) (by decide))
      (syncRead c (index := 13) (by decide)) (by change (152#32 + 144#32).toNat % 4 = 0; decide)
      ⟨?_, fun _ _ => rfl⟩
    change 296#32 = if (s.value 12).toNat < 16 then 152#32 + 144#32 else 152#32 + 4#32
    rw [length]
    rfl
  have fifth : LinkedTrace [text base] range policy stop 1 (sync base frame d) (sync base frame e) :=
    ctx.addi ⟨74, by change 74 < body.length; decide⟩ rfl rfl
      (syncRead d (index := 10) (by decide)) (by decide)
      (by change Writes d e 13 (s.value 10 + 0#32); rw [BitVec.add_zero]; exact putWrites _ _ _) (w _) (w _)
  have sixth : LinkedTrace [text base] range policy stop 1 (sync base frame e) (sync base frame f) := by
    let index : Fin (text base).code.length := ⟨75, by change 75 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched e index rfl
    apply ctx.pureOne index rfl _ (w _) (w _) (by rfl)
    refine Step.add fetch decode (syncRead e (index := 10) (by decide))
      (syncRead e (index := 12) (by decide)) (by decide) ?_
    change Writes e f 14 (s.value 10 + s.value 12)
    rw [length]
    change Writes e f 14 (s.value 10 + 0#32)
    rw [BitVec.add_zero]
    exact putWrites _ _ _
  have seventh : LinkedTrace [text base] range policy stop 1 (sync base frame f) (sync base frame g) := by
    let index : Fin (text base).code.length := ⟨76, by change 76 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := ctx.fetched f index rfl
    apply ctx.pureOne index rfl _ (w _) (w _) (by rfl)
    refine ctx.platform.bltu fetch decode (syncRead f (index := 10) (by decide))
      (syncRead f (index := 14) (by decide)) (by change (304#32 + 644#32).toNat % 4 = 0; decide)
      ⟨?_, fun _ _ => rfl⟩
    change 308#32 = if (s.value 10).toNat < (s.value 10).toNat then 304#32 + 644#32 else 304#32 + 4#32
    rw [if_neg (Nat.lt_irrefl _)]
    rfl
  have eighth : LinkedTrace [text base] range policy stop 1 (sync base frame g) (sync base frame last) :=
    ctx.jump ⟨77, by change 77 < body.length; decide⟩ rfl rfl
      (by change (308#32 + 664#32).toNat % 4 = 0; decide) (jumpWrites _ _) (w _) (w _)
  exact ⟨last, rfl, rfl, first.append (second.append (third.append (fourth.append
    (fifth.append (sixth.append (seventh.append eighth))))))⟩

def forwardByteNext (s : Cursor) (byte : BitVec 8) : Cursor :=
  let next := put (put (put (put s 14 (byte.setWidth 32)) 12 (s.value 12 - 1))
    13 (s.value 13 + 1)) 11 (s.value 11 + 1)
  jump next (if s.value 12 - 1 = 0 then 972 else 948)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem forwardByteStep {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 948) (byte : BitVec 8)
    (rd : policy.read (s.value 11).toNat 1) (rp : BytePermission frame (s.value 11) false)
    (data : frame.mem[(s.value 11).toNat]? = some byte)
    (wr : policy.write (s.value 13).toNat 1) (wp : BytePermission frame (s.value 13) true)
    (outside : (s.value 13).toNat < base.toNat ∨ base.toNat + 4 * body.length ≤ (s.value 13).toNat) :
    LinkedTrace [text base] range policy stop 6 (sync base frame s)
      (sync base (setByte frame (s.value 13).toNat byte) (forwardByteNext s byte)) := by
  let a := put s 14 (byte.setWidth 32)
  let b := put a 12 (s.value 12 - 1)
  let c := jump b 960
  let d := put c 13 (s.value 13 + 1)
  let e := put d 11 (s.value 11 + 1)
  let updated := setByte frame (s.value 13).toNat byte
  have wa : range.spWithin updated := stack
  have apc : a.pc = 952 := by simp [a, put, pc]
  have bpc : b.pc = 956 := by simp [b, put, apc]
  have dpc : d.pc = 964 := rfl
  have epc : e.pc = 968 := rfl
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame s) (sync base frame a) := by
    have load := ctx.lbu (range := range) (state := s) (next := a) (value := byte)
      ⟨237, by change 237 < body.length; decide⟩ rfl pc
      (syncRead s (index := 11) (by decide))
    rw [show RegisterView.value s 11 + (0 : BitVec 12).signExtend 32 = s.value 11 from BitVec.add_zero _] at load
    exact load rd rp data (by decide) (putWrites _ _ _) (within s stack) (within a stack)
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base frame b) :=
    ctx.addi ⟨238, by change 238 < body.length; decide⟩ rfl apc
      (syncRead a (index := 12) (by decide)) (by decide)
      (by change Writes a b 12 (s.value 12 + (-1#32)); rw [← BitVec.sub_eq_add_neg]; exact putWrites _ _ _)
      (within a stack) (within b stack)
  have third : LinkedTrace [text base] range policy stop 1 (sync base frame b) (sync base updated c) := by
    have store := ctx.sb (range := range) (state := b) (next := c)
      ⟨239, by change 239 < body.length; decide⟩ rfl bpc
      (syncRead b (index := 13) (by decide)) (syncRead b (index := 14) (by decide))
    rw [show RegisterView.value b 13 + (0 : BitVec 12).signExtend 32 = s.value 13 from BitVec.add_zero _] at store
    have value : (RegisterView.value b 14).setWidth 8 = byte := by
      change (byte.setWidth 32).setWidth 8 = byte
      exact BitVec.eq_of_toNat_eq (by simp)
    rw [value] at store
    exact store wr wp (by change Jumps b c (b.pc + 4); rw [bpc]; exact jumpWrites _ _)
      (within b stack) (within c wa)
  have updatedCtx := ctx.afterByteStore (s.value 13).toNat byte outside
  have fourth : LinkedTrace [text base] range policy stop 1 (sync base updated c) (sync base updated d) :=
    updatedCtx.addi ⟨240, by change 240 < body.length; decide⟩ rfl rfl
      (syncRead c (index := 13) (by decide)) (by decide) (putWrites _ _ _) (within c wa) (within d wa)
  have fifth : LinkedTrace [text base] range policy stop 1 (sync base updated d) (sync base updated e) :=
    updatedCtx.addi ⟨241, by change 241 < body.length; decide⟩ rfl dpc
      (syncRead d (index := 11) (by decide)) (by decide) (putWrites _ _ _) (within d wa) (within e wa)
  have sixth : LinkedTrace [text base] range policy stop 1 (sync base updated e)
      (sync base updated (forwardByteNext s byte)) := by
    let index : Fin (text base).code.length := ⟨242, by change 242 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := updatedCtx.fetched e index epc
    apply updatedCtx.pureOne index epc _ (within e wa) (within _ wa) (by rfl)
    have zeroRead : read_xreg 0 (sync base updated e) = .ok 0 (sync base updated e) := rfl
    have branched : Jumps e (forwardByteNext s byte)
        (if (e.value 12) = 0 then e.pc + 4#32 else e.pc + (0x1fec : BitVec 13).signExtend 32) :=
      ⟨by
        change (if s.value 12 - 1 = 0 then 972#32 else 948) =
          (if s.value 12 - 1 = 0 then 968#32 + 4 else 968#32 + 0xffffffec)
        rfl, fun _ _ => rfl⟩
    exact updatedCtx.platform.bne fetch decode (syncRead e (index := 12) (by decide))
      zeroRead (by change (968#32 + 0xffffffec).toNat % 4 = 0; decide) branched
  exact first.append (second.append (third.append (fourth.append (fifth.append sixth))))

def backwardByteNext (s : Cursor) (byte : BitVec 8) : Cursor :=
  let cursor := s.value 17 - 1
  let next := put (put (put (put s 12 (byte.setWidth 32)) 13 cursor)
    14 (s.value 14 - 1)) 17 cursor
  jump next (if (s.value 11).toNat < cursor.toNat then 816 else 840)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem backwardByteStep {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 816) (byte : BitVec 8)
    (rd : policy.read (s.value 14).toNat 1) (rp : BytePermission frame (s.value 14) false)
    (data : frame.mem[(s.value 14).toNat]? = some byte)
    (wr : policy.write (s.value 17 - 1).toNat 1) (wp : BytePermission frame (s.value 17 - 1) true)
    (outside : (s.value 17 - 1).toNat < base.toNat ∨
      base.toNat + 4 * body.length ≤ (s.value 17 - 1).toNat) :
    LinkedTrace [text base] range policy stop 6 (sync base frame s)
      (sync base (setByte frame (s.value 17 - 1).toNat byte) (backwardByteNext s byte)) := by
  let cursor := s.value 17 - 1
  let a := put s 12 (byte.setWidth 32)
  let b := put a 13 cursor
  let c := jump b 828
  let d := put c 14 (s.value 14 - 1)
  let e := put d 17 cursor
  let updated := setByte frame cursor.toNat byte
  have wa : range.spWithin updated := stack
  have apc : a.pc = 820 := by simp [a, put, pc]
  have bpc : b.pc = 824 := by simp [b, put, apc]
  have dpc : d.pc = 832 := rfl
  have epc : e.pc = 836 := rfl
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame s) (sync base frame a) := by
    have load := ctx.lbu (range := range) (state := s) (next := a) (value := byte)
      ⟨204, by change 204 < body.length; decide⟩ rfl pc
      (syncRead s (index := 14) (by decide))
    rw [show RegisterView.value s 14 + (0 : BitVec 12).signExtend 32 = s.value 14 from BitVec.add_zero _] at load
    exact load rd rp data (by decide) (putWrites _ _ _) (within s stack) (within a stack)
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base frame b) :=
    ctx.addi ⟨205, by change 205 < body.length; decide⟩ rfl apc
      (syncRead a (index := 17) (by decide)) (by decide)
      (by change Writes a b 13 (s.value 17 + (-1#32)); rw [← BitVec.sub_eq_add_neg]; exact putWrites _ _ _)
      (within a stack) (within b stack)
  have third : LinkedTrace [text base] range policy stop 1 (sync base frame b) (sync base updated c) := by
    have store := ctx.sb (range := range) (state := b) (next := c)
      ⟨206, by change 206 < body.length; decide⟩ rfl bpc
      (syncRead b (index := 17) (by decide)) (syncRead b (index := 12) (by decide))
    have address : RegisterView.value b 17 + (0xfff : BitVec 12).signExtend 32 = cursor := by
      change s.value 17 + (-1#32) = s.value 17 - 1
      rw [BitVec.sub_eq_add_neg]
      rfl
    rw [address] at store
    have value : (RegisterView.value b 12).setWidth 8 = byte := by
      change (byte.setWidth 32).setWidth 8 = byte
      exact BitVec.eq_of_toNat_eq (by simp)
    rw [value] at store
    exact store wr wp (by change Jumps b c (b.pc + 4); rw [bpc]; exact jumpWrites _ _)
      (within b stack) (within c wa)
  have updatedCtx := ctx.afterByteStore cursor.toNat byte outside
  have fourth : LinkedTrace [text base] range policy stop 1 (sync base updated c) (sync base updated d) :=
    updatedCtx.addi ⟨207, by change 207 < body.length; decide⟩ rfl rfl
      (syncRead c (index := 14) (by decide)) (by decide)
      (by change Writes c d 14 (s.value 14 + (-1#32)); rw [← BitVec.sub_eq_add_neg]; exact putWrites _ _ _)
      (within c wa) (within d wa)
  have fifth : LinkedTrace [text base] range policy stop 1 (sync base updated d) (sync base updated e) :=
    updatedCtx.addi ⟨208, by change 208 < body.length; decide⟩ rfl dpc
      (syncRead d (index := 13) (by decide)) (by decide)
      (by change Writes d e 17 (cursor + 0#32); rw [BitVec.add_zero]; exact putWrites _ _ _)
      (within d wa) (within e wa)
  have sixth : LinkedTrace [text base] range policy stop 1 (sync base updated e)
      (sync base updated (backwardByteNext s byte)) := by
    let index : Fin (text base).code.length := ⟨209, by change 209 < body.length; decide⟩
    obtain ⟨fetch, decode⟩ := updatedCtx.fetched e index epc
    apply updatedCtx.pureOne index epc _ (within e wa) (within _ wa) (by rfl)
    have branched : Jumps e (backwardByteNext s byte)
        (if (s.value 11).toNat < cursor.toNat then e.pc + (0x1fec : BitVec 13).signExtend 32 else e.pc + 4#32) :=
      ⟨by
        change (if (s.value 11).toNat < cursor.toNat then 816#32 else 840) =
          (if (s.value 11).toNat < cursor.toNat then 836#32 + 0xffffffec else 836#32 + 4)
        rfl, fun _ _ => rfl⟩
    exact updatedCtx.platform.bltu fetch decode (syncRead e (index := 11) (by decide))
      (syncRead e (index := 13) (by decide)) (by change (836#32 + 0xffffffec).toNat % 4 = 0; decide) branched
  exact first.append (second.append (third.append (fourth.append (fifth.append sixth))))

private theorem addOne (p : Word) (fits : p.toNat + 1 < 2 ^ 32) :
    (p + 1#32).toNat = p.toNat + 1 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt fits

private theorem subOne (p : Word) (nonzero : 0 < p.toNat) :
    (p - 1#32).toNat = p.toNat - 1 := by
  have bounds := p.isLt
  simp only [BitVec.toNat_sub]
  change (2 ^ 32 - 1 + p.toNat) % (2 ^ 32) = p.toNat - 1
  rw [show 2 ^ 32 - 1 + p.toNat = (p.toNat - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Access hypotheses for the short paths. Permission proofs depend on the
original registers, which the byte stores preserve. -/
structure ByteAccess (base : Word) (policy : AccessPolicy) (origin : Machine)
    (src dst count : Nat) : Prop where
  read : ∀ i < count, policy.read (src + i) 1
  write : ∀ i < count, policy.write (dst + i) 1
  readable : ∀ pointer : Word, src ≤ pointer.toNat → pointer.toNat < src + count →
    BytePermission origin pointer false
  writable : ∀ pointer : Word, dst ≤ pointer.toNat → pointer.toNat < dst + count →
    BytePermission origin pointer true
  outside : ∀ i < count, dst + i < base.toNat ∨ base.toNat + 4 * body.length ≤ dst + i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem forwardBytes {base stop : Word} {policy : AccessPolicy} {range : StackRange}
    (origin : Machine) (src dst count : Nat)
    (srcFits : src + count < 2 ^ 32) (dstFits : dst + count < 2 ^ 32)
    (direction : dst ≤ src ∨ src + count ≤ dst)
    (source : ∀ i < count, ∃ value, origin.mem[src + i]? = some value)
    (access : ByteAccess base policy origin src dst count)
    (i : Nat) (left : i < count)
    (frame : Machine) (regs : frame.regs = origin.regs)
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 948)
    (readPtr : (s.value 11).toNat = src + i) (writePtr : (s.value 13).toNat = dst + i)
    (remaining : (s.value 12).toNat = count - i)
    (progress : Progress origin.mem frame.mem src dst 0 i) :
    ∃ (steps : Nat) (final : Machine) (last : Cursor),
      LinkedTrace [text base] range policy stop steps (sync base frame s) (sync base final last) ∧
      WordContext (text base) policy stop final ∧ final.regs = frame.regs ∧
      last.pc = 972 ∧ last.value 10 = s.value 10 ∧ Progress origin.mem final.mem src dst 0 count := by
  obtain ⟨byte, value⟩ := source i left
  have old := forwardRead progress direction (show i + 1 ≤ count by omega) (byte := 0) (by decide)
  have loaded : frame.mem[src + i]? = some byte := by
    rw [Nat.add_zero] at old
    exact old.trans value
  let updated := setByte frame (s.value 13).toNat byte
  let next := forwardByteNext s byte
  have rp : BytePermission frame (s.value 11) false := by
    change BytePermission {origin with regs := frame.regs} (s.value 11) false
    rw [regs]
    exact access.readable _ (by omega) (by omega)
  have wp : BytePermission frame (s.value 13) true := by
    change BytePermission {origin with regs := frame.regs} (s.value 13) true
    rw [regs]
    exact access.writable _ (by omega) (by omega)
  have outside := writePtr.symm ▸ access.outside i left
  have trace := forwardByteStep ctx stack s pc byte (readPtr.symm ▸ access.read i left)
    rp (readPtr.symm ▸ loaded) (writePtr.symm ▸ access.write i left) wp outside
  have nextRead : (next.value 11).toNat = src + (i + 1) := by
    change (s.value 11 + 1#32).toNat = _
    rw [addOne _ (by omega), readPtr, Nat.add_assoc]
  have nextWrite : (next.value 13).toNat = dst + (i + 1) := by
    change (s.value 13 + 1#32).toNat = _
    rw [addOne _ (by omega), writePtr, Nat.add_assoc]
  have nextRemaining : (s.value 12 - 1#32).toNat = count - (i + 1) := by
    rw [subOne _ (by omega), remaining]
    omega
  have nextPC : next.pc = if i + 1 < count then 948 else 972 := by
    have exhausted : s.value 12 - 1#32 = 0#32 ↔ ¬ i + 1 < count := by
      constructor
      · intro h
        have zero := congrArg BitVec.toNat h
        change (s.value 12 - 1#32).toNat = 0 at zero
        omega
      · intro h
        apply BitVec.eq_of_toNat_eq
        change (s.value 12 - 1#32).toNat = 0
        omega
    change (if s.value 12 - 1#32 = 0#32 then 972 else 948) = _
    by_cases h : i + 1 < count <;> simp [exhausted, h]
  have nextProgress : Progress origin.mem updated.mem src dst 0 (i + 1) := by
    change Progress origin.mem (storeByte frame.mem (s.value 13).toNat byte) src dst 0 (i + 1)
    rw [writePtr]
    exact forwardByte progress direction left loaded
  have updatedCtx := ctx.afterByteStore (s.value 13).toNat byte outside
  by_cases more : i + 1 < count
  · obtain ⟨steps, final, last, tail, finalCtx, regEq, lastPC, result, copied⟩ :=
      forwardBytes origin src dst count srcFits dstFits direction source access
        (i + 1) more updated regs updatedCtx stack next (by simpa [more] using nextPC)
        nextRead nextWrite nextRemaining nextProgress
    exact ⟨6 + steps, final, last, trace.append tail, finalCtx, regEq, lastPC, result, copied⟩
  · have done : i + 1 = count := by omega
    exact ⟨6, updated, next, trace, updatedCtx, rfl, by simpa [more] using nextPC, rfl, done ▸ nextProgress⟩
termination_by count - i
decreasing_by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem backwardBytes {base stop : Word} {policy : AccessPolicy} {range : StackRange}
    (origin : Machine) (src dst count : Nat) (direction : src ≤ dst)
    (source : ∀ i < count, ∃ value, origin.mem[src + i]? = some value)
    (access : ByteAccess base policy origin src dst count)
    (i : Nat) (left : 0 < i) (fits : i ≤ count)
    (frame : Machine) (regs : frame.regs = origin.regs)
    (ctx : WordContext (text base) policy stop frame) (stack : range.spWithin frame)
    (s : Cursor) (pc : s.pc = 816)
    (readPtr : (s.value 14).toNat = src + (i - 1)) (writePtr : (s.value 17).toNat = dst + i)
    (limit : (s.value 11).toNat = dst)
    (progress : Progress origin.mem frame.mem src dst i count) :
    ∃ (steps : Nat) (final : Machine) (last : Cursor),
      LinkedTrace [text base] range policy stop steps (sync base frame s) (sync base final last) ∧
      WordContext (text base) policy stop final ∧ final.regs = frame.regs ∧
      last.pc = 840 ∧ last.value 10 = s.value 10 ∧ Progress origin.mem final.mem src dst 0 count := by
  have offset : i - 1 < count := by omega
  obtain ⟨byte, value⟩ := source (i - 1) offset
  have progress' : Progress origin.mem frame.mem src dst (i - 1 + 1) count := by
    rwa [show i - 1 + 1 = i by omega]
  have old := backwardRead progress' direction (byte := 0) (by decide)
  have loaded : frame.mem[src + (i - 1)]? = some byte := by
    rw [Nat.add_zero] at old
    exact old.trans value
  let cursor := s.value 17 - 1#32
  have writeNat : cursor.toNat = dst + (i - 1) := by
    change (s.value 17 - 1#32).toNat = _
    rw [subOne _ (by omega), writePtr]
    omega
  let updated := setByte frame cursor.toNat byte
  let next := backwardByteNext s byte
  have rp : BytePermission frame (s.value 14) false := by
    change BytePermission {origin with regs := frame.regs} (s.value 14) false
    rw [regs]
    exact access.readable _ (by omega) (by omega)
  have wp : BytePermission frame cursor true := by
    change BytePermission {origin with regs := frame.regs} cursor true
    rw [regs]
    exact access.writable _ (by omega) (by omega)
  have outside := writeNat.symm ▸ access.outside (i - 1) offset
  have trace := backwardByteStep ctx stack s pc byte (readPtr.symm ▸ access.read (i - 1) offset)
    rp (readPtr.symm ▸ loaded) (writeNat.symm ▸ access.write (i - 1) offset) wp outside
  have nextPC : next.pc = if 0 < i - 1 then 816 else 840 := by
    change (if (s.value 11).toNat < cursor.toNat then 816 else 840) = _
    rw [limit, writeNat]
    simp
  have nextProgress : Progress origin.mem updated.mem src dst (i - 1) count := by
    change Progress origin.mem (storeByte frame.mem cursor.toNat byte) src dst (i - 1) count
    rw [writeNat]
    exact backwardByte progress' direction (by omega) loaded
  have updatedCtx := ctx.afterByteStore cursor.toNat byte outside
  by_cases more : 0 < i - 1
  · have nextRead : (next.value 14).toNat = src + (i - 1 - 1) := by
      change (s.value 14 - 1#32).toNat = _
      rw [subOne _ (by omega), readPtr]
      omega
    obtain ⟨steps, final, last, tail, finalCtx, regEq, lastPC, result, copied⟩ :=
      backwardBytes origin src dst count direction source access (i - 1) more (by omega)
        updated regs updatedCtx stack next (by simpa [more] using nextPC)
        nextRead writeNat limit nextProgress
    exact ⟨6 + steps, final, last, trace.append tail, finalCtx, regEq, lastPC, result, copied⟩
  · have done : i - 1 = 0 := by omega
    exact ⟨6, updated, next, trace, updatedCtx, rfl, by simpa [more] using nextPC, rfl, done ▸ nextProgress⟩
termination_by i
decreasing_by omega

end Riscfree.Helpers.Memmove
