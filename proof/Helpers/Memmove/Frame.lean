import Helpers.Memmove.Context

-- Ported from the archived maintainer fixture
-- `starter-experiments/bounded-vec/solved/proof/Riscfree/RV32/Memmove/Frame.lean` (Chat A, starter 0.1.9).

namespace Riscfree.Helpers.Memmove

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32

structure CallCursor where
  cursor : Cursor
  sp : Word
  saved : Word

instance : RegisterView CallCursor where
  tracked := tracked Cursor ++ [2, 8]
  pc := fun s => s.cursor.pc
  value := fun s r => if r = 2 then s.sp else if r = 8 then s.saved else s.cursor.value r
  distinct := by decide
  nonzero := by decide

private theorem inRange {base : Word} {frame : Machine} {range : StackRange}
    (s : CallCursor) (low : range.low ≤ s.sp.toNat) (high : s.sp.toNat ≤ range.high) :
    range.spWithin (sync base frame s) :=
  ⟨s.sp, readXReg_succ (reg := 2) |>.mp (syncRead s (index := 2) (by decide)), low, high⟩

theorem syncCallCursor (base : Word) (frame : Machine) (s : CallCursor) :
    sync base frame s = sync base (callerFrame frame s.sp s.saved) s.cursor := by
  cases s
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem prologue {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame)
    (s : Cursor) (pc : s.pc = 0) (sp saved : Word)
    (low : range.low ≤ (sp - 32#32).toNat)
    (high : (sp - 32#32).toNat ≤ range.high)
    (entryLow : range.low ≤ sp.toNat) (entryHigh : sp.toNat ≤ range.high)
    (allowed : policy.write (sp - 32#32 + 28#32).toNat 4) :
    let area := (sp - 32#32 + 28#32).toNat
    let updated := setWord frame area saved
    LinkedTrace [text base] range policy stop 2
      (sync base frame (⟨s, sp, saved⟩ : CallCursor))
      (sync base (callerFrame updated (sp - 32#32) saved) (jump s 8)) := by
  let a : CallCursor := ⟨s, sp, saved⟩
  let b : CallCursor := ⟨jump s 4, sp - 32#32, saved⟩
  let c : CallCursor := ⟨jump s 8, sp - 32#32, saved⟩
  let updated := setWord frame (sp - 32#32 + 28#32).toNat saved
  have adjust : Writes a b 2 (sp + (-32#32)) := by
    constructor
    · change (4 : Word) = s.pc + 4#32
      rw [pc]
      rfl
    · intro r _
      change (if r = 2 then sp - 32#32 else if r = 8 then saved else s.value r) =
        (if r = 2 then sp + (-32#32) else if r = 2 then sp else if r = 8 then saved else s.value r)
      by_cases atSP : r = 2 <;> simp [atSP, BitVec.sub_eq_add_neg]
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base frame b) :=
    ctx.addi (state := a) (next := b) (value := sp) (imm := 0xfe0)
      (src := .Regidx 2) (dst := .Regidx 2) ⟨0, by change 0 < body.length; decide⟩ rfl pc
      (syncRead a (index := 2) (by decide)) (by decide) adjust
      (inRange a entryLow entryHigh) (inRange b low high)
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame b) (sync base updated c) :=
    ctx.sw (state := b) (next := c) (pointer := sp - 32#32) (value := saved) (imm := 28)
      (address := .Regidx 2) (src := .Regidx 8) ⟨1, by change 1 < body.length; decide⟩ rfl rfl
      (syncRead b (index := 2) (by decide)) (syncRead b (index := 8) (by decide)) allowed
      ⟨rfl, fun _ _ => rfl⟩ (inRange b low high) (inRange c low high)
  have all := first.append second
  rw [syncCallCursor base updated c] at all
  exact all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem epilogue {base stop : Word} {frame : Machine} {policy : AccessPolicy} {range : StackRange}
    (ctx : WordContext (text base) policy stop frame)
    (s : Cursor) (pc : s.pc = 972) (sp oldSaved saved : Word)
    (low : range.low ≤ sp.toNat) (high : sp.toNat ≤ range.high)
    (endLow : range.low ≤ (sp + 32#32).toNat) (endHigh : (sp + 32#32).toNat ≤ range.high)
    (allowed : policy.read (sp + 28#32).toNat 4)
    (data : WordAt frame.mem (sp + 28#32).toNat saved) :
    LinkedTrace [text base] range policy stop 3
      (sync base (callerFrame frame sp oldSaved) s)
      (sync base (callerFrame frame (sp + 32#32) saved) (jump s (stop - base))) := by
  let a : CallCursor := ⟨s, sp, oldSaved⟩
  let b : CallCursor := ⟨jump s 976, sp, saved⟩
  let c : CallCursor := ⟨jump s 980, sp + 32#32, saved⟩
  let d : CallCursor := ⟨jump s (stop - base), sp + 32#32, saved⟩
  have restore : Writes a b 8 saved := by
    constructor
    · change (976 : Word) = s.pc + 4#32
      rw [pc]
      rfl
    · intro r _
      change (if r = 2 then sp else if r = 8 then saved else s.value r) =
        (if r = 8 then saved else if r = 2 then sp else if r = 8 then oldSaved else s.value r)
      by_cases atSaved : r = 8 <;> simp [atSaved]
  have first : LinkedTrace [text base] range policy stop 1 (sync base frame a) (sync base frame b) :=
    ctx.lw (state := a) (next := b) (pointer := sp) (value := saved) (imm := 28)
      (src := .Regidx 2) (dst := .Regidx 8) ⟨243, by change 243 < body.length; decide⟩ rfl pc
      (syncRead a (index := 2) (by decide)) allowed data (by decide) restore
      (inRange a low high) (inRange b low high)
  have adjust : Writes b c 2 (sp + 32#32) := by
    constructor
    · rfl
    · intro r _
      change (if r = 2 then sp + 32#32 else if r = 8 then saved else s.value r) =
        (if r = 2 then sp + 32#32 else if r = 2 then sp else if r = 8 then saved else s.value r)
      by_cases atSP : r = 2 <;> simp [atSP]
  have second : LinkedTrace [text base] range policy stop 1 (sync base frame b) (sync base frame c) :=
    ctx.addi (state := b) (next := c) (value := sp) (imm := 32)
      (src := .Regidx 2) (dst := .Regidx 2) ⟨244, by change 244 < body.length; decide⟩ rfl rfl
      (syncRead b (index := 2) (by decide)) (by decide) adjust
      (inRange b low high) (inRange c endLow endHigh)
  have third : LinkedTrace [text base] range policy stop 1 (sync base frame c) (sync base frame d) :=
    ctx.ret (state := c) (next := d) ⟨245, by change 245 < body.length; decide⟩ rfl rfl (by decide)
      ⟨rfl, fun _ _ => rfl⟩ (inRange c endLow endHigh) (inRange d endLow endHigh)
  rw [← syncCallCursor base frame a, ← syncCallCursor base frame d]
  exact first.append (second.append third)

end Riscfree.Helpers.Memmove
