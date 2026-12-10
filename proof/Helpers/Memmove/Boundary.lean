import Helpers.Memmove.Code
import Memory.Move
import Riscfree.RV32.Concrete

/-!
# Why a memmove certificate needs `count = 0 ∨ dst + count < 2^32`

A concrete Sail run of the pinned body with `dst + count = 2^32`. The
destination ends exactly at the top of the address space, so the body's
end pointer `dst + count` wraps to 0. On this forward, short path the loop
guard `bltu a0, a4` compares `dst` with 0 and never copies: the body
returns `dst` with the destination unchanged. Its effect is therefore not
`Mem.move`, and no certificate can drop the no-wrap premise for the
destination. Every copy loop of the body is guarded by the destination's
end pointer in the same way (forward short `0x130`, forward word `0x164`,
tail `0x3b0`, backward `0x328`); this run exercises the first.

The run starts at the body's own entry, without the trampoline, which only
tail-calls it.
-/

namespace Riscfree.Helpers.Memmove.Boundary

open LeanRV32D LeanRV32D.Functions RV32IM Riscfree.RV32 Riscfree.RV32.Concrete

/-- The body alone, entered at `0x1000`. -/
def image : ExecutableImage := ⟨0x1000, ⟨body, []⟩, none, [], []⟩

theorem programDecodes : ProgramDecodes image.program :=
  ⟨bodyDecodes, fun _ member => by simp [image] at member⟩

/-- The destination's last byte is `2^32 - 1`. -/
def dst : BitVec 32 := 0xfffffff8
def src : BitVec 32 := 0x3000
def count : BitVec 32 := 8

/-- Distinct source and destination contents, so a copy would be visible. -/
def initial : Initial where
  image := image
  registers := [(10, dst), (11, src), (12, count)]
  memory := MemoryBlock.words 0x3000 [0x44332211, 0x88776655] ++
    MemoryBlock.words 0xfffffff8 [0, 0]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
/-- The body returns to the caller after 13 instructions, with `a0 = dst`
and every destination byte still zero. -/
theorem execution : ∃ final,
    Prefix Witness.returnTo 13 initial.machine final ∧
      final.regs.get? Register.PC = some Witness.returnTo ∧
      final.regs.get? Register.x10 = some dst ∧
      ∀ offset < 8, final.mem[dst.toNat + offset]? = some 0 := by
  refine' ⟨_, _, _⟩
  rotate_left
  · concrete_run 13 using initial, programDecodes
  · refine ⟨pcAt _, ?_, ?_⟩
    · apply (readReg_succ (reg := Register.x10)).mp
      exact syncRead (S := Snapshot) _ (index := 10) (by decide)
    · intro offset inside
      interval_cases offset <;> (simp only [syncMem]; concrete_byte)

set_option maxRecDepth 32768 in
/-- The first source byte is `0x11`, not the destination's 0. -/
theorem sourceByte : initial.machine.mem[src.toNat + 0]? = some 0x11 := by
  simp only [Initial.machine, syncMem]
  concrete_byte

/-- Any complete call from this state, through any trace that returns to the
caller, leaves memory different from `Mem.move` of the entry memory. -/
theorem notMove {images range policy steps final}
    (call : CallResult images range policy Witness.returnTo steps initial.machine final) :
    final.mem ≠ Mem.move initial.machine.mem dst.toNat src.toNat count.toNat := by
  obtain ⟨endpoint, trace, atResume, _, unchanged⟩ := execution
  have same := trace.returnUnique atResume call.trace call.returnPC
  intro moved
  have copied := congrArg (·[dst.toNat + 0]?) moved
  simp only at copied
  rw [Mem.moveInside _ (by decide), sourceByte, ← same, unchanged 0 (by decide)] at copied
  exact absurd copied (by decide)

end Riscfree.Helpers.Memmove.Boundary
