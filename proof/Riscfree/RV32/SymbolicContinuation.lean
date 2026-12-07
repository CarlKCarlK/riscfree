import Riscfree.RV32.Symbolic

/-! Compose checked blocks with proofs whose total length is determined later. -/

namespace Riscfree.RV32

open LeanRV32D RV32IM

/-- A positive-length linked trace ending in a state satisfying `post`.
The final state need not be at the outer stop. -/
def Reaches (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (stop : BitVec 32) (post : Machine → Prop) (start : Machine) : Prop :=
  ∃ count final, 0 < count ∧ LinkedTrace images range policy stop count start final ∧ post final

namespace Reaches

variable {images : List LinkedImage} {range : StackRange} {policy : AccessPolicy}
  {stop : BitVec 32} {post intermediate : Machine → Prop} {start middle final : Machine}
  {count : Nat}

/-- Finish a continuation with a checked trace and the required endpoint fact. -/
theorem finish (trace : LinkedTrace images range policy stop count start final)
    (positive : 0 < count) (holds : post final) : Reaches images range policy stop post start :=
  ⟨count, final, positive, trace, holds⟩

/-- Prepend a fixed-length block. The continuation supplies the positive length. -/
theorem prepend (block : LinkedTrace images range policy stop count start middle)
    (rest : Reaches images range policy stop post middle) :
    Reaches images range policy stop post start := by
  obtain ⟨remaining, final, positive, trace, holds⟩ := rest
  exact ⟨count + remaining, final, by omega, block.append trace, holds⟩

/-- Continue at an endpoint satisfying the intermediate postcondition.
Both segments use the same images, range, access policy and outer stop. -/
theorem bind (first : Reaches images range policy stop intermediate start)
    (rest : ∀ final, intermediate final → Reaches images range policy stop post final) :
    Reaches images range policy stop post start := by
  obtain ⟨count, final, _, trace, holds⟩ := first
  exact (rest final holds).prepend trace

end Reaches

/-- Present an endpoint as a synchronized snapshot over a frame with updated memory. -/
def SnapshotPost {S : Type} [RegisterView S] (base : BitVec 32) (frame : Machine)
    (post : ByteMemory → S → Prop) (final : Machine) : Prop :=
  ∃ memory snapshot, final = sync base { frame with mem := memory } snapshot ∧ post memory snapshot

namespace SnapshotPost

variable {S : Type} [RegisterView S] {base : BitVec 32} {frame : Machine}
  {post : ByteMemory → S → Prop} {memory : ByteMemory} {snapshot : S}

theorem intro (holds : post memory snapshot) :
    SnapshotPost base frame post (sync base { frame with mem := memory } snapshot) :=
  ⟨memory, snapshot, rfl, holds⟩

end SnapshotPost

/-- Continue from an exact synchronized endpoint while naming its memory
and register snapshot. This is `Reaches.bind` with the endpoint equality
already transported. -/
theorem Reaches.bindSnapshot {S : Type} [RegisterView S]
    {images : List LinkedImage} {range : StackRange} {policy : AccessPolicy}
    {stop base : BitVec 32} {frame start : Machine} {post : Machine → Prop}
    {intermediate : ByteMemory → S → Prop}
    (first : Reaches images range policy stop (SnapshotPost base frame intermediate) start)
    (rest : ∀ memory snapshot, intermediate memory snapshot →
      Reaches images range policy stop post (sync base { frame with mem := memory } snapshot)) :
    Reaches images range policy stop post start := by
  refine first.bind ?_
  intro endpoint holds
  obtain ⟨memory, snapshot, same, holds⟩ := holds
  subst endpoint
  exact rest memory snapshot holds

namespace Symbolic

/-- Prove a continuation using a fresh register file and pointwise observations
from the actual snapshot. The frame and synchronized PC are preserved. -/
theorem withNamedRegisters {base : BitVec 32} {frame : Machine} {state : Concrete.Snapshot}
    {post : Machine → Prop} (pc : BitVec 32) (atPC : state.pc = pc)
    (rest : ∀ registers : Fin 32 → BitVec 32, (∀ index, registers index = state.value index) →
      post (sync base frame (⟨pc, registers⟩ : Concrete.Snapshot))) :
    post (sync base frame state) := by
  obtain ⟨currentPC, registers⟩ := state
  cases atPC
  exact rest registers (fun _ => rfl)

/-- Read a register other than the destination through one snapshot write. -/
theorem writeValueOther (state : Concrete.Snapshot) (pc : BitVec 32)
    {destination observed : Fin 32} (value : BitVec 32) (different : observed ≠ destination) :
    (state.write pc destination value).value observed = state.value observed :=
  if_neg different

/-- Read the new value of the destination register. -/
theorem writeValueSame (state : Concrete.Snapshot) (pc : BitVec 32)
    (destination : Fin 32) (value : BitVec 32) :
    (state.write pc destination value).value destination = value :=
  if_pos rfl

/-- Normalize observations of concrete snapshot writes. Unknown register
indices require an explicit disequality in the local context. -/
macro "symbolic_regs" : tactic => `(tactic|
  simp (disch := first | assumption | decide) only [writeValueSame, writeValueOther])

end Symbolic

end Riscfree.RV32
