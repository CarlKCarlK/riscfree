import Riscfree.RV32.Compose.Machine

/-!
# Sequences of calls, from one contract for each operation

A `Protocol` is a data structure as its callers see it: an abstract state, an
invariant that ties the state to a machine, and operations that each accept any
state that satisfies the invariant and leave one that does. `Sound` says so, one
call at a time. Two theorems follow, once for every data structure:

* `conformance`: whatever a caller does between its calls, if each call finds the
  data structure valid, then every call behaves as specified. The caller may
  change the state through a borrow (`edit`), move the data structure, and use its
  registers and other memory as it likes.
* `execution`: from any valid state, a caller with the resources for its calls
  has a certified call sequence, which is endless if the resources never
  run out. Each entry is the state that the caller prepares from the preceding
  return, and nothing else.

Only `execution` fixes what the caller does between calls.
-/

namespace Riscfree.RV32.Compose

open LeanRV32D LeanRV32D.Functions RV32IM
open Riscfree.RV32

/-- A data structure with abstract states `State`, kept at `Place`. An `Op` is a
call together with what the caller did to the state before it. A `Site` is the
rest of a call: its return address, its stack and any other memory. -/
structure Protocol (State Place Op Site : Type) where
  /-- What the caller does to the state before the call. -/
  edit : Op → State → State
  /-- What the call does to the state. -/
  after : Op → State → State
  /-- `State` is stored at `Place` and is valid. -/
  Inv : State → Place → Machine → Prop
  /-- The entry is an ordinary entry to the call. -/
  Ready : State → Place → Op → Site → Machine → Prop
  resume : Site → BitVec 32
  /-- The call runs from the entry to the return in so many steps, as specified. -/
  Performs : State → Place → Op → Site → Nat → Machine → Machine → Prop
  /-- The bytes that the call may change. -/
  Writes : State → Place → Op → Site → Nat → Prop

namespace Protocol

variable {State Place Op Site : Type} (P : Protocol State Place Op Site)

/-- The state after the caller's change and the call. -/
def next (op : Op) (state : State) : State := P.after op (P.edit op state)

/-- Every operation accepts any valid state and leaves a valid state. -/
structure Sound : Prop where
  performs : ∀ {state place op site entry}, P.Inv state place entry → P.Ready state place op site entry →
    ∃ count returned, P.Performs state place op site count entry returned
  firstReturn : ∀ {state place op site count entry returned},
    P.Performs state place op site count entry returned →
    FirstReturn (P.resume site) count entry returned
  inv : ∀ {state place op site count entry returned}, P.Inv state place entry →
    P.Performs state place op site count entry returned → P.Inv (P.after op state) place returned
  samePma : ∀ {state place op site count entry returned},
    P.Performs state place op site count entry returned → SamePma entry returned
  frame : ∀ {state place op site count entry returned byte},
    P.Performs state place op site count entry returned → ¬ P.Writes state place op site byte →
    returned.mem[byte]? = entry.mem[byte]?

/-! ## Any caller -/

/-- One call that a caller made. -/
structure Step (Place Op Site : Type) where
  op : Op
  place : Place
  site : Site
  entry : Machine
  count : Nat
  returned : Machine

/-- A caller's calls, as the machine shows them, from `machine` with `state` at
`place`. Each entry is an ordinary entry that finds the data structure valid,
given that the preceding return left it valid. Of the call itself nothing is
assumed but that it returned. -/
def Observed : State → Place → Machine → List (Step Place Op Site) → Prop
  | _, _, _, [] => True
  | state, place, machine, step :: rest =>
    (P.Inv state place machine → P.Inv (P.edit step.op state) step.place step.entry) ∧
      P.Ready (P.edit step.op state) step.place step.op step.site step.entry ∧
      FirstReturn (P.resume step.site) step.count step.entry step.returned ∧
      Observed (P.next step.op state) step.place step.returned rest

/-- Every call found a valid state, behaved as specified and left the next one. -/
def Conforms : State → List (Step Place Op Site) → Prop
  | _, [] => True
  | state, step :: rest =>
    P.Inv (P.edit step.op state) step.place step.entry ∧
      P.Performs (P.edit step.op state) step.place step.op step.site step.count step.entry
        step.returned ∧
      P.Inv (P.next step.op state) step.place step.returned ∧
      Conforms (P.next step.op state) rest

def finalState : State → List (Step Place Op Site) → State
  | state, [] => state
  | state, step :: rest => finalState (P.next step.op state) rest

def finalPlace : Place → List (Step Place Op Site) → Place
  | place, [] => place
  | _, step :: rest => finalPlace step.place rest

def finalMachine : Machine → List (Step Place Op Site) → Machine
  | machine, [] => machine
  | _, step :: rest => finalMachine step.returned rest

/-- The calls are part of one run of `count` instructions from `machine` to `final`:
the caller's own instructions lead from each return to the next entry, and from the
last return to `final`. Execution is deterministic, so this fixes where each call is
in the run. -/
def Within (final : Machine) : Nat → Machine → List (Step Place Op Site) → Prop
  | count, machine, [] => run count machine = some final
  | count, machine, step :: rest =>
    ∃ before after, count = before + step.count + after ∧ run before machine = some step.entry ∧
      Within final after step.returned rest

/-- The caller kept the byte between the calls, and no call may change it. -/
def Untouched (byte : Nat) : State → Machine → List (Step Place Op Site) → Prop
  | _, _, [] => True
  | state, machine, step :: rest =>
    step.entry.mem[byte]? = machine.mem[byte]? ∧
      ¬ P.Writes (P.edit step.op state) step.place step.op step.site byte ∧
      Untouched byte (P.next step.op state) step.returned rest

/-- A run that leads to `machine` first. -/
theorem Within.after {final first machine : Machine} {own count : Nat}
    {steps : List (Step Place Op Site)} (reaches : run own first = some machine)
    (within : Within final count machine steps) : Within final (own + count) first steps := by
  cases steps with
  | nil => exact (runAdd own count first).trans (by rw [reaches]; exact within)
  | cons step rest =>
    obtain ⟨before, after, total, entered, later⟩ := within
    exact ⟨own + before, after, by omega, (runAdd own before first).trans (by rw [reaches]; exact entered),
      later⟩

variable {P}

/-- Every caller that finds the data structure valid at each call gets the
specified behavior from each call, and ends with a valid data structure. -/
theorem conformance (sound : P.Sound) {state : State} {place : Place} {machine : Machine}
    {steps : List (Step Place Op Site)} (inv : P.Inv state place machine)
    (observed : P.Observed state place machine steps) :
    P.Conforms state steps ∧
      P.Inv (P.finalState state steps) (finalPlace place steps) (finalMachine machine steps) ∧
      ∀ byte, P.Untouched byte state machine steps →
        (finalMachine machine steps).mem[byte]? = machine.mem[byte]? := by
  induction steps generalizing state place machine with
  | nil => exact ⟨trivial, inv, fun _ _ => rfl⟩
  | cons step rest previous =>
    obtain ⟨kept, ready, observedReturn, observedRest⟩ := observed
    have found := kept inv
    obtain ⟨count, returned, performs⟩ := sound.performs found ready
    obtain ⟨rfl, rfl⟩ := FirstReturn.unique (sound.firstReturn performs) observedReturn
    have left := sound.inv found performs
    obtain ⟨conforms, final, frame⟩ := previous left observedRest
    exact ⟨⟨found, performs, left, conforms⟩, final, fun byte ⟨between, callee, later⟩ =>
      (frame byte later).trans ((sound.frame performs callee).trans between)⟩

/-! ## A caller that follows a plan -/

/-- What a caller plans for call `n`, counted from 0. `place n` is where the data
structure is after `n` calls. `prepare n` is everything the caller does between
the return before call `n` and its entry. -/
structure Plan (State Place Op Site : Type) where
  op : Nat → Op
  place : Nat → Place
  site : Nat → Site
  prepare : Nat → State → Machine → Machine

/-- The state after `n` calls. -/
def Plan.state (P : Protocol State Place Op Site) (plan : Plan State Place Op Site) (start : State) :
    Nat → State
  | 0 => start
  | n + 1 => P.next (plan.op n) (plan.state P start n)

/-- A sequence of certified calls connected by the plan's preparation states. `good n` says that the caller has what it
needs for call `n`, and `Kept` is whatever else the caller relies on.

`machine n` is the state after `n` calls. Call `n` enters at exactly
`plan.prepare n` of it, and `machine (n + 1)` is its return. With `good` true of
`n < length` this is a finite sequence, and with `good` always true an endless
execution. -/
theorem execution (sound : P.Sound) (plan : Plan State Place Op Site) {start : State}
    {first : Machine} (Kept : Nat → Machine → Prop) (good : Nat → Prop)
    (prepared : ∀ {n machine}, good n → P.Inv (plan.state P start n) (plan.place n) machine →
      Kept n machine →
      let state := P.edit (plan.op n) (plan.state P start n)
      let entry := plan.prepare n (plan.state P start n) machine
      P.Inv state (plan.place (n + 1)) entry ∧
        P.Ready state (plan.place (n + 1)) (plan.op n) (plan.site n) entry ∧
        ∀ count returned, P.Performs state (plan.place (n + 1)) (plan.op n) (plan.site n) count entry
          returned → Kept (n + 1) returned)
    (inv : P.Inv start (plan.place 0) first) (kept : Kept 0 first) :
    ∃ (machine : Nat → Machine) (count : Nat → Nat), machine 0 = first ∧
      ∀ n, (∀ k < n, good k) →
        P.Inv (plan.state P start n) (plan.place n) (machine n) ∧ Kept n (machine n) ∧
        (good n →
          P.Performs (P.edit (plan.op n) (plan.state P start n)) (plan.place (n + 1)) (plan.op n)
            (plan.site n) (count n) (plan.prepare n (plan.state P start n) (machine n))
            (machine (n + 1))) := by
  classical
  let Call (n : Nat) (machine : Machine) (result : Nat × Machine) : Prop :=
    P.Performs (P.edit (plan.op n) (plan.state P start n)) (plan.place (n + 1)) (plan.op n)
      (plan.site n) result.1 (plan.prepare n (plan.state P start n) machine) result.2
  let run (n : Nat) (machine : Machine) : Nat × Machine :=
    if call : ∃ result, Call n machine result then call.choose else (0, machine)
  let machine : Nat → Machine := Nat.rec first fun n previous => (run n previous).2
  have called : ∀ n, good n → P.Inv (plan.state P start n) (plan.place n) (machine n) →
      Kept n (machine n) → Call n (machine n) (run n (machine n)) := by
    intro n supplied found held
    obtain ⟨entered, ready, _⟩ := prepared supplied found held
    obtain ⟨count, returned, performs⟩ := sound.performs entered ready
    have call : ∃ result, Call n (machine n) result := ⟨(count, returned), performs⟩
    simp only [run, dif_pos call]
    exact call.choose_spec
  refine ⟨machine, fun n => (run n (machine n)).1, rfl, fun n => ?_⟩
  have reached : (∀ k < n, good k) →
      P.Inv (plan.state P start n) (plan.place n) (machine n) ∧ Kept n (machine n) := by
    induction n with
    | zero => exact fun _ => ⟨inv, kept⟩
    | succ n previous =>
      intro supplied
      obtain ⟨found, held⟩ := previous fun k small => supplied k (Nat.lt_succ_of_lt small)
      have here := supplied n (Nat.lt_succ_self n)
      have performs := called n here found held
      obtain ⟨entered, _, keeps⟩ := prepared here found held
      exact ⟨sound.inv entered performs, keeps _ _ performs⟩
  intro supplied
  obtain ⟨found, held⟩ := reached supplied
  exact ⟨found, held, fun here => called n here found held⟩

end Protocol
end Riscfree.RV32.Compose
