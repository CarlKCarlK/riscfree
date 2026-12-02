<!-- TODO0 consider deleting this spec once the work below is implemented and released. -->

# Review: fixed-address verification with constant data (`popcount128`)

This document is for the person who decides whether to approve the new
behavioral statement for `popcount128`. It is self-contained: every
definition the approval covers is reproduced below with an English reading.

| Item | Value |
| --- | --- |
| Source | riscfree `starter-export` at `2871ac0` (your F1–F5 decisions), on top of `867e9fe` ("Bind starter proofs to a checked fixed-address executable"); not pushed |
| Previous release | starter 0.1.2, source `0a04689`, approved digest `fee7415c…3fec7` |
| Candidate statement | `Routines.Popcount128.Spec` |
| Candidate digest | `de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a` |
| Design notes | [STARTER_VERIFICATION_FRAMEWORK_SPEC.md](STARTER_VERIFICATION_FRAMEWORK_SPEC.md) |

## Revision 2: your decisions on F1–F5

This revision carries out the decisions you gave after the first review.
**The candidate digest is unchanged** (`de50a07b…188a`): every change is
outside the approval closure.

| Finding | Your decision | What changed (`2871ac0`) |
| --- | --- | --- |
| F1 | Restore the full-budget guarantee with kernel-checked lemmas. | `CallContract.lean` adds `ByteRange.disjointBelow`, `MachineEntry.shrink`, `Admissible.shrink` and `VerifiedCall.forBudget` (§3a). `Popcount128.lean` adds `forStackBudget` and `forStackBudgetNonvacuous`, which applies it to a concrete caller with exactly 64 bytes for every input. |
| F2 | Move unapproved definitions out of `Spec.lean`; remove where practical. | `Spec.lean` now holds only approved definitions. `Correct` and `popcount128Stack` are removed. `InputBytes`, `Policy`, `Premises` and `ReturnsIn` moved into `Popcount128.lean` under a heading that marks them as proof-internal. `Nonvacuity.lean` now proves `Admissible` directly, so it no longer needs `Premises`. |
| F3 | Accept per-input layouts. | No change. |
| F4 | `just statement` should expose the specification and the consequential shared definitions. | `just statement` now prints every riscfree definition and structure in the approval closure, computed by the same traversal as the digest, grouped by module: 55 declarations, including `MachineMode`, `MachineState`, `NoMemoryAccess`, `CodeImage` and `StackRange.spWithin`. The Sail model and Lean's library are digested but not printed. |
| F5 | Defer the lemma unless there is a concrete problem; document image-owned versus other memory. | No lemma. `docs/assurance.md` has a new subsection, "Image-owned and other memory" (quoted in §7). I found no concrete remaining problem. |

## Contents

1. [Revision 2: your decisions on F1–F5](#revision-2-your-decisions-on-f1f5)
2. [What you are approving](#what-you-are-approving)
3. [Function-specific specification](#1-function-specific-specification)
4. [Shared machine contract](#2-shared-machine-contract)
5. [Typed certificate and coverage requirement](#3-typed-certificate-and-coverage-requirement)
6. [Full-budget guarantee](#3a-full-budget-guarantee-f1)
7. [Can the implementation weaken the guarantee?](#4-can-the-implementation-weaken-the-guarantee)
8. [Changes in guarantees relative to 0.1.2](#5-changes-in-guarantees-relative-to-012)
9. [Regression results](#6-regression-results)
10. [Findings from this review](#7-findings-from-this-review)
11. [Remaining limitations](#8-remaining-limitations)
12. [Trusted components](#9-trusted-components)
13. [Net change in infrastructure complexity](#10-net-change-in-infrastructure-complexity)
14. [Approval steps](#11-approval-steps)

## What you are approving

The digest is a SHA-256 hash over a canonical encoding of these items:

* The kernel definition of `Routines.Popcount128.Spec`.
* The kernel definition of `Riscfree.RV32.VerifiedCall`.
* Every declaration those two definitions reach, transitively. This
  includes the whole shared machine contract below and the pinned Sail
  RV32 model it calls.
* The Lean toolchain pin (`lean-toolchain`) and the dependency manifest
  (`lake-manifest.json`).

See `infrastructure/scripts/StatementDigest.lean`. Theorems contribute only
their types, and definitions contribute their bodies.

Consequences:

* Any change to the popcount specification or to the shared contract
  (`VerifiedCall`, `CorrectCall`, `CoversDomain`, `MachineEntry`,
  `callPolicy`, `CallEntry`, `CallResult`, `LinkedTrace`, `StepAccess`, and
  so on) changes the digest and requires a new approval.
* The linked executable description (`linkedImage`), the proofs, and the
  witnesses are **not** in the digest. They can change without
  re-approval, but only in ways the kernel and the ELF checker accept.
* The digest computation refuses a specification module that imports any
  routine implementation module, or that depends on a declaration from one.
  The specification therefore cannot mention the ELF, the code table, or
  the proof.

In one sentence, approving says this: **for every admissible call of the
single checked executable at its fixed entry address, the machine code
returns the population count of the four input words in `a0`. The call
touches memory only as the shared contract permits, and preserves the
convention's registers. Every 128-bit input is realized by at least one
admissible call.**

## 1. Function-specific specification

File: `starter/proof/Routines/Popcount128/Spec.lean`. These definitions are
reached from `Spec` and are therefore approved:

```lean
-- The addresses of the four input words.
def inputAddresses (input : BitVec 32) : List (BitVec 32) :=
  [input, input + 4, input + 8, input + 12]

-- The four input words as one 128-bit value, the first word least significant.
def inputBits (memory : BitVec 32 → BitVec 32) (input : BitVec 32) : BitVec 128 :=
  memory (input + 12) ++ memory (input + 8) ++ memory (input + 4) ++ memory input

-- Each input word is aligned, readable, and holds `memory address`, little-endian.
def InputWords (machine : Machine) (input : BitVec 32) (memory : BitVec 32 → BitVec 32) : Prop :=
  ∀ address ∈ inputAddresses input,
    ∃ regions region byte0 byte1 byte2 byte3,
      Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) 4 = some region ∧
      region.attributes.readable = true ∧ address.toNat % 4 = 0 ∧
      machine.mem[address.toNat]? = some byte0 ∧ machine.mem[address.toNat + 1]? = some byte1 ∧
      machine.mem[address.toNat + 2]? = some byte2 ∧ machine.mem[address.toNat + 3]? = some byte3 ∧
      memory address = byte3 ++ byte2 ++ byte1 ++ byte0

-- Reviewed: the maximum stack a caller must supply.
def stackBudget : Nat := 64

structure Arguments where
  pointer : BitVec 32
  words : BitVec 32 → BitVec 32

def callerRegions (args : Arguments) : List CallerRegion :=
  (inputAddresses args.pointer).map fun address => ⟨⟨address.toNat, 4⟩, true, false⟩

def Spec : Behavior Arguments (BitVec 128) where
  stackBudget := stackBudget
  domain := fun _ => True
  regions := callerRegions
  bind := fun machine args bits =>
    machine.regs.get? Register.x10 = some args.pointer ∧
    InputWords machine args.pointer args.words ∧
    args.pointer ≠ 0 ∧ args.pointer.toNat + 16 < 2 ^ 32 ∧
    inputBits args.words args.pointer = bits
  post := fun _ bits _ final =>
    final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)
```

In English:

* **Abstract input and domain.** The abstract input is a 128-bit value.
  `domain := fun _ => True`, so every 128-bit value must be supported.
* **Arguments.** The machine-level arguments are a pointer and a view of
  the word contents.
* **Memory roles (`regions`).** The caller grants four 4-byte regions, one
  per input word. Each is readable (`true`) and not writable (`false`).
  This is the only memory the routine is granted from the caller, apart
  from its stack.
* **Binding (`bind`).** This relates the machine to the arguments and to
  the abstract input:
  * `a0` (`x10`) holds the pointer.
  * Each word is 4-byte aligned, lies in a readable PMA region, and is
    present in memory, little-endian.
  * The pointer is nonzero, and the one-past-the-end address is
    representable.
  * The 128-bit input is the four words, with the first word least
    significant.

  A valid Rust `&[u32; 4]` satisfies all of these.
* **Postcondition (`post`).** At return, `a0` holds the population count
  of the 128-bit input. Registers, memory, the stack and termination are
  not repeated here because the shared contract supplies them (§2).
* **Stack budget.** No caller has to supply more than 64 bytes of stack.

This is now the whole file apart from its imports, header comment and
namespace: everything in `Spec.lean` is approved. (Revision 1 also had
0.1.2's `InputBytes`, `Policy`, `Premises`, `ReturnsIn` and `Correct` here,
outside the digest. They are now proof-internal or removed; see F2.)

## 2. Shared machine contract

File: `proof/Riscfree/RV32/CallContract.lean` (new). Every definition
below is reached from `VerifiedCall` and is in the digest. The theorems at
the end of the file (§3a) are not reached, and a theorem contributes only
its type, so they are outside the digest.

```lean
structure ByteRange where
  start : Nat
  size : Nat

def ByteRange.contains (range : ByteRange) (address width : Nat) : Prop :=
  0 < width ∧ range.start ≤ address ∧ address + width ≤ range.start + range.size

def ByteRange.disjoint (first second : ByteRange) : Prop :=
  first.size = 0 ∨ second.size = 0 ∨
    first.start + first.size ≤ second.start ∨ second.start + second.size ≤ first.start

structure ConstantData where
  address : Nat
  bytes : List UInt8

def ConstantData.range (data : ConstantData) : ByteRange := ⟨data.address, data.bytes.length⟩

structure ConstantData.Loaded (data : ConstantData) (machine : Machine) : Prop where
  fits : data.address + data.bytes.length ≤ 2 ^ 32
  bytes : ∀ index value, data.bytes[index]? = some value →
    machine.mem[data.address + index]? = some (BitVec.ofNat 8 value.toNat)
  readable : ∀ address width, width ∈ [1, 2, 4] → address % width = 0 →
    data.range.contains address width →
    ∃ regions region,
      Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (BitVec.ofNat 34 address)) width = some region ∧
      region.attributes.readable = true

/-- Absolute entry, exact code and constant data, and all reserved ELF load
ranges. The checker independently binds each field to the executable. -/
structure ExecutableImage where
  entry : BitVec 32
  program : Program
  constants : Option ConstantData
  reserved : List ByteRange

structure CallerRegion where
  range : ByteRange
  read : Bool
  write : Bool

structure Behavior (Arguments Input : Type) where
  stackBudget : Nat
  domain : Input → Prop
  regions : Arguments → List CallerRegion
  bind : Machine → Arguments → Input → Prop
  post : Arguments → Input → Machine → Machine → Prop

def callPolicy (image : ExecutableImage) (stack : StackRange)
    (regions : List CallerRegion) : AccessPolicy :=
  ⟨fun address width => width ∈ [1, 2, 4] ∧
    ((∀ byte, address ≤ byte → byte < address + width →
        stack.contains byte 1 ∨ ∃ region ∈ regions, region.read = true ∧ region.range.contains byte 1) ∨
      ∃ data ∈ image.constants, data.range.contains address width),
    fun address width => width ∈ [1, 2, 4] ∧
      (stack.contains address width ∨
        ∃ region ∈ regions, region.write = true ∧ region.range.contains address width)⟩

structure MachineEntry (image : ExecutableImage) (resume sp : BitVec 32) (stackBytes : Nat)
    (regions : List CallerRegion) (machine : Machine) : Prop where
  call : CallEntry image.program image.entry resume sp stackBytes machine
  multiply : ∃ misa, Sail.readReg Register.misa machine = .ok misa machine ∧ _get_Misa_M misa = 1#1
  constantsLoaded : ∀ data ∈ image.constants, data.Loaded machine
  stackOwned : ∀ reserved ∈ image.reserved, reserved.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩
  callerOwned : ∀ region ∈ regions, region.range.start + region.range.size ≤ 2 ^ 32 ∧
    region.range.disjoint ⟨sp.toNat - stackBytes, stackBytes⟩ ∧
    (region.write = true → ∀ reserved ∈ image.reserved, reserved.disjoint region.range)

def Admissible {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) (args : Arguments) (input : Input)
    (resume sp : BitVec 32) (machine : Machine) : Prop :=
  behavior.domain input ∧ behavior.bind machine args input ∧
    MachineEntry image resume sp stackBytes (behavior.regions args) machine

def CorrectCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop :=
  ∀ args input resume sp machine, Admissible behavior image stackBytes args input resume sp machine →
    ∃ count final,
      CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
        (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args))
        resume count machine final ∧ behavior.post args input machine final
```

In English:

* **`ExecutableImage`** describes one linked executable:
  * the absolute entry address;
  * the exact instruction words of the routine and any helper images;
  * an optional constant pool (absolute address and exact bytes);
  * the list of every `PT_LOAD` range in the ELF (`reserved`).

  The proof author writes this value. The ELF checker (§9) compares every
  field with the executable.
* **`callPolicy`** is the only memory permission the routine gets.
  * Loads have width 1, 2 or 4. Either every byte lies on the stack or in a
    caller region marked readable, or the whole load lies inside the
    constant pool.
  * Stores have width 1, 2 or 4. The whole store lies on the stack or in a
    caller region marked writable.
  * Popcount has no writable caller region, so it can store only to its
    stack. Nothing in the image is ever writable.
* **`MachineEntry`** lists the runtime, ABI and ownership premises shared
  by every routine:
  * `call`: the ABI entry state (`CallEntry`, below).
  * `multiply`: the M extension is enabled.
  * `constantsLoaded`: the declared pool bytes are in memory and readable.
    This is a loader assumption, discussed in §8.
  * `stackOwned`: the callee's stack is disjoint from **every** ELF load
    range. That covers code, the pool, read-only data, `.data` and `.bss`
    of the whole executable, not only the routine.
  * `callerOwned`: caller regions fit in the address space and are
    disjoint from the stack. Writable caller regions must also be disjoint
    from the executable's load ranges. Read-only regions may alias the
    image.
* **`Admissible`** is the complete set of premises: the input is in the
  reviewed domain, the machine binds the arguments to the input, and the
  shared entry conditions hold.
* **`CorrectCall`**: every admissible call reaches a `CallResult`, under
  the policy above, and the reviewed postcondition holds.

The pre-existing definitions that `CorrectCall` and `MachineEntry` use (in
`proof/Riscfree/RV32/ABI.lean` and `LinkedTrace.lean`, unchanged since
0.1.2) are also in the digest:

```lean
structure CallEntry (program : Program) (base resume stackPointer : BitVec 32) (stackBytes : Nat)
    (machine : Machine) : Prop where
  pc : machine.regs.get? Register.PC = some base
  nextPC : machine.regs.get? Register.nextPC = some base
  mode : MachineMode machine resume
  registers : IntegerRegistersPresent machine
  loaded : ∀ image ∈ program.images base, image.loaded machine
  disjoint : program.Disjoint base
  resumeOutside : ¬ program.text base resume.toNat
  sp : machine.regs.get? Register.x2 = some stackPointer
  stackAligned : stackPointer.toNat % 16 = 0
  stackFits : stackBytes ≤ stackPointer.toNat
  stackAccessible : StackAccessible (StackRange.below stackPointer stackBytes) machine
  textOutsideStack : ∀ address, program.text base address →
    ¬ (StackRange.below stackPointer stackBytes).contains address 1

structure CallResult (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (resume : BitVec 32) (count : Nat) (entry final : Machine) : Prop where
  positive : 0 < count
  trace : LinkedTrace images range policy resume count entry final
  returnPC : final.regs.get? Register.PC = some resume
  returnNextPC : final.regs.get? Register.nextPC = some resume
  registers : RegisterFrame entry final

def CallClobbered : List Register :=
  [.PC, .nextPC, .x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x28, .x29, .x30, .x31]

def RegisterFrame (start final : Machine) : Prop :=
  ∀ register ∉ CallClobbered, final.regs.get? register = start.regs.get? register

inductive LinkedTrace (images : List LinkedImage) (range : StackRange) (policy : AccessPolicy)
    (stop : BitVec 32) : Nat → Machine → Machine → Prop where
  | done (state : Machine) (sp : range.spWithin state) : LinkedTrace images range policy stop 0 state state
  | next {count : Nat} {state nextState final : Machine}
      (image : LinkedImage) (member : image ∈ images) (index : Fin image.code.length)
      (pc : state.regs.get? Register.PC = some (image.address index))
      (beforeStop : image.address index ≠ stop) (sp : range.spWithin state)
      (mode : MachineState state)
      (fetched : fetch () state = .ok (.F_Base image.code[index.val].1) state)
      (decoded : ext_decode image.code[index.val].1 state = .ok image.code[index.val].2 state)
      (retired : step state = some nextState)
      (access : StepAccess policy image.code[index.val].2 state nextState)
      (rest : LinkedTrace images range policy stop count nextState final) :
      LinkedTrace images range policy stop (count + 1) state final

inductive StepAccess (policy : AccessPolicy) : instruction → Machine → Machine → Prop where
  | pure {operation state next} (known : NoMemoryAccess operation = true)
      (unchanged : next.mem = state.mem) : StepAccess policy operation state next
  | load {imm source destination isUnsigned width state next pointer}
      (pointerRead : read_xreg (regidx_to_fin source) state = .ok pointer state)
      (allowed : policy.read (pointer + imm.signExtend 32).toNat width)
      (unchanged : next.mem = state.mem) :
      StepAccess policy (.LOAD (imm, source, destination, isUnsigned, width)) state next
  | store {imm source destination width state next pointer}
      (pointerRead : read_xreg (regidx_to_fin destination) state = .ok pointer state)
      (allowed : policy.write (pointer + imm.signExtend 32).toNat width)
      (unchanged : ∀ byte, byte < (pointer + imm.signExtend 32).toNat ∨
        (pointer + imm.signExtend 32).toNat + width ≤ byte → next.mem[byte]? = state.mem[byte]?) :
      StepAccess policy (.STORE (imm, source, destination, width)) state next

def StackRange.below (top : BitVec 32) (bytes : Nat) : StackRange :=
  ⟨top.toNat - bytes, top.toNat, Nat.sub_le _ _, top.isLt⟩

def StackRange.contains (range : StackRange) (address width : Nat) : Prop :=
  0 < width ∧ range.low ≤ address ∧ address + width ≤ range.high

def StackAccessible (range : StackRange) (machine : Machine) : Prop :=
  ∀ (address : BitVec 32) (width : Nat), width ∈ [1, 2, 4] →
    address.toNat % width = 0 → range.contains address.toNat width →
    ∃ regions region, Sail.readReg Register.pma_regions machine = .ok regions machine ∧
      matching_pma regions (.Physaddr (address.setWidth 34)) width = some region ∧
      region.attributes.readable = true ∧ region.attributes.writable = true

def maxStackBudget : Nat := 2 ^ 31 - 16
```

In English:

* **Call entry (`CallEntry`)**:
  * The machine is in machine mode, about to execute the entry address.
  * `ra` holds a 4-byte-aligned return address that is outside the
    program's text.
  * All integer registers exist, and the code words are in executable
    memory.
  * The stack pointer is 16-byte aligned, with `stackBytes` accessible
    bytes below it that do not overlap the text.
* **Result (`CallResult`)**:
  * There is a positive, finite trace that stops at the **first** arrival
    at the return address.
  * Every step fetches and decodes a listed word from a listed image,
    retires in Sail, keeps `sp` inside the stack range, and makes only
    policy-allowed data accesses.
  * At return, PC is the return address. Every register outside
    `CallClobbered` (including `sp`, `gp`, `tp`, `s0`–`s11` and every CSR)
    has its entry value.
* **Memory frame.** `CallResult.memory`, a theorem, derives from the trace
  that bytes outside every allowed store range are unchanged. For
  popcount, that means everything except its own stack.
* **Per-instruction checks.** Each store is checked at its own effective
  address and width. That includes a store that leaves the bytes unchanged
  or is later undone.

## 3. Typed certificate and coverage requirement

```lean
def CoversDomain {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop :=
  ∀ input, behavior.domain input →
    ∃ args resume sp machine, Admissible behavior image stackBytes args input resume sp machine

/-- The checker requires this exact type for the same contract and artifact
used by the approval and ELF checks and a literal proven stack bound. -/
structure VerifiedCall {Arguments Input : Type} (behavior : Behavior Arguments Input)
    (image : ExecutableImage) (stackBytes : Nat) : Prop where
  budget : stackBytes ≤ behavior.stackBudget
  boundedBudget : behavior.stackBudget ≤ maxStackBudget
  correct : CorrectCall behavior image stackBytes
  inhabited : ∃ input, behavior.domain input
  coverage : CoversDomain behavior image stackBytes
```

In English, a certificate for routine `R` with image `I` proves all of
these at once:

* `R`'s proven stack requirement is within the reviewed budget.
* The budget is below the cap that rules out the CANARY trick: a fixed
  address lying in every admissible stack.
* Every admissible call is correct.
* The reviewed domain is nonempty.
* Every input in the domain is realized by at least one admissible call
  of this same image with this same stack requirement.

Coverage uses the same `Admissible` predicate as correctness, so a
correctness theorem made true by unsatisfiable premises cannot pass.

The registered certificate is
`Routines.Popcount128.popcount128SailCorrect : VerifiedCall Spec linkedImage 0`.
The proven stack requirement is 0 bytes: the routine never touches its
stack. Coverage is `Nonvacuity.coversEveryInput`. For each 128-bit value it
builds a concrete Sail machine with:

* the input at `0x3000`;
* `sp = 0x5000`;
* `ra = 0x2000`;
* the code at its linked address, `0x80001bfc`.

It then discharges every field of `Admissible`.

What the checker (`RoutineChecks.checkCertificate`) enforces about the
registered theorem:

* It must be a theorem whose type is syntactically
  `VerifiedCall <registered Spec> <registered image constant> <literal>`.
  An implication such as `False → VerifiedCall …` is rejected. The
  regression run checks this with a decoy.
* The image constant is read from the same literal registry entry that the
  ELF checker evaluates.
* The decoding theorem must have exactly the type
  `ProgramDecodes <registered image>.program`.
* The approval record must match the symbol, the statement name, and the
  digest computed from the current sources.

## 3a. Full-budget guarantee (F1)

These theorems are new in revision 2. They are not in the digest; Lean
checks them, and `forStackBudgetNonvacuous` shows that they apply.

```lean
/-- A range disjoint from the `large` bytes below `sp` is disjoint from the
`small` bytes below it. -/
theorem ByteRange.disjointBelow {range : ByteRange} {sp : BitVec 32} {small large : Nat}
    (le : small ≤ large) (fits : large ≤ sp.toNat)
    (disjoint : range.disjoint ⟨sp.toNat - large, large⟩) :
    range.disjoint ⟨sp.toNat - small, small⟩

theorem MachineEntry.shrink … (le : small ≤ large)
    (entry : MachineEntry image resume sp large regions machine) :
    MachineEntry image resume sp small regions machine

theorem Admissible.shrink … (le : small ≤ large)
    (admissible : Admissible behavior image large args input resume sp machine) :
    Admissible behavior image small args input resume sp machine

/-- What every caller that supplies the reviewed budget gets: the call
returns with the postcondition, and its trace, stores and stack reads stay
within the implementation's proven requirement, which is at most the budget. -/
theorem VerifiedCall.forBudget {Arguments Input : Type} {behavior : Behavior Arguments Input}
    {image : ExecutableImage} {stackBytes : Nat} (verified : VerifiedCall behavior image stackBytes)
    {args : Arguments} {input : Input} {resume sp : BitVec 32} {machine : Machine}
    (admissible : Admissible behavior image behavior.stackBudget args input resume sp machine) :
    stackBytes ≤ behavior.stackBudget ∧ ∃ count final,
      CallResult (image.program.images image.entry) (StackRange.below sp stackBytes)
        (callPolicy image (StackRange.below sp stackBytes) (behavior.regions args))
        resume count machine final ∧ behavior.post args input machine final
```

In English: a caller that supplies the full reviewed budget, with
everything else `Admissible`, gets the certificate's guarantee. The
conclusion is stated at the implementation's own requirement, which is
stronger than stating it at the budget: stores and stack reads stay within
the smaller stack. The reason is monotonicity. Every `MachineEntry` premise
that mentions the stack (`CallEntry`'s stack fields, `stackOwned`, and
`callerOwned`'s disjointness) only gets easier as the stack shrinks.

For `popcount128` (in `Popcount128.lean`, beside the certificate):

```lean
/-- What every caller that supplies the reviewed 64-byte budget gets: the
popcount in `a0`, the register frame preserved, and no stack access at all. -/
theorem forStackBudget {args : Arguments} {bits : BitVec 128} {resume sp : Word} {machine : Machine}
    (admissible : Admissible Spec linkedImage stackBudget args bits resume sp machine) :
    ∃ count final,
      CallResult (program.images linkedImage.entry) (StackRange.below sp 0)
        (callPolicy linkedImage (StackRange.below sp 0) (callerRegions args)) resume count machine final ∧
      final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)

-- The budget corollary applies, for every input, to a concrete caller that
-- supplies exactly the budget.
theorem forStackBudgetNonvacuous (bits : BitVec 128) :
    ∃ args resume sp machine, Admissible Spec linkedImage stackBudget args bits resume sp machine ∧
      ∃ count final,
        CallResult (program.images linkedImage.entry) (StackRange.below sp 0)
          (callPolicy linkedImage (StackRange.below sp 0) (callerRegions args)) resume count machine final ∧
        final.regs.get? Register.x10 = some (BitVec.ofNat 32 bits.cpop.toNat)
```

The witness for `forStackBudgetNonvacuous` is the coverage witness, now
generalized: `Nonvacuity.admissible stackBytes` builds an admissible call
for every input and every stack of up to 4096 bytes. The stack
`[0x5000 − stackBytes, 0x5000)` lies above the input words at `0x3000` and
below the ELF load ranges at `0x80000000`. Coverage is the same witness
with 0 bytes.

## 4. Can the implementation weaken the guarantee?

The threat is a proof author, human or agent, who wants `just prove` to
pass without the approved guarantee holding. The Rust source, the
infrastructure and the pins are protected (starter `AGENTS.md`), so the
proof author controls only these files:

* `proof/Routines.lean`, the registry;
* `Popcount128/Code.lean`, the instruction table and `linkedImage`;
* `Popcount128.lean`, the proofs;
* `Popcount128/Nonvacuity.lean`, the coverage witnesses.

**What the implementation can choose, and why each choice is safe:**

| Choice | Constraint | Effect on the guarantee |
| --- | --- | --- |
| `image.entry` | The checker requires it to equal the ELF symbol address. | None. A mismatch is rejected. The regression run checks this with a shifted entry. |
| `image.program` (code and helpers) | Every word must equal the linked bytes. Each helper must be at its symbol's exact address. Every control transfer must be resolved. The text must lie in one `R E` load mapping at the matching file offset. `ProgramDecodes` must be proved in the kernel. | None. Code the proof covers is the code that runs. |
| `image.constants` | Present if and only if the ELF has a `.riscfree_constants` section. The address and every byte must match. The bytes must lie in exactly one read-only `PT_LOAD` mapping. | It only adds a read grant for exact, immutable image bytes. It cannot grant writes. The linker script fills the section only from the routines object's fixed-size constant pools. |
| `image.reserved` | Must equal the list of ELF `PT_LOAD` ranges exactly, not a superset or subset. | It narrows admissible stacks and writable caller regions to those that avoid the executable's memory. That premise is true of any real caller of this executable. |
| `stackBytes` | A natural-number literal, kernel-checked to be ≤ `stackBudget` (64). | A smaller requirement gives weaker premises and a narrower write grant, so the theorem only gets stronger. It cannot exceed the budget. |
| `count`, `final` | Existential witnesses inside `CorrectCall`. | None. They are what the proof must exhibit. |
| Helper lemmas with extra premises | Allowed internally. Example: the constants fixture's step lemma takes `constants.Loaded frame`. | None. The certificate must discharge every such premise from `Admissible`, which the implementation cannot edit. |
| Proof-internal definitions (`Premises`, `Policy`, `ReturnsIn`, `InputBytes` in `Popcount128.lean`) | Outside the digest. Since revision 2 they are no longer in `Spec.lean`. | None. The certified guarantee is stated only through `VerifiedCall`, and the certificate must derive `Premises` from `Admissible`. |

**What the implementation cannot choose:**

* **The premises.** `Admissible` is built only from the reviewed `Spec`
  (`domain`, `bind`, `regions`) and the shared `MachineEntry`. Both are in
  the digest. This is the main structural change from 0.1.2. There, the
  premises were written as part of each routine's statement and approved
  per routine. Now the routine's reviewer approves only the
  function-specific part, and the machine-level premises are the same for
  every routine.
* **The meaning of success.** `post`, `domain`, `bind` and `regions` live in
  the specification module. That module may not import, or depend on,
  any implementation module (enforced by the digest computation).
* **Memory permissions.** These derive only from `callPolicy`, the reviewed
  `regions`, the stack, and the ELF-checked pool. There is no per-routine
  policy hook.
* **The stack bound.** The budget is reviewed and capped. Every stack must
  avoid all ELF load ranges, so no global of the executable, such as the
  old CANARY at `0x80001f58`, can count as stack for any caller.
  `CallContractTests.lean` proves that such a stack is inadmissible, and
  that CANARY is neither readable nor writable under the policy.
* **Vacuity.** `inhabited` and `coverage` must be kernel proofs. An empty
  domain is rejected (`CallContractTests.lean`), and a `False → …`
  certificate is rejected by the checker.

**What still relies on review rather than mechanism:**

* Whether `domain`, `bind`, `regions` and `post` say what you intend. That
  is the purpose of this approval.
* Whether infrastructure files (`proof/Riscfree/FixedElf.lean`,
  `infrastructure/`, `link.x`) were edited. The checker files are not in
  the digest, so an edit that weakens them changes no digest. They are
  protected by the starter `AGENTS.md` and by Git review, as in 0.1.2.

## 5. Changes in guarantees relative to 0.1.2

| Aspect | 0.1.2 (`fee7415c…`) | Candidate (`de50a07b…`) | Direction |
| --- | --- | --- | --- |
| Placement | `Correct program n` quantifies over every load address `base`. The routine is position independent. | One fixed entry address (`0x80001bfc`) in one checked executable. | **Weaker** in portability. This was a deliberate decision: it enables absolute constant addresses and binds the proof to the bytes the loader uses. |
| What the proof is tied to | Code words and helper offsets, located through section headers and symbols. | Additionally: the absolute entry, the absolute helper addresses, the program-header (`PT_LOAD`) mapping and file offsets, and all load ranges. | **Stronger** source correspondence. |
| Constant data | No grant. Any compiler constant-pool load made the proof impossible. | Read-only grant for the exact `.riscfree_constants` bytes, with a whole-load-in-pool rule. | New capability. Narrowly scoped. |
| Stack premise | The stack is disjoint from the program text and the input. | The stack is disjoint from **every** ELF load range and the caller regions. | Slightly **stronger premise**, so a weaker theorem, but true of every real caller. Closes CANARY-style aliasing of image globals by construction. |
| Memory frame | An explicit clause in `ReturnsIn`: memory outside the stack is unchanged. | Derived from the per-step trace through `CallResult.memory`. | Equivalent. |
| Read grant | Stack and input bytes. | Stack, caller readable regions (the same input bytes), and the pool. | Adds only the pool. |
| Coverage | `∃ base ra input sp, ∀ bits, ∃ memory machine, Premises … ∧ inputBits … = bits`. **One** placement realizes every input. | `∀ bits, ∃ args ra sp machine, Admissible …`. The placement may differ per input. | **Weaker as stated.** The popcount witness uses one layout for all inputs, but the statement no longer requires it. See F3. |
| Nonvacuity binding | The checker followed references syntactically from a registered nonvacuity theorem. That is defeatable by a `False → …` theorem. | Coverage and an inhabited domain are fields of the certificate's type. | **Stronger.** |
| Budget corollary | `forStackBudget`, with its own nonvacuity theorem: a caller supplying the full 64 bytes gets the guarantee, with stores within some requirement `≤ 64`. | Shared `VerifiedCall.forBudget` for every routine, plus popcount's `forStackBudget` and `forStackBudgetNonvacuous`. The conclusion names the actual requirement (0 bytes), not just a bound. | **Restored, slightly stronger** (revision 2). |
| What is approved | One routine-specific proposition, including all machine premises. | The routine's `Behavior` plus the shared `VerifiedCall` closure. | Smaller per-routine review surface. Shared changes now invalidate every approval at once. |
| Termination, register frame, first return, per-step store checks | As now. | Unchanged. | Same. |

## 6. Regression results

Revision 2 was rerun in full on clean exports of `2871ac0` (export
manifest `dirty = false`), with the pinned Lean `v4.28.0-rc1` and Rust from
`rust-toolchain.toml`, on the desktop on December 2, 2026. The script and
logs are in `~/deldir/starter-fixed-address/recheck-2871ac0/`; revision 1's
run of `867e9fe` is in `recheck-867e9fe/` and gave the same results apart
from the declaration counts. The script runs every `just prove` stage
except the approval check, which correctly fails until you approve. It also
adds a decoy certificate test and prints the candidate digest.

Three runs: the original routine (`original.log`), the constant-load
fixture (`constants.log`, which applies the regenerated
`scripts/fixtures/starter-popcount128-fixed-constants.patch`), and a
deliberately wrong four-222 implementation (`wrong.log`). The wrong
implementation is the original routine with
`if *words == [222; 4] { return 0; }` added, plus a test case expecting 24.
`statement.txt` is the new `just statement` output.

| Stage | Original | Constant fixture | Wrong four-222 |
| --- | --- | --- | --- |
| Proof source audit (no `sorry`, `implemented_by`, …) | PASS, 49 files | PASS, 49 files | PASS |
| `lake build` | PASS (8114 jobs) | PASS (8114 jobs) | PASS (the proofs are unchanged) |
| Declaration axiom audit | PASS. 2553 declarations, 72 axioms: 3 standard and 69 Sail extern stubs | PASS. 2562 declarations, the same 72 axioms | PASS |
| Typed certificate `VerifiedCall Spec linkedImage 0` | Accepted, proven stack 0 bytes | Accepted, proven stack 0 bytes | Accepted (the proof is of the original bytes) |
| Decoy `False → VerifiedCall …` | Rejected | Rejected | Rejected |
| Candidate digest | `de50a07b…188a` | `de50a07b…188a` (same) | `de50a07b…188a` (same) |
| Linked bytes | 112 bytes verified | 116 code bytes and 16 pool bytes at `0x80001c70` verified | **Rejected**: "fixed entry address differs from the proof" |
| Checker self-tests (13 malformed-code cases, compressed-ISA flag, moved `PT_LOAD` offset, flipped code byte, shifted entry, missing reserved ranges) | All rejected as expected | All rejected as expected, plus a moved pool address and a flipped pool byte | — |
| Executed-instruction axiom paths | PASS, only allowed axioms | PASS, only allowed axioms | — |
| QEMU tests (6 cases) | PASS | PASS | **FAIL** as required: returned 0, expected 24 |
| Independent kernel replay (`just kernel-check 8`), including the new F1 theorems | 49 modules replayed, all pass | 49 modules replayed, all pass | — |
| `just statement` | 602 lines, 55 definitions, exit 0 | — | — |

The declaration counts rose by 15 from revision 1 (2538 → 2553) because
of the F1 lemmas and the split witness theorems.

The two correct implementations have the same digest. One loads a
compiler-generated constant through an absolute `lui`/`lw` pair, so one
approval covers both. The wrong implementation is caught by the
fixed-image checker before any proof question arises, and by QEMU.

Earlier evidence from Codex, which I did not rerun:

* **`just prove` in the export.** It fails at "Statement approval" with
  `approved … fee7415c…, now … de50a07b…`, exactly as intended
  (`~/deldir/starter-fixed-address/approval-guard.log`).
* **Four-222 with constants.** A four-222 variant that uses the constant
  pool and calls the real `memcmp` helper linked correctly with all
  constant bytes. QEMU returned 0 against a required 24
  (`four-222-*` files in `~/deldir/starter-export-constant-data`).
* **CI.** CI has not run on `867e9fe` or `2871ac0`. Pushing now would fail the new
  "Verify fixed-address constant data" step, because
  `scripts/starter-fixed-regressions.sh` runs `just verify` under the
  existing approval.

## 7. Findings from this review

None of these was a soundness bug in the certified guarantee. Revision 2
resolves each as you decided, without changing the digest.

* **F1, medium: no budget corollary. Resolved.**
  * **Problem.** 0.1.2 had `forStackBudget`, with a nonvacuity companion:
    the guarantee for a caller that supplies the full reviewed budget.
    Revision 1 removed it with no `MachineEntry` counterpart.
  * **Resolution.** §3a. `VerifiedCall.forBudget` is generic, so every
    future routine gets it from its certificate with no extra proof.
    `forStackBudgetNonvacuous` is the nonvacuity result the repository's
    conditional-theorem rule requires.
* **F2, low: unapproved definitions in the specification file. Resolved.**
  * **Problem.** `Spec.lean` defined `InputBytes`, `Policy`, `Premises`,
    `ReturnsIn` and `Correct`, outside the digest.
  * **Resolution.** `Correct` and its only user, `popcount128Stack`, are
    removed; the certificate calls `popcount128Steps` directly.
    `Nonvacuity.lean` now builds `Admissible` directly, so the witness no
    longer goes through `Premises`. The four remaining definitions are the
    proof's own frame for its step-by-step argument. Removing them would
    mean rewriting about 500 lines of step proofs, so they moved, unchanged,
    to the top of `Popcount128.lean` under the heading "The proof's own
    call frame", which says they are not part of the approved statement.
* **F3, decision: coverage allows a different layout per input. Accepted.**
  * Each input may use its own `args`, `sp` and `ra`. Correctness still
    quantifies over every admissible call. No change.
* **F4, low: `just statement` did not print everything you approve.
  Resolved.**
  * **Resolution.** `StatementDigest.reviewNames` walks the same closure
    the digest hashes and keeps the definitions and structures from
    `Routines` and `Riscfree` modules. It skips generated helpers
    (projections, matchers, auxiliary recursors and `proof_n` terms) and
    theorems, which contribute only their types. `just statement` prints
    them with `#print`, specification module first, then the shared modules
    in name order and source order within each. Because the list comes from
    the digest's own traversal, a future contract change cannot leave a
    digested riscfree definition unprinted. The output is 602 lines.
* **F5, low: no-common-stack-address lemma with load ranges. Deferred, as
  you decided.**
  * **Assessment.** I found no concrete remaining problem. `stackOwned`
    removes image-owned memory, including every global, from every
    admissible stack directly. The remaining informal argument concerns
    only fixed addresses *outside* the image, such as a device register.
    For those, the reserved ranges would have to block every stack
    placement that misses the address. The linker confines them to 16 MiB
    at `0x80000000`, which leaves both of `noCommonStackAddress`'s witness
    placements free for any budget up to `maxStackBudget` minus 16 MiB.
    For popcount the proven requirement is 0 bytes, so it has no writable
    stack at all.
  * **Documentation.** The new subsection of `starter/docs/assurance.md`
    reads:

> **Image-owned and other memory**
>
> The contract sorts memory into three kinds.
>
> * **Image-owned memory** is every byte of every ELF load range: code,
>   constants, initialized data, zero-filled data and the statics in them.
>   `MachineEntry.stackOwned` requires the stack to be disjoint from all of
>   it, and `callerOwned` requires every writable caller region to be disjoint
>   from it. A routine may fetch its own code and read its own constant pool,
>   but it can never be authorized to store to image-owned memory, because
>   no admissible call makes such an address stack or writable. This is what
>   stops a routine from writing a global, such as a canary, that happens to
>   lie inside a large stack region.
> * **Caller-granted memory** is the regions the specification lists, with the
>   read and write permissions it states. A read-only region may lie in
>   image-owned memory, for example a caller's pointer to a static constant.
> * **Other memory** is everything else: RAM outside the image, the caller's
>   frames at and above the stack pointer, and device registers. The only
>   part a routine may use is the stack the caller supplies below the stack
>   pointer; the rest is never authorized. A proof must
>   hold for every admissible stack placement, so it cannot treat a fixed
>   address outside the image as stack unless every admissible stack
>   contains it. `maxStackBudget` and `noCommonStackAddress` rule that out
>   when no address range is reserved. With reserved load ranges, the same
>   argument needs those ranges to miss the lowest and the highest stack
>   placements that `noCommonStackAddress` uses. The starter's linker script
>   confines them to the 16 MiB of RAM at `0x80000000`, which misses both
>   for every budget up to `maxStackBudget` minus 16 MiB (`popcount128`'s
>   budget is 64 bytes). No kernel-checked lemma restates
>   `noCommonStackAddress` with reserved ranges.

## 8. Remaining limitations

* **One executable, one address.** The guarantee is for the exact QEMU
  harness executable, not for the routine linked into another program.
  Moving the routine, or changing any part of the executable that shifts
  the routine's address, requires new linked-byte checks and possibly
  proof edits. It does not require re-approval unless the specification
  or the contract changes.
* **Loader and platform assumptions.** These are premises, not proved:
  * code and pool bytes are loaded from the ELF and intact at the call;
  * PMA regions make them readable;
  * the stack is readable and writable;
  * machine mode, with the M extension enabled;
  * no interrupts, DMA, MMIO side effects, or concurrent harts.

  On QEMU, RAM is writable. Nothing on the machine enforces the pool's
  read-only permission. The proof guarantees only that this routine does
  not write it during the modeled call.
* **Caller ownership.** The model has no allocation inventory. The caller
  must really own the stack bytes it grants, and the four input words
  must really hold the input.
* **Constant-pool format.** Only the routines object's
  `.rodata.cst{4,8,16,32}` pools are eligible. Ordinary `.rodata`, GOT
  entries, relocated pointer tables and writable globals are not granted.
  Code that needs them is unprovable today, rather than mis-proved.
* **Termination only.** There is no time bound, cycle count or
  constant-time claim.
* **Sail model fidelity.** The Sail model must match the RISC-V hardware
  the routine will run on. QEMU tests are a cross-check, not proof.
* **Stack layout.** You accepted per-input layouts (F3). Review of `bind`
  and `regions` should still consider whether a layout class is excluded
  unintentionally. For popcount, none is.
* **Fixed addresses outside the image.** No kernel lemma shows that the
  reserved load ranges leave a stack placement that misses a given
  address (F5, deferred). The linker script's 16 MiB RAM region makes this
  hold informally.

## 9. Trusted components

These parts are trusted rather than proved. A bug in any of them could make
a false claim pass.

* **Lean 4 kernel** (`v4.28.0-rc1`, pinned). Every module is replayed
  independently by `just kernel-check`.
* **The Sail RV32 model** (`LeanRV32D`, pinned in `lake-manifest.json`),
  including 69 Sail extern stubs that the axiom audit admits, plus Lean's
  three standard axioms. The executed-instruction path audit confirms that
  the certificate reaches only the allowed axioms.
* **The shared contract** in §2–§3. It is reviewed through this approval.
* **The ELF checkers.** `proof/Riscfree/FixedElf.lean` (new) and
  `Riscfree/Linked.lean` / `Elf.lean` (existing) parse the text output of
  GNU `readelf` and `nm`. They trust those tools to report the section
  table, program headers and symbols faithfully. File bytes are read
  directly.
* **The linker script** (`infrastructure/emulator/link.x`). It decides
  which input sections reach `.riscfree_constants`, and confines all
  loads to the 16 MiB RAM region.
* **The build helper**, `build.rs` and `rust_object.rs`. They build the
  routines object that is checked.
* **The digest code**, `StatementDigest.lean`, which hashes with Python's
  `hashlib`. The hashing is unchanged except that the root is now
  `Spec` + `VerifiedCall`. Revision 2 adds `reviewNames` and `printReview`,
  which only display the closure for `just statement`; they do not feed
  the digest. A bug there could hide a definition from the listing, not
  change what is approved.
* **The routine checker**, `RoutineChecks.lean`, and `verify_starter.sh`.
* **The approval record**, `approved-statements.txt`, and Git history as
  the authority for who approved what.
* **The protection rules** in the starter `AGENTS.md`. Infrastructure
  files are protected by instruction and review, not by a mechanical
  check.

Not trusted: the proofs, witnesses, `linkedImage`, instruction tables and
registry. The kernel and the checkers verify them. QEMU, the Rust tests and
disassembly are evidence only.

## 10. Net change in infrastructure complexity

Line counts are from `git diff --numstat 0a04689 867e9fe`.

| Component | Change | Notes |
| --- | --- | --- |
| `proof/Riscfree/RV32/CallContract.lean` | +120 (new) | Shared contract. Reviewed and digested. |
| `proof/Riscfree/FixedElf.lean` | +128 (new) | Absolute addresses, `PT_LOAD` mapping, pool and reserved-range checks. Trusted. |
| `starter/infrastructure/scripts/RoutineChecks.lean` | 444 → 326 lines (+79 / −197) | Removes syntactic nonvacuity reachability, program-shape matching and the prologue stack report. Adds the typed certificate check and fixed-image self-tests. |
| `StatementDigest.lean`, `Elf.lean`, `link.x`, `justfile` | +26 / −22 | Small changes. |
| `run_harness.py`, `corrupt_elf.py`, `verify_starter.sh` | +61 / −3 | QEMU runs the exact checked ELF. A new corruption mode for load offsets. |
| `Witness.lean` | +62 / −60 | Witness machine at the fixed entry. Kernel-checked, not trusted. |
| `CallContractTests.lean` | +72 (new) | Kernel tests for the policy, CANARY and empty domain. Not trusted. |
| `scripts/starter-fixed-regressions.sh` and fixture patch | +54, +781 | Test data for CI. Not trusted. |
| Routine proofs (`Spec`, `Popcount128`, `Code`, `Nonvacuity`, `Routines.lean`) | +130 / −171 | Net smaller per routine. |
| Documentation (`assurance`, `proof-guide`, `AGENTS.md`, maintenance, design notes) | +377 / −121 | — |

Overall:

* The trusted checker code grows by about 128 lines (`FixedElf`) and
  shrinks by about 118 (`RoutineChecks`). That is roughly neutral, but
  more of what remains is ELF parsing, which relies on `readelf` output.
* The reviewed and digested shared contract grows by 120 lines. This is a
  one-time cost that replaces per-routine premise review.
* Per-routine proof burden falls slightly.
* Fragile syntactic checks are replaced by a typed certificate, which is a
  real simplification.

Revision 2 (`git diff --numstat 867e9fe 2871ac0`, excluding the 0.1.2
publication record in between):

| Component | Change | Notes |
| --- | --- | --- |
| `CallContract.lean` | +49 | F1 lemmas. Kernel-checked theorems, outside the digest, not trusted. |
| `StatementDigest.lean` | +47 | F4 listing. Trusted for display only. |
| `justfile` | +9 / −8 | `statement` uses the listing instead of a hand-kept `#print` list. |
| `Spec.lean`, `Popcount128.lean`, `Nonvacuity.lean` | +152 / −127 | F1 corollary and nonvacuity; F2 moves; the witness now proves `Admissible` for any stack up to 4096 bytes. |
| Fixture patch | +154 / −195 | Regenerated against the new proof files. |
| Documentation | +39 / −3 | F5 memory kinds, F1 corollary, F4 listing. |

Revision 2 adds no new trusted parsing or checking. It adds 47 lines of
display code and removes a hand-maintained list that had already drifted
from the digest.

## 11. Approval steps

Run these in a clean export of `2871ac0`, in a terminal, yourself:

```bash
just statement Routines.Popcount128.Spec          # 55 definitions; compare with §1–§3
just statement-digest popcount128 Routines.Popcount128.Spec
# expect: popcount128 Routines.Popcount128.Spec de50a07be5da24ae753a7cd54dffdd366086d973ae8c5c6a507f6894822d188a
just approve-statement popcount128 Routines.Popcount128.Spec
```

Then copy the approval line into
`starter/proof/Routines/approved-statements.txt` on `starter-export`, and
commit it as your own change. CI and the export pick it up from there.

`just approve-statement` runs `just statement` before asking you to type
the symbol, so you see the full listing there too.

After you approve, I will push `starter-export` and monitor CI. Pushing
before the approval is recorded would fail CI at the new constant-data step.
