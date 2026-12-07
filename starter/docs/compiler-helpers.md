# Reusable compiler-helper certificates

When `rustc` compiles a routine that copies or shifts memory, it often emits a
call to a `compiler_builtins` helper such as `memmove` (reached through a
two-word trampoline `auipc t1, hi; jr lo(t1)`). Rather than re-proving the
helper's machine code inside every routine, you can cite a reusable certificate
proved once in `proof/Helpers/`.

## Three-layer architecture

The helper infrastructure is split into three layers with strict approval
boundaries:

1. **Layer 1 (`Riscfree.Memory.Model`):** Architecture- and
   alignment-independent mathematical models (`Mem.move`, `Mem.fill`,
   `Mem.compare`, `Mem.equal`) on byte maps (`Std.ExtHashMap Nat (BitVec 8)`).
   - **Specifications (`Spec.lean`) may cite Layer 1 models deliberately.**
     Because they live under `proof/Riscfree/Memory/`, they enter the approval
     digest of any specification that uses them.
2. **Layer 2 (`Memory.Move`, `Memory.RV32Words`):** Proof-only lemmas about the
   models (overlapping copy order, memory frames, little-endian word views).
3. **Layer 3 (`Helpers.Memmove.Certificate`, `Helpers.Memmove.Compose`):**
   Toolchain-pinned machine-code certificates and caller-composition
   corollaries.
   - **Layers 2 and 3 are proof-only.** `StatementDigest` rejects any
     specification whose imports or definitions reach `Memory` or `Helpers`.

## Step 1: Resolve helper bindings in the linked ELF

Build your routine and run `just helper-bindings <caller_symbol>`:

```bash
just helper-bindings my_routine
```

This untrusted convenience script runs `Helpers.Resolve` on the linked QEMU
executable, checks that the linked `memmove` body and 8-byte trampoline match
the pinned bytes, and prints:

- `hi` and `lo` trampoline immediates (`BitVec 20` and `BitVec 12`);
- the signed byte offsets from `my_routine` to the `memmove` trampoline and
  body for `Code.lean`;
- the exact `["memmove", "<mangled-body-symbol>"]` helper symbol list for
  `Routines.lean`.

`just helper-bindings` adds no trust: `just prove` still checks every linked
byte of your caller, the trampoline, and the `memmove` body independently
through `RoutineChecks.lean`.

## Step 2: Declare the multi-image `Program` in `Code.lean`

Place the trampoline and body in `Program.helpers` using the offsets printed by
`just helper-bindings`:

```lean
import Helpers.Memmove.Call
import Riscfree.RV32.DecodeFast

abbrev hi : BitVec 20 := 0
abbrev lo : BitVec 12 := 0x278

def program : Program :=
  ⟨caller, [⟨0x1c, Memmove.shimAt hi lo⟩, ⟨0x294, Memmove.body⟩]⟩
```

Because `Memmove.shimDecodes` and `Memmove.bodyDecodes` are already proved in
`proof/Helpers/Memmove/`, you only prove `TableDecodes caller` for your own
instructions.

## Step 3: Compose the call with `Memmove.callAtSite` and Layer B

For a non-leaf caller (for example, a 7-word wrapper `move_words` that saves
`ra`, calls `memmove`, restores `ra`, and returns):

1. **Record helper placement once** with `Memmove.InProgram`:

   ```lean
   private theorem memmovePlacement (base : BitVec 32) :
       Memmove.InProgram program base hi lo (base + 0x1c#32) (base + 0x294#32) 0x278 where
     reaches := by ...
     placed := by ...
     shimInHelpers := List.Mem.head _
     bodyInHelpers := List.Mem.tail _ (List.Mem.head _)
   ```

2. **Use a single `RegisterView` tracking `ra` (`x1`) and `sp` (`x2`)** across
   the entire routine (prologue, call setup, epilogue, and `ret`). You do not
   need a second view that omits `x1`:
   - Step the prologue (`addi`, `sw`, `auipc`) and call transfer (`jalrLink`)
     with `WordContext` and lift single-image traces with `LinkedTrace.weakenImage`.
   - Build `CallSite` for the `jalr` transfer step (`syncNextPC` supplies
     `entryNextPC`).

3. **Invoke `Helpers.Memmove.callAtSite`:**

   ```lean
   obtain ⟨childSteps, returned, childResult, composeWith,
       returnedA0, returnedSp, returnedMem, returnedPresent⟩ :=
     Memmove.callAtSite (callerBytes := 16) entry (memmovePlacement base) site ...
   ```

   `callAtSite` constructs the subprogram `CallEntry`, invokes
   `Helpers.Memmove.call`, supplies `composeWith` (wrapping `CallSite.compose`)
   for your epilogue trace, and reconciles `returned.mem` with
   `Mem.move machine.mem` outside the combined `(callerBytes + 32)`-byte stack.

4. **Finish the epilogue with Layer B (`RV32/`) lemmas:**
   - Rebuild the caller's `WordContext` on `retFrame := withRa returned resume`
     using `ctxSpilled.afterCall`.
   - Recover the saved `ra` word with `WordAt.afterMemoryFrame childResult.memory`.
   - Re-synchronize `sync base retFrame e0 = returned` using `syncWithRa` +
     `syncSelf`.
   - Step `lw ra`, `addi sp`, and finish with `ctxAfter.retTracked` (which
     accepts `1 ∈ tracked S` directly via `syncRead`).
   - Collapse `sync base retFrame e3 = sync base returned e3` with `syncWithRa`,
     and preserve `IntegerRegistersPresent` with `syncRegistersPresent`.

## Version 1 `memmove` premises and limits

`Helpers.Memmove.call` and `Helpers.Memmove.callAtSite` require:

- **`Aligned dst src count`** (version 1 only): `dst`, `src`, and `count` are
  each multiples of 4.
- **`DestinationFits dst count`**: `dst.toNat + count.toNat < 2 ^ 32` (equivalent
  to `count = 0 ∨ dst + count < 2 ^ 32`; necessary because `dst + count = 2 ^ 32`
  wraps the loop end pointer to 0 and copies nothing).
- **`SourceFits src count`**: `src.toNat + count.toNat < 2 ^ 32`.
- **Stack budget:** `memmove` uses a literal 32-byte frame, so a caller with a
  16-byte frame needs a 48-byte total stack (`StackRange.childAtBelow` relates
  the two ranges).
- **Memory separation:** the combined stack is disjoint from both source and
  destination; the destination is disjoint from the program's text; source and
  destination may overlap in either direction.
