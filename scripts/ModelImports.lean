import Lean
import Riscfree.Memory.Model

/-!
# Regression: the byte-memory models stay machine-independent

`Riscfree.Memory.Model` may enter approved statements, so it must not depend
on RV32, Sail, or any other machine model. This module imports only Lean and
the model, so every module in its environment comes from Lean's own
libraries or is the model itself. The check is an allowlist, which also
rejects a dependency that is neither RV32 nor Sail. The negative case below
shows that the check rejects an RV32 import.

Run after `lake build`, as `just model-imports` does:

```bash
lake env lean -DwarningAsError=true scripts/ModelImports.lean
```

It lives in `scripts/` because the proof-source check forbids code that runs
during elaboration under `proof/`.
-/

open Lean

namespace Riscfree.Mem.ModelImports

/-- The module prefixes allowed in the model's import closure. -/
def allowed : List Name := [`Init, `Std, `Lean, `Riscfree.Memory.Model]

/-- The modules among `names` that the allowlist rejects. -/
def rejected (names : Array Name) : Array Name :=
  names.filter fun module => !allowed.any (·.isPrefixOf module)

run_cmd do
  let unexpected := rejected (← getEnv).allImportedModuleNames
  unless unexpected.isEmpty do
    throwError "Riscfree.Memory.Model must stay machine-independent, but its closure includes {unexpected}"

run_cmd do
  unless rejected #[`Std.Data.ExtHashMap, `Riscfree.RV32.Store, `LeanRV32D.Functions] ==
      #[`Riscfree.RV32.Store, `LeanRV32D.Functions] do
    throwError "the import allowlist failed to reject RV32 and Sail modules"

end Riscfree.Mem.ModelImports
