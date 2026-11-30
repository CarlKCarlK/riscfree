import Routines

/-!
# Routine checks

`just prove` runs these after `lake build` and after building the
executables. Sail's `LeanRV32D` declares a top-level `main`, so this file
cannot be run with `lean --run`; `just prove` appends an `#eval` of
`RoutineChecks.run` and passes the result to Lean on standard input. A failed
check throws, so Lean exits with an error. No proof imports this file, so
editing it rebuilds no proof.

For every routine in `Routines.registry`, the checks require that

1. the correctness theorem's type is exactly the registered statement, and
   the entry's instruction table is a named constant that the statement uses,
   so the bytes checked below are the code the statement is about;
2. the statement, and every definition of this project it reaches (such as
   the instruction table, `MachineMode`, and `CodeImage`), still has the
   digest that a reviewer approved in `proof/Routines/approved-statements.txt`;
3. each nonvacuity theorem exists and uses the correctness theorem;
4. the `routines` object exports exactly the registered functions (plus any
   listed in `Routines.unverified`);
5. each executable holds the routine's exact bytes, every control transfer
   resolves as `Riscfree.Linked` requires, and the QEMU executable has no
   compressed instructions;
6. a copy of each executable with one bit of the routine flipped, and a copy
   with the compressed-instruction flag set, are rejected for that reason.

It also runs self-tests showing that unsupported control transfers fail
closed, and writes the arguments of the axiom-path check and the registered
symbols, for `scripts/check_call_sites.py`.
-/

open Lean Riscfree LeanRV32D.Functions RV32IM

namespace RoutineChecks

def approvedPath : System.FilePath := "proof/Routines/approved-statements.txt"

/-! ## Statements -/

-- Constants of this project, whose meaning the approved digest covers. The
-- pinned packages (Sail, Pico FV, Lean) are covered by `lake-manifest.json`.
def ownConstant (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index =>
    let module := env.header.moduleNames[index.toNat]!
    (`Routines).isPrefixOf module || (`Riscfree).isPrefixOf module
  | none => true

-- Constants a declaration mentions. With `proofs`, a theorem's proof counts.
def uses (info : ConstantInfo) (proofs : Bool) : List Name :=
  let value := match info with
    | .thmInfo theoremValue => if proofs then theoremValue.value.getUsedConstants else #[]
    | .inductInfo inductiveValue => inductiveValue.ctors.toArray
    | info => (info.value?.map Expr.getUsedConstants).getD #[]
  (info.type.getUsedConstants ++ value).toList

-- Every constant reachable from `pending`, following only this project's
-- declarations.
partial def closure (env : Environment) (proofs : Bool) (pending : List Name) (seen : NameSet) :
    NameSet :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then closure env proofs rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | some info => if ownConstant env name then closure env proofs (uses info proofs ++ rest) seen
          else closure env proofs rest seen
      | none => closure env proofs rest seen

def hex16 (value : UInt64) : String :=
  let digits := Nat.toDigits 16 value.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- A structural digest of a statement and of every definition of this
project it reaches. Theorems contribute only their statements. -/
def digest (env : Environment) (statement : Name) : String :=
  let names := (closure env false [statement] {}).toList.toArray.qsort (·.toString < ·.toString)
  hex16 <| names.foldl (init := 7) fun hash name =>
    let hash := mixHash hash (Hashable.hash name)
    if !ownConstant env name then hash
    else match env.find? name with
      | some (.thmInfo theoremValue) => mixHash hash theoremValue.type.hash
      | some info => mixHash (mixHash hash info.type.hash) ((info.value?.map Expr.hash).getD 0)
      | none => hash

def readApproved : IO (List (Name × String)) := do
  let text ← IO.FS.readFile approvedPath
  let mut approved := []
  for line in text.splitOn "\n" do
    let line := (line.splitOn "#")[0]!.trimAscii.toString
    if line.isEmpty then continue
    let [name, recorded] := (line.splitOn " ").filter (· != "")
      | throw (IO.userError s!"{approvedPath}: malformed line `{line}`")
    approved := approved ++ [(name.toName, recorded)]
  return approved

-- The table constant of each registry entry, read from the elaborated
-- registry: each entry must be a `Routine.mk` whose `instructions` argument is
-- a constant. A registry computed any other way is rejected.
partial def registryTables (value : Expr) : CoreM (List Name) := do
  let value := value.consumeMData
  match value.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, entry, rest]) =>
    let entry := entry.consumeMData
    let (``Routine.mk, arguments) := entry.getAppFnArgs
      | throwError "Routines.registry: every entry must be a structure literal, not {entry}"
    let some (.const table _) := arguments[1]?.map Expr.consumeMData
      | throwError "Routines.registry: an entry's `instructions` must name a table constant, \
          such as `AddWrapping.instructions`"
    return table :: (← registryTables rest)
  | _ => throwError "Routines.registry must be a literal list of routines"

def checkStatements : CoreM Unit := do
  let env ← getEnv
  let approved ← readApproved
  let some (.defnInfo registryValue) := env.find? ``Routines.registry
    | throwError "Routines.registry must be a definition"
  let tables ← registryTables registryValue.value
  unless tables.length == Routines.registry.length do
    throwError "Routines.registry: could not read every entry's table"
  for (routine, table) in Routines.registry.zip tables do
    let some (.thmInfo theoremValue) := env.find? routine.correctness
      | throwError "{routine.symbol}: {routine.correctness} is not a theorem"
    unless theoremValue.type == mkConst routine.statement do
      throwError "{routine.correctness} must state exactly `{routine.statement}`, but states \
        {theoremValue.type}"
    let some (.defnInfo statementValue) := env.find? routine.statement
      | throwError "{routine.statement} must be a definition"
    unless statementValue.type == mkSort levelZero do
      throwError "{routine.statement} must be a proposition"
    unless (closure env false [routine.statement] {}).contains table do
      throwError "{routine.statement} does not mention {table}, the table whose bytes \
        {routine.symbol} is checked against"
    let computed := digest env routine.statement
    match approved.lookup routine.statement with
    | none => throwError "{routine.statement} has no approved digest. A reviewer must read the \
        statement and record it with `just approve-statement {routine.statement}` (digest {computed})."
    | some recorded =>
      unless recorded == computed do
        throwError "{routine.statement} or a definition it uses changed since a reviewer approved it \
          (approved {recorded}, now {computed}). A reviewer must approve the new statement."
    if routine.nonvacuity.isEmpty then
      throwError "{routine.symbol}: no nonvacuity theorem is registered"
    for nonvacuity in routine.nonvacuity do
      let some (.thmInfo _) := env.find? nonvacuity
        | throwError "{nonvacuity} is not a theorem"
      unless (closure env true [nonvacuity] {}).contains routine.correctness do
        throwError "{nonvacuity} does not use {routine.correctness}"
    IO.println s!"{routine.symbol}: {routine.correctness} proves the approved statement \
      {routine.statement}; nonvacuity checked"
  for (name, _) in approved do
    unless Routines.registry.any (·.statement == name) do
      throwError "{approvedPath} approves {name}, which no registered routine uses"

def printDigests : CoreM Unit := do
  let env ← getEnv
  for routine in Routines.registry do
    IO.println s!"{routine.statement} {digest env routine.statement}"

/-! ## Linked code -/

def checkObject (object : String) : IO Unit := do
  let output ← IO.Process.run { cmd := "nm", args := #["--defined-only", "-g", object] }
  let functions := (output.splitOn "\n").map columns |>.filterMap fun
    | [_, kind, name] => if kind == "T" || kind == "W" then some name else none
    | _ => none
  for name in functions do
    unless Routines.registry.any (·.symbol == name) || Routines.unverified.contains name do
      throw (IO.userError s!"the routines object exports `{name}`, which no registry entry \
        verifies; add its proof and entry to `proof/Routines.lean`")
  for routine in Routines.registry do
    unless functions.contains routine.symbol do
      throw (IO.userError s!"the registry lists `{routine.symbol}`, which the routines object \
        does not export")
  IO.println s!"{object}: exports exactly the {functions.length} registered functions"

def expectRejection (what : String) (reason : String) (check : IO Unit) : IO Unit := do
  let failure ← try
      check
      pure none
    catch error => pure (some (toString error))
  let some message := failure
    | throw (IO.userError s!"{what} was accepted, but must be rejected")
  unless (message.splitOn reason).length > 1 do
    throw (IO.userError s!"{what} was rejected for an unexpected reason: {message}")
  IO.println s!"{what}: rejected as expected"

def corrupt (arguments : Array String) : IO Unit := do
  let result ← IO.Process.output { cmd := "python3", args := #["scripts/corrupt_elf.py"] ++ arguments }
  unless result.exitCode == 0 do
    throw (IO.userError s!"corrupt_elf.py {arguments}: {result.stderr}")

/-! ## Fail-closed self-tests -/

def synthetic (instructions : List (BitVec 32 × instruction)) : Routine :=
  { symbol := "synthetic", instructions, correctness := .anonymous, statement := .anonymous,
    nonvacuity := [] }

def expectUnsupported (what : String) (reason : String) (instructions : List (BitVec 32 × instruction)) :
    IO Unit :=
  expectRejection s!"self-test: {what}" reason do
    match transfers (synthetic instructions) with
    | .ok _ => pure ()
    | .error message => throw (IO.userError message)

def selfTests : IO Unit := do
  let ret : BitVec 32 × instruction := (0x00008067, .JALR (0, RV32.reg 1, RV32.reg 0))
  let add : BitVec 32 × instruction := (0x00a58533, .RTYPE (RV32.reg 10, RV32.reg 11, RV32.reg 10, .ADD))
  expectUnsupported "a routine that runs past its end" "does not end the routine" [ret, add]
  expectUnsupported "an indirect jump through t0" "indirect jump"
    [(0x00028067, .JALR (0, RV32.reg 5, RV32.reg 0))]
  expectUnsupported "a branch out of the routine" "outside the routine"
    [(0x04050063, .BTYPE (64, RV32.reg 0, RV32.reg 10, .BEQ)), ret]
  expectUnsupported "a system instruction" "outside the supported"
    [(0x00000073, .ECALL ()), ret]
  expectUnsupported "a branch into a call pair" "middle of a call pair"
    [(0x00405463, .BTYPE (8, RV32.reg 0, RV32.reg 0, .BGE)),
     (0x00000317, .UTYPE (0, RV32.reg 6, .AUIPC)), (0x00030067, .JALR (0, RV32.reg 6, RV32.reg 0))]
  -- An `auipc t1; jr t1` tail call, as `opt-level = "z"` emits, resolves to
  -- one external target, which `verifyRoutine` requires to be a declared callee.
  match transfers (synthetic [(0x00000317, .UTYPE (0, RV32.reg 6, .AUIPC)),
      (0x00830067, .JALR (8, RV32.reg 6, RV32.reg 0))]) with
  | .ok [transfer] =>
    unless transfer.offset == 8 && transfer.masked do
      throw (IO.userError "self-test: tail call resolved to the wrong target")
    IO.println "self-test: an auipc/jr tail call resolves to its target"
  | _ => throw (IO.userError "self-test: tail call did not resolve")

/-! ## Axiom paths -/

-- The axioms the executed instructions may reach: Lean's three and the four
-- Sail extern stubs that riscfree's verified routines reach. A routine that
-- needs another axiom fails the check; extending this list needs review.
def allowedAxioms : List String :=
  ["propext", "Quot.sound", "Classical.choice", "load_reservation", "match_reservation",
   "plat_term_write", "sys_enable_experimental_extensions"]

def axiomPathArguments : CoreM (List String) := do
  let env ← getEnv
  let mut arguments := []
  for routine in Routines.registry do
    let some index := env.getModuleIdxFor? routine.correctness
      | throwError "{routine.correctness} is not imported"
    let module := env.header.moduleNames[index.toNat]!
    arguments := arguments ++ ["--module", module.toString, routine.correctness.toString,
      "--block", "LeanRV32D.Functions.execute"] ++
      (executors routine.instructions).flatMap (fun root => ["--root", root.toString]) ++
      allowedAxioms.flatMap fun name => ["--allow", name]
  return arguments

/-! ## Entry point -/

/-- `object` is the compiled `routines` object; `executables` are the linked
executables that call the routines; `uncompressed` are those that must have
no compressed instructions; `scratch` receives corrupted copies and the
axiom-path arguments. -/
def run (object : String) (executables uncompressed : List String) (scratch : String) : CoreM Unit := do
  selfTests
  checkStatements
  checkObject object
  for path in executables do
    for routine in Routines.registry do
      verifyRoutine path routine
  for path in uncompressed do
    verifyUncompressed path
  IO.FS.createDirAll scratch
  for path in executables do
    let name := (System.FilePath.mk path).fileName.getD "executable"
    for routine in Routines.registry do
      let corrupted := s!"{scratch}/{name}-{routine.symbol}.elf"
      corrupt #["flip", path, routine.symbol, corrupted]
      expectRejection s!"{corrupted}" "bytes differ from the Lean proof" (verifyRoutine corrupted routine)
  for path in uncompressed do
    let name := (System.FilePath.mk path).fileName.getD "executable"
    let corrupted := s!"{scratch}/{name}-rvc.elf"
    corrupt #["rvc", path, corrupted]
    expectRejection corrupted "EF_RISCV_RVC is set" (verifyUncompressed corrupted)
  IO.FS.writeFile s!"{scratch}/axiom-path-arguments" ("\n".intercalate (← axiomPathArguments) ++ "\n")
  IO.FS.writeFile s!"{scratch}/symbols" ("\n".intercalate (Routines.registry.map (·.symbol)) ++ "\n")

end RoutineChecks
