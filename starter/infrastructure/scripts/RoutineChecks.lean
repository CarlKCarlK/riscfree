/-!
# Routine checks

`just prove` runs these after `lake build` and after building the QEMU
executable. Sail's `LeanRV32D` declares a top-level `main`, so this file
cannot be run with `lean --run`; `just prove` combines the registry,
digest checker, and an `#eval` of `RoutineChecks.run` on standard input. A failed
check throws, so Lean exits with an error. No proof imports this file, so
editing it rebuilds no proof.

`just setup` evaluates `RoutineChecks.setup` instead, which checks only the
infrastructure and lists the exported functions that are not yet proved. It
never reports a routine as verified.

For every routine in `Routines.registry`, the checks require that

1. the correctness theorem proves the registered behavioral predicate applied
   to the exact named table used for the linked-byte checks;
2. the behavioral predicate and input coverage, with their semantic
   dependencies, have the digest a reviewer approved for this symbol;
3. a nonvacuity theorem for that table applies correctness to witnesses;
4. the `routines` object exports exactly the registered functions, and the
   registry is not empty, so `just prove` never passes without verifying a
   routine;
5. the QEMU executable holds the routine's exact bytes, every control
   transfer resolves as `Riscfree.Linked` requires, and the executable has
   no compressed instructions, so every call leaves the word-aligned return
   address that the statements assume;
6. a copy of the executable with one bit of the routine flipped, and a copy
   with the compressed-instruction flag set, are rejected for that reason;
7. a registered stack theorem states exactly `Correct <table> n` for a literal
   `n` within the reviewed `stackBudget`, and a nonvacuity theorem uses it.
   The checks report `n`, the proven stack requirement, beside the budget and
   the frame the compiler's prologue reserves (which is not proved).

It also runs self-tests showing that unsupported control transfers fail
closed, and writes the arguments of the axiom-path check.
-/

open Lean Riscfree LeanRV32D.Functions RV32IM

namespace RoutineChecks

def approvedPath : System.FilePath := "proof/Routines/approved-statements.txt"

/-! ## Statements -/

-- The nonvacuity checks follow references through the project's declarations.
-- StatementDigest computes approvals independently over the full dependency closure.
def ownConstant (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index =>
    let module := env.header.moduleNames[index.toNat]!
    (`Routines).isPrefixOf module || (`Riscfree).isPrefixOf module
  | none => true

-- Constants a declaration mentions. With `proofs`, a theorem's proof counts.
def uses (info : ConstantInfo) (proofs : Bool) : Array Name :=
  let value := match info with
    | .thmInfo theoremValue => if proofs then theoremValue.value.getUsedConstants else #[]
    | .inductInfo inductiveValue => inductiveValue.ctors.toArray
    | info => (info.value?.map Expr.getUsedConstants).getD #[]
  info.type.getUsedConstants ++ value

-- Follow the same references as a complete closure. Most witnesses invoke
-- their correctness theorem directly or through a short chain, so visit
-- nearby references first and stop as soon as the required constant is found.
def reaches (env : Environment) (proofs : Bool) (roots : Array Name) (target : Name) : Bool := Id.run do
  if roots.contains target then
    return true
  let mut seen := roots.foldl NameSet.insert {}
  let mut pending := roots
  let mut head := 0
  while head < pending.size do
    let name := pending[head]!
    head := head + 1
    if ownConstant env name then
      if let some info := env.find? name then
        for dependency in uses info proofs do
          if dependency == target then
            return true
          unless seen.contains dependency do
            seen := seen.insert dependency
            pending := pending.push dependency
  return false

structure Approval where
  symbol : String
  statement : Name
  digest : String

def hexDigit (character : Char) : Bool :=
  ('0' ≤ character && character ≤ '9') || ('a' ≤ character && character ≤ 'f')

def parseApproved (text : String) : Except String (List Approval) := do
  let mut approved : List Approval := []
  for line in text.splitOn "\n" do
    let line := ((line.splitOn "#").head!).trimAscii.toString
    if line.isEmpty then continue
    let fields := line.splitOn " " |>.filter (· != "")
    let [symbol, statement, recorded] := fields
      | throw s!"{approvedPath}: expected a symbol, statement and SHA-256 digest in `{line}`. \
           A reviewer can replace a previous-format entry with `just approve-statement SYMBOL STATEMENT`."
    unless recorded.length == 64 && recorded.toList.all hexDigit do
      throw s!"{approvedPath}: invalid SHA-256 digest for {symbol}"
    if approved.any (fun entry => entry.symbol == symbol) then
      throw s!"{approvedPath}: duplicate approval for {symbol}"
    approved := { symbol, statement := statement.toName, digest := recorded } :: approved
  return approved

-- The helper-image constants of a registry entry's `helpers` literal.
partial def helperImages (value : Expr) : CoreM (List Name) := do
  match value.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, entry, rest]) =>
    let (``Prod.mk, #[_, _, _, image]) := entry.consumeMData.getAppFnArgs
      | throwError "Routines.registry: each helper must be a pair (symbol, image constant)"
    let .const imageName _ := image.consumeMData
      | throwError "Routines.registry: a helper's image must name an `Image` constant"
    return imageName :: (← helperImages rest)
  | _ => throwError "Routines.registry: an entry's `helpers` must be a literal list"

-- The table constant and helper-image constants of each registry entry, read
-- from the elaborated registry: each entry must be a `Routine.mk` whose
-- `instructions` argument is a constant and whose `helpers` argument lists
-- image constants. A registry computed any other way is rejected.
partial def registryTables (value : Expr) : CoreM (List (Name × List Name)) := do
  let value := value.consumeMData
  match value.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, entry, rest]) =>
    let entry := entry.consumeMData
    let (``Routine.mk, arguments) := entry.getAppFnArgs
      | throwError "Routines.registry: every entry must be a structure literal, not {entry}"
    let some (.const table _) := arguments[1]?.map Expr.consumeMData
      | throwError "Routines.registry: an entry's `instructions` must name a table constant, \
          such as `<Name>.instructions`"
    let some helpers := arguments[7]?
      | throwError "Routines.registry: an entry has no `helpers` argument"
    return (table, ← helperImages helpers) :: (← registryTables rest)
  | _ => throwError "Routines.registry must be a literal list of routines"

-- The program constant the correctness theorem is about. It must be defined
-- as exactly the registry's table and helper images, in order.
def registeredProgram (routine : Routine) (table : Name) (images : List Name) : CoreM Name := do
  let env ← getEnv
  let some (.thmInfo theoremValue) := env.find? routine.correctness
    | throwError "{routine.symbol}: {routine.correctness} is not a theorem"
  let .app (.const statement _) (.const program _) := theoremValue.type.consumeMData
    | throwError "{routine.correctness} must state exactly {routine.statement} applied to a \
        program constant, but states {theoremValue.type}"
  unless statement == routine.statement do
    throwError "{routine.correctness} must state {routine.statement}, but states {statement}"
  let some (.defnInfo programInfo) := env.find? program
    | throwError "{program} must be a definition"
  let same ← Meta.MetaM.run' do
    let helpers ← Meta.mkListLit (mkConst ``Riscfree.RV32.Image) (images.map mkConst)
    let expected := mkApp2 (mkConst ``Riscfree.RV32.Program.mk) (mkConst table) helpers
    Meta.withReducible (Meta.isDefEq programInfo.value expected)
  unless same do
    throwError "{program} must be exactly the registered table {table} and helper images \
      {images}, but is {programInfo.value}"
  return program

def checkContract (routine : Routine) (table : Name) (images : List Name) : CoreM (String × Name) := do
  let env ← getEnv
  let program ← registeredProgram routine table images
  let decode := program.getPrefix ++ `programDecodes
  let some (.thmInfo decodeProof) := env.find? decode
    | throwError "{routine.symbol}: no program decoding theorem {decode}"
  let expectedDecode := mkApp (mkConst ``Riscfree.RV32.ProgramDecodes) (mkConst program)
  unless decodeProof.type == expectedDecode do
    throwError "{decode} must state exactly {expectedDecode}"
  if routine.nonvacuity.isEmpty then
    throwError "{routine.symbol} must register a witness theorem that uses {routine.correctness}"
  for nonvacuity in routine.nonvacuity do
    let some (.thmInfo info) := env.find? nonvacuity
      | throwError "{nonvacuity} is not a theorem"
    unless reaches env true #[nonvacuity] routine.correctness &&
        reaches env false info.type.getUsedConstants program do
      throwError "{nonvacuity} must invoke {routine.correctness} in a theorem for {program}"
  return (← StatementDigest.compute routine.symbol routine.statement, program)

def requireApproval (routine : Routine) (computed : String) (approved : List Approval) : CoreM Unit := do
  let some recorded := approved.find? (fun entry => entry.symbol == routine.symbol)
    | throwError "{routine.symbol} has no approved digest. A reviewer must read the behavioral \
        statement and input coverage and run `just approve-statement {routine.symbol} \
        {routine.statement}` (digest {computed})."
  unless recorded.statement == routine.statement && recorded.digest == computed do
    throwError "{routine.symbol}: the approved statement or digest differs (approved \
      {recorded.statement} {recorded.digest}, now {routine.statement} {computed})."

-- A natural-number literal, as elaborated (`OfNat.ofNat Nat n _` or a raw literal).
def natLiteral? (value : Expr) : Option Nat :=
  value.consumeMData.nat? <|> value.consumeMData.rawNatLit?

-- The bytes the routine's own prologue subtracts from `sp`, read from the
-- table (`addi sp, sp, -n`). Informational: the proof does not rely on it.
def prologueFrame (instructions : List (BitVec 32 × instruction)) : Nat :=
  instructions.foldl (fun total (_, operation) => match operation with
    | .ITYPE (immediate, source, destination, .ADDI) =>
      if source == RV32.reg 2 && destination == RV32.reg 2 && immediate.toInt < 0 then
        total + immediate.toInt.natAbs
      else total
    | _ => total) 0

-- The proven stack requirement: the registered theorem must state exactly
-- `Correct program n` for a literal `n` within the reviewed budget, and a
-- registered nonvacuity theorem must use it.
def stackReport (routine : Routine) (program : Name) : CoreM String := do
  let env ← getEnv
  let budgetName := routine.statement.getPrefix ++ `stackBudget
  let some (.defnInfo budgetInfo) := env.find? budgetName
    | throwError "{routine.symbol}: the statement module has no `stackBudget` definition"
  let some budget := natLiteral? budgetInfo.value
    | throwError "{budgetName} must be a natural-number literal"
  let frame := prologueFrame routine.instructions
  let some theoremName := routine.stack
    | return s!"{routine.symbol}: stack requirement not registered (reviewed budget {budget} \
        bytes; prologue frame {frame} bytes, not proved)"
  let some (.thmInfo info) := env.find? theoremName
    | throwError "{theoremName} is not a theorem"
  let correct := routine.statement.getPrefix ++ `Correct
  let (function, arguments) := info.type.consumeMData.getAppFnArgs
  let some bytes := (if function == correct && arguments.size == 2 &&
      arguments[0]!.consumeMData == mkConst program then natLiteral? arguments[1]! else none)
    | throwError "{theoremName} must state exactly {correct} {program} n for a literal n, but \
        states {info.type}"
  unless bytes ≤ budget do
    throwError "{routine.symbol}: the proven stack requirement {bytes} exceeds the reviewed \
      budget {budget}"
  unless routine.nonvacuity.any (fun witness => reaches env true #[witness] theoremName) do
    throwError "{routine.symbol}: no registered nonvacuity theorem uses {theoremName}"
  return s!"{routine.symbol}: proven stack requirement {bytes} bytes, within the reviewed budget \
    of {budget} bytes (prologue frame {frame} bytes, not proved)"

def checkStatements : CoreM Unit := do
  let env ← getEnv
  let text ← IO.FS.readFile approvedPath
  let approved ← match parseApproved text with
    | .ok entries => pure entries
    | .error reason => throwError "{reason}"
  let some (.defnInfo registryValue) := env.find? ``Routines.registry
    | throwError "Routines.registry must be a definition"
  let tables ← registryTables registryValue.value
  unless tables.length == Routines.registry.length do
    throwError "Routines.registry: could not read every entry's table"
  let symbols := Routines.registry.map (·.symbol)
  unless symbols.Nodup do
    throwError "Routines.registry: duplicate symbols"
  for (routine, (table, images)) in Routines.registry.zip tables do
    let (computed, program) ← checkContract routine table images
    requireApproval routine computed approved
    IO.println s!"{routine.symbol}: {routine.correctness} proves the approved statement \
      {routine.statement}; nonvacuity and input coverage checked"
    IO.println (← stackReport routine program)
  for entry in approved do
    unless symbols.contains entry.symbol do
      throwError "{approvedPath} approves {entry.symbol}, which no registered routine uses"

/-! ## Linked code -/

-- The global functions that the `routines` object defines.
def exportedFunctions (object : String) : IO (List String) := do
  let output ← IO.Process.run { cmd := "nm", args := #["--defined-only", "-g", object] }
  return (output.splitOn "\n").map columns |>.filterMap fun
    | [_, kind, name] => if kind == "T" || kind == "W" then some name else none
    | _ => none

def checkObject (object : String) : IO Unit := do
  let functions ← exportedFunctions object
  for name in functions do
    unless Routines.registry.any (·.symbol == name) do
      throw (IO.userError s!"`{name}` is not verified yet: the routines object exports it, but \
        no entry in `proof/Routines.lean` registers its proof")
  for routine in Routines.registry do
    unless functions.contains routine.symbol do
      throw (IO.userError s!"the registry lists `{routine.symbol}`, which the routines object \
        does not export")
  if Routines.registry.isEmpty then
    throw (IO.userError "no routine is registered in `proof/Routines.lean`, so there is nothing \
      to verify")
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
  let result ← IO.Process.output { cmd := "python3", args := #["infrastructure/scripts/corrupt_elf.py"] ++ arguments }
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
  expectUnsupported "a system instruction" "system call (ecall)"
    [(0x00000073, .ECALL ()), ret]
  expectUnsupported "an add word labeled sub" "different Sail AST"
    [(add.1, .RTYPE (RV32.reg 10, RV32.reg 11, RV32.reg 10, .SUB)), ret]
  -- Use deliberately untrusted ASTs to exercise the word-based boundary.
  expectUnsupported "csrrw" "CSR" [(0x300110f3, add.2), ret]
  expectUnsupported "fence" "memory fence" [(0x0ff0000f, add.2), ret]
  expectUnsupported "amoadd.w" "atomic" [(0x003120af, add.2), ret]
  expectUnsupported "fadd.s" "floating-point" [(0x003100d3, add.2), ret]
  expectUnsupported "a compressed nop" "compressed" [(0x00000001, add.2), ret]
  expectUnsupported "an indirect call through a5" "indirect jump"
    [(0x000780e7, .JALR (0, RV32.reg 15, RV32.reg 1)), ret]
  expectUnsupported "unimp labeled as an ordinary instruction" "one of the 45 supported"
    [(RV32.trapWord, add.2), ret]
  match transfers (synthetic [(RV32.trapWord, .ILLEGAL RV32.trapWord)]) with
  | .ok [] => IO.println "self-test: the canonical unimp trap entry is accepted"
  | _ => throw (IO.userError "self-test: the canonical unimp trap entry was not accepted")
  expectUnsupported "a branch into a call pair" "middle of a call pair"
    [(0x00005463, .BTYPE (8, RV32.reg 0, RV32.reg 0, .BGE)),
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
      (executors (routine.images.flatMap fun (_, _, code) => code)).flatMap
        (fun root => ["--root", root.toString]) ++
      allowedAxioms.flatMap fun name => ["--allow", name]
  return arguments

/-! ## Entry points -/

-- A copy of `executable` with the compressed-instruction flag set must be
-- rejected for that reason.
def rejectCompressed (executable scratch : String) : IO Unit := do
  let corrupted := s!"{scratch}/executable-rvc.elf"
  corrupt #["rvc", executable, corrupted]
  expectRejection corrupted "EF_RISCV_RVC is set" (verifyUncompressed corrupted)

def checkUncompressed (executable scratch : String) : IO Unit := do
  verifyUncompressed executable
  rejectCompressed executable scratch

-- Keep diagnostics on Lean's normal output, and send timings separately to
-- the recipe. A thrown check is timed before the original error propagates.
def timedStage (scratch stage : String) (check : CoreM Unit) : CoreM Unit := do
  let start ← IO.monoMsNow
  let record (status : String) := do
    let elapsed := (← IO.monoMsNow) - start
    IO.FS.writeFile s!"{scratch}/{stage}.timing" s!"{status} {elapsed}\n"
  try check catch error =>
    record "FAIL"
    throw error
  record "PASS"

def checkLinkedBytes (object executable : String) : IO Unit := do
  checkObject object
  for routine in Routines.registry do
    verifyRoutine executable routine
  verifyUncompressed executable

-- Prepare the executed-instruction audit's inputs after all negative checks pass.
def checkerSelfTests (executable scratch : String) : CoreM Unit := do
  selfTests
  rejectCompressed executable scratch
  for routine in Routines.registry do
    for ((symbol, _, _), index) in routine.images.zipIdx do
      let corrupted := s!"{scratch}/executable-{routine.symbol}-{index}.elf"
      corrupt #["flip", executable, symbol, corrupted]
      expectRejection s!"changed bytes in {symbol}" "bytes differ from the Lean proof"
        (verifyRoutine corrupted routine)
  IO.FS.writeFile s!"{scratch}/axiom-path-arguments" ("\n".intercalate (← axiomPathArguments) ++ "\n")

/-- `object` is the compiled `routines` object, `executable` the QEMU
executable that links it, and `scratch` receives corrupted copies and the
axiom-path arguments. -/
def run (object executable scratch : String) : CoreM Unit := do
  IO.FS.createDirAll scratch
  timedStage scratch "statements" checkStatements
  timedStage scratch "linked-bytes" (checkLinkedBytes object executable)
  timedStage scratch "self-tests" (checkerSelfTests executable scratch)

/-- The infrastructure checks that need no proved routine: the fail-closed
self-tests, the compressed-instruction check and its rejection of a corrupted
copy, and a list of the exported functions with no registered proof.
Verifies no routine. -/
def setup (object executable scratch : String) : IO Unit := do
  selfTests
  IO.FS.createDirAll scratch
  checkUncompressed executable scratch
  let unproved := (← exportedFunctions object).filter fun name =>
    !Routines.registry.any (·.symbol == name)
  IO.println "setup: the proof infrastructure builds and passes its checks."
  if unproved.isEmpty then
    IO.println "setup: every exported routine has a registered proof; `just prove` verifies them."
  else
    IO.println s!"setup: not verified yet: {", ".intercalate unproved}. \
      `just prove` fails until each has an approved statement and a proof."

end RoutineChecks
