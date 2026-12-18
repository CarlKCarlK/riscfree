/-!
# Routine checks

`just prove` runs these after `lake build` and after building the QEMU
executable, in several processes that `routine_jobs.sh` starts. Sail's `LeanRV32D` declares a top-level `main`, so this file
cannot be run with `lean --run`; `just prove` combines the registry,
digest checker, and an `#eval` of `runStatements` or `runLinked` on standard input. A failed
check throws, so Lean exits with an error. No proof imports this file, so
editing it rebuilds no proof.

`just setup` evaluates `RoutineChecks.setup` instead, which checks only the
infrastructure and lists the exported functions that are not yet proved. It
never reports a routine as verified.

Every intended export and every retained global routine must register a
checked fixed-address image and a kernel theorem of exactly
`VerifiedCall` or `IncorrectCall` for that image
and its reviewed behavior. Correctness includes an inhabited domain and
typed coverage. Incorrectness rules out every implementation stack bound.
Every registered composition statement needs an approval and a theorem proving
exactly it, and every composition statement must be registered or used by one
that is.
The checker independently compares code, helper transfers, constant data,
and load mappings against the ELF and exercises corrupted copies.
-/

open Lean Riscfree LeanRV32D.Functions RV32IM

namespace RoutineChecks

def approvedPath : System.FilePath := "proof/Routines/approved-statements.txt"

/-! ## Statements -/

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

-- Extract the certificate input from the same literal registry evaluated by
-- the ELF checker. A separately named proof table cannot override this image.
partial def registryImages (value : Expr) : CoreM (List Name) := do
  match value.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, entry, rest]) =>
    let (``FixedRoutine.mk, #[_, image, _, _, _, _]) := entry.consumeMData.getAppFnArgs
      | throwError "Routines.registry must contain FixedRoutine literals"
    let .const name _ := image.consumeMData
      | throwError "Routines.registry: each image must name an ExecutableImage definition"
    return name :: (← registryImages rest)
  | _ => throwError "Routines.registry must be a literal list"

inductive Certificate where
  | correct (stack : Nat)
  | incorrect

def checkCertificate (routine : FixedRoutine) (image : Name) : CoreM Certificate := do
  let env ← getEnv
  let some (.thmInfo certificate) := env.find? routine.theoremName
    | throwError "{routine.theoremName} must be a theorem"
  let (statement, checkedImage, kind) ←
    match certificate.type.consumeMData.getAppFnArgs with
    | (``RV32.VerifiedCall, #[_, _, statement, checkedImage, stack]) => do
      let some stack := stack.consumeMData.nat? <|> stack.consumeMData.rawNatLit?
        | throwError "{routine.theoremName}: the proven stack bound must be a natural-number literal"
      pure (statement, checkedImage, Certificate.correct stack)
    | (``RV32.IncorrectCall, #[arguments, input, statement, checkedImage]) => do
      -- The approval digest already commits to VerifiedCall. Check the
      -- refutation against it directly so the new wrapper needs no reapproval.
      let verified := mkAppN (mkConst ``RV32.VerifiedCall) #[arguments, input, statement, checkedImage, .bvar 0]
      let expected := mkForall `stackBytes .default (mkConst ``Nat) (mkApp (mkConst ``Not) verified)
      unless ← Meta.MetaM.run' (Meta.isDefEq certificate.type expected) do
        throwError "{routine.theoremName} must rule out VerifiedCall at every stack requirement"
      pure (statement, checkedImage, Certificate.incorrect)
    | _ => throwError "{routine.theoremName} must prove VerifiedCall or IncorrectCall for the registered specification and image"
  unless statement.consumeMData == mkConst routine.statement &&
      checkedImage.consumeMData == mkConst image do
    throwError "{routine.theoremName} must use exactly the registered specification and image"
  let some (.thmInfo decoding) := env.find? routine.decoding
    | throwError "{routine.decoding} must be a theorem"
  let expected := mkApp (mkConst ``RV32.ProgramDecodes)
    (mkApp (mkConst ``RV32.ExecutableImage.program) (mkConst image))
  unless ← Meta.MetaM.run' (Meta.isDefEq decoding.type expected) do
    throwError "{routine.decoding} must decode exactly the registered image"
  return kind

def requireRecorded (symbol : String) (statement : Name) (computed instruction : String)
    (approved : List Approval) : CoreM Unit := do
  let some recorded := approved.find? (fun entry => entry.symbol == symbol)
    | throwError "{symbol} has no approved digest. {instruction} (digest {computed})."
  unless recorded.statement == statement && recorded.digest == computed do
    throwError "{symbol}: the approved statement or digest differs (approved \
      {recorded.statement} {recorded.digest}, now {statement} {computed})."

def requireApproval (routine : FixedRoutine) (computed : String) (approved : List Approval) : CoreM Unit :=
  requireRecorded routine.symbol routine.statement computed s!"A reviewer must read the behavioral \
    statement and input coverage and run `just approve-statement {routine.symbol} \
    {routine.statement}`" approved

def requireCompositionApproval (composition : CompositionStatement) (computed : String)
    (approved : List Approval) : CoreM Unit :=
  requireRecorded composition.name composition.statement computed s!"A reviewer must read the \
    composition statement and run `just approve-statement {composition.name}`" approved

def checkedRegistry : CoreM (List (FixedRoutine × Certificate)) := do
  let env ← getEnv
  let some (.defnInfo registry) := env.find? ``Routines.registry
    | throwError "Routines.registry must be a definition"
  let images ← registryImages registry.value
  unless images.length == Routines.registry.length do
    throwError "Routines.registry: could not read every entry's image"
  unless (Routines.registry.map (·.symbol)).Nodup do
    throwError "Routines.registry: duplicate symbols"
  (Routines.registry.zip images).mapM fun (routine, image) => do
    return (routine, ← checkCertificate routine image)

/-- The registered images, each with the symbols registered with it and their
specifications. -/
def linkedImages : CoreM StatementDigest.Images := do
  let some (.defnInfo registry) := (← getEnv).find? ``Routines.registry
    | throwError "Routines.registry must be a definition"
  let entries := (← registryImages registry.value).zip
    (Routines.registry.map fun routine => (routine.symbol, routine.statement))
  return (entries.map (·.1)).eraseDups.map fun image =>
    (image, ((entries.filter (·.1 == image)).map (·.2)).mergeSort fun left right => left.1 ≤ right.1)

/-- The theorem of a registered composition statement proves exactly it. -/
def checkCompositionProof (composition : CompositionStatement) : CoreM Unit := do
  let env ← getEnv
  StatementDigest.propositionType env composition.statement
  let some (.thmInfo certificate) := env.find? composition.theoremName
    | throwError "{composition.theoremName} must be a theorem"
  unless certificate.levelParams.isEmpty do
    throwError "{composition.theoremName}: unexpected universe parameters"
  unless certificate.type.consumeMData == mkConst composition.statement do
    throwError "{composition.theoremName} must prove exactly {composition.statement}"

/-- Check every registered composition statement's proof, and that no
composition statement escapes review. Returns each with its digest. -/
def checkCompositions (compositions : List CompositionStatement)
    (encodings : Option StatementDigest.Encodings := none) :
    CoreM (List (CompositionStatement × String)) := do
  let names := Routines.registry.map (·.symbol) ++ compositions.map (·.name)
  unless names.Nodup do
    throwError "Routines.compositions: a name is used twice, or is also a routine's symbol"
  let images ← linkedImages
  let encodings ← encodings.getDM StatementDigest.newEncodings
  let checked ← compositions.mapM fun composition => do
    checkCompositionProof composition
    return (composition, ← StatementDigest.computeComposition images composition.name
      composition.statement encodings)
  StatementDigest.rejectStatedTheorems
  let uncovered ← StatementDigest.uncoveredStatements images (compositions.map (·.statement))
    encodings
  unless uncovered.isEmpty do
    throwError "composition statements that Routines.compositions neither registers nor uses: \
      {", ".intercalate (uncovered.toList.map (·.toString))}"
  return checked

/-- Every file under `proof/Routines/Composition` is part of the build that the
registry imports, so `uncoveredStatements` sees its statements. That check looks
only there, so a module `Routines.Composition` itself is refused. -/
def checkCompositionImports : CoreM Unit := do
  let env ← getEnv
  if env.header.moduleNames.contains `Routines.Composition ||
      (← System.FilePath.pathExists "proof/Routines/Composition.lean") then
    throwError "proof/Routines/Composition.lean: put composition statements in a module under \
      proof/Routines/Composition, where the checker looks for them"
  let root : System.FilePath := "proof/Routines/Composition"
  unless ← root.pathExists do return
  for path in ← root.walkDir do
    if path.extension == some "lean" then
      let parts := (path.withExtension "").components.drop 1
      let moduleName := parts.foldl (fun name part => Name.str name part) .anonymous
      unless env.header.moduleNames.contains moduleName do
        throwError "{path}: proof/Routines.lean does not import this composition module, \
          so its statements would escape approval"

/-- The registered statement and its digest, for a routine's symbol or a
composition's name. -/
def registered (symbol : String) (encodings : Option StatementDigest.Encodings := none) :
    CoreM (Name × String) := do
  if let [composition] := Routines.compositions.filter (·.name == symbol) then
    return (composition.statement,
      ← StatementDigest.computeComposition (← linkedImages) symbol composition.statement encodings)
  let [routine] := Routines.registry.filter (·.symbol == symbol)
    | throwError "expected one registry entry for {symbol}; \
        pass the specification module or .lean path explicitly"
  return (routine.statement, ← StatementDigest.compute symbol routine.statement encodings)

/-- Every approval names a registered routine or composition. -/
def rejectOrphans (approved : List Approval) (registered : List String) : CoreM Unit := do
  for entry in approved do
    unless registered.contains entry.symbol do
      throwError "{approvedPath} approves {entry.symbol}, which no registered routine or composition uses"

def checkStatements (encodings : Option StatementDigest.Encodings := none) :
    CoreM (List String) := do
  let text ← IO.FS.readFile approvedPath
  let approved ← match parseApproved text with
    | .ok entries => pure entries
    | .error reason => throwError "{reason}"
  let mut incorrect := []
  for (routine, kind) in ← checkedRegistry do
    requireApproval routine
      (← StatementDigest.compute routine.symbol routine.statement encodings) approved
    match kind with
    | .correct stack =>
      IO.println s!"{routine.symbol}: {routine.theoremName}; typed coverage checked, \
        proven stack requirement {stack} bytes"
    | .incorrect => incorrect := routine.symbol :: incorrect
  checkCompositionImports
  for (composition, digest) in ← checkCompositions Routines.compositions encodings do
    requireCompositionApproval composition digest approved
    IO.println s!"{composition.name}: {composition.theoremName}; composition statement approved"
  rejectOrphans approved
    (Routines.registry.map (·.symbol) ++ Routines.compositions.map (·.name))
  return incorrect.reverse

/-! ## Linked code -/

-- The global functions that the `routines` object defines.
def exportedFunctions (object : String) : IO (List String) := do
  let output ← IO.Process.run { cmd := "nm", args := #["--defined-only", "-g", object] }
  return (output.splitOn "\n").map columns |>.filterMap fun
    | [_, kind, name] => if kind == "T" || kind == "W" then some name else none
    | _ => none

-- Under the starter's stable-symbol ABI, Rust's mangling is reserved for
-- compiler symbols. Even a Rust-mangled symbol still needs checking if the
-- executable defines it, including when the linker makes it local.
def verificationExports (functions : List String) (executable : String) : IO (List String) := do
  let output ← IO.Process.run { cmd := "nm", args := #["--defined-only", "--format=posix", executable] }
  let linked := (output.splitOn "\n").filterMap fun line => (columns line).head?
  functions.filterM fun name => do
    if linked.contains name || !(name.startsWith "_R" || name.startsWith "_ZN") then
      return true
    let demangled ← IO.Process.run { cmd := "c++filt", args := #["--format=rust", "--", name] }
    return demangled.trimAscii.toString == name

def checkObject (object executable : String) : IO Unit := do
  let functions ← exportedFunctions object
  let required ← verificationExports functions executable
  for name in required do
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
  let discarded := functions.length - required.length
  IO.println s!"{object}: {required.length} required exports registered, {discarded} discarded Rust helper symbols"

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
  StatementDigest.exclusionSelfTest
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

/-- One group of axiom-path arguments. The search starts from the theorem, so it
covers the proof as well as the statement, and from the executors of the
instructions that `routines` run. -/
def axiomPathGroup (theoremName : Name) (routines : List FixedRoutine) : CoreM (List String) := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? theoremName
    | throwError "{theoremName} is not imported"
  let module := env.header.moduleNames[index.toNat]!
  let roots := theoremName :: executors
    (routines.flatMap fun routine => routine.linked.images.flatMap fun (_, _, code) => code)
  return ["--module", module.toString, theoremName.toString,
      "--block", "LeanRV32D.Functions.execute"] ++
    roots.flatMap (fun root => ["--root", root.toString]) ++
    allowedAxioms.flatMap fun name => ["--allow", name]

/-- A routine's certificate has two theorems: its correctness and the decoding of
its image. The first need not use the second, so each has a group of its own.
Routines that share an image may share its decoding theorem. -/
def routineAxiomPaths (routines : List FixedRoutine) : CoreM (List String) := do
  let certificates ← routines.mapM fun routine => axiomPathGroup routine.theoremName [routine]
  let decodings ← (routines.map (·.decoding)).eraseDups.mapM (axiomPathGroup · [])
  return (certificates ++ decodings).flatten

/-- A composition theorem is held to the same axioms as a routine's: composing
proven calls needs no axiom that the calls do not. Its execution path is that of
every registered routine whose linked image its statement uses. -/
def compositionAxiomPaths (compositions : List CompositionStatement)
    (encodings : Option StatementDigest.Encodings := none) : CoreM (List String) := do
  let env ← getEnv
  let images ← linkedImages
  return (← compositions.mapM fun composition => do
    let (_, used) ← StatementDigest.compositionDeclarations env images [composition.statement]
      {} #[] {} encodings
    let symbols := (images.filter (used.contains ·.1)).flatMap (·.2) |>.map (·.1)
    axiomPathGroup composition.theoremName
      (Routines.registry.filter (symbols.contains ·.symbol))).flatten

def axiomPathArguments (encodings : Option StatementDigest.Encodings := none) :
    CoreM (List String) :=
  return (← routineAxiomPaths Routines.registry) ++
    (← compositionAxiomPaths Routines.compositions encodings)

/-- Write the arguments of the executed-instruction audit. -/
def writeAxiomPathArguments (scratch : String) : CoreM Unit := do
  let encodings ← StatementDigest.newEncodings
  IO.FS.writeFile s!"{scratch}/axiom-path-arguments"
    ("\n".intercalate (← axiomPathArguments encodings) ++ "\n")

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
def timedStage {α : Type} (scratch stage : String) (check : CoreM α) : CoreM α := do
  let start ← IO.monoMsNow
  let record (status : String) := do
    let elapsed := (← IO.monoMsNow) - start
    IO.FS.writeFile s!"{scratch}/{stage}.timing" s!"{status} {elapsed}\n"
  let result ← try check catch error =>
    record "FAIL"
    throw error
  record "PASS"
  return result

/-- The checks of the whole executable, then those of each registered routine. -/
def checkExports (object executable : String) : IO Unit := do
  checkObject object executable
  verifyUncompressed executable

def checkLinkedRoutines (executable : String) (routines : List FixedRoutine) : IO Unit := do
  for routine in routines do
    verifyFixedRoutine executable routine

def checkLinkedBytes (object executable : String) : IO Unit := do
  checkExports object executable
  checkLinkedRoutines executable Routines.registry

/-- The self-tests that corrupt the executable, for each of `routines`. -/
def linkedSelfTests (executable scratch : String) (routines : List FixedRoutine) : IO Unit := do
  let movedText := s!"{scratch}/executable-text-mapping.elf"
  corrupt #["move-text-load", executable, movedText]
  let wxeLoad := s!"{scratch}/executable-wxe-load.elf"
  corrupt #["wxe-load", executable, wxeLoad]
  let roLoadRw := s!"{scratch}/executable-ro-load-rw.elf"
  corrupt #["ro-load-rw", executable, roLoadRw]
  let overlapLoad := s!"{scratch}/executable-overlap-load.elf"
  corrupt #["overlap-load", executable, overlapLoad]
  let relroElf := s!"{scratch}/executable-relro.elf"
  corrupt #["relro", executable, relroElf]
  for routine in routines do
    expectRejection "changed executable segment file offset" "ELF LOAD mapping"
      (verifyFixedRoutine movedText routine)
    expectRejection "writable and executable LOAD segment" "both writable and executable"
      (verifyFixedRoutine wxeLoad routine)
    expectRejection "read-only section in writable LOAD segment" "overlaps writable static LOAD segment"
      (verifyFixedRoutine roLoadRw routine)
    expectRejection "overlapping ELF LOAD segments" "overlapping ELF LOAD segments"
      (verifyFixedRoutine overlapLoad routine)
    expectRejection "PT_GNU_RELRO program header" "without dynamic or RELRO segments"
      (verifyFixedRoutine relroElf routine)
    for ((symbol, _, _), index) in routine.linked.images.zipIdx do
      let corrupted := s!"{scratch}/executable-{routine.symbol}-{index}.elf"
      corrupt #["flip", executable, symbol, corrupted]
      expectRejection s!"changed bytes in {symbol}" "bytes differ from the Lean proof"
        (verifyFixedRoutine corrupted routine)
    let shifted := { routine with image := { routine.image with entry := routine.image.entry + 4 } }
    expectRejection "changed proof entry" "fixed entry address differs"
      (verifyFixedRoutine executable shifted)
    let missingRanges := { routine with image := { routine.image with reserved := [] } }
    expectRejection "missing protected load ranges" "protected load ranges differ"
      (verifyFixedRoutine executable missingRanges)
    let bogusStatic := { routine with image := { routine.image with writableStatic := [⟨0x80009000, 4⟩] } }
    expectRejection "mismatched writable static load ranges" "writable static load ranges differ"
      (verifyFixedRoutine executable bogusStatic)
    if let some data := routine.image.constants then
      let movedPool := { routine with image := { routine.image with
        constants := some { data with address := data.address + 4 } } }
      expectRejection "changed proof pool address" "fixed constant address differs"
        (verifyFixedRoutine executable movedPool)
    if let some (_, offset, _) ← constantSection executable then
      let elf ← IO.FS.readBinFile executable
      let corrupted := s!"{scratch}/executable-{routine.symbol}-constant.elf"
      IO.FS.writeBinFile corrupted (elf.set! offset (elf[offset]! ^^^ 1))
      expectRejection "changed constant bytes" "linked constant bytes differ"
        (verifyFixedRoutine corrupted routine)

def checkerSelfTests (executable scratch : String) : IO Unit := do
  selfTests
  rejectCompressed executable scratch
  linkedSelfTests executable scratch Routines.registry

/-- The symbols, one to a line. -/
def symbolLines (symbols : List String) : String := String.join (symbols.map (· ++ "\n"))

/-! The checks of the statements and of the linked code are independent, and so
are those of any two routines. They run as several processes: each subprocess
that this one starts costs about 0.1 s, because the operating system copies
its thousands of `.olean` mappings, and only separate processes escape that.

Every process reads the same registry. The statement process writes the
registry's symbols, and each linked-code process those it has checked, after all
of its checks pass. `routine_jobs.sh` requires the two lists to be the same. -/

/-- The checks of the statements. `scratch` receives the symbols that the linked
code checks must cover, and the routines proven incorrect. -/
def runStatements (scratch : String) : CoreM Unit := do
  let encodings ← StatementDigest.newEncodings
  let incorrect ← timedStage scratch "statements" (checkStatements encodings)
  IO.FS.writeFile s!"{scratch}/counterexamples" (symbolLines incorrect)
  IO.FS.writeFile s!"{scratch}/registered-routines" (symbolLines (Routines.registry.map (·.symbol)))

/-- The checks of the linked code of every `count`-th routine from `index`.
`object` is the compiled `routines` object, `executable` the QEMU executable that
links it, and `scratch`, which no other process may use, receives corrupted copies. -/
def runLinked (object executable scratch : String) (index count : Nat) : CoreM Unit := do
  unless index < count do throwError "linked-code process {index} of {count}"
  let routines := (Routines.registry.zipIdx.filter (·.2 % count == index)).map (·.1)
  timedStage scratch "linked-bytes" do
    -- The first process also makes the checks that belong to no routine.
    if index == 0 then checkExports object executable
    checkLinkedRoutines executable routines
  timedStage scratch "self-tests" do
    if index == 0 then
      selfTests
      rejectCompressed executable scratch
    linkedSelfTests executable scratch routines
  IO.FS.writeFile s!"{scratch}/checked-routines" (symbolLines (routines.map (·.symbol)))

/-- The infrastructure checks that need no proved routine: the fail-closed
self-tests, the compressed-instruction check and its rejection of a corrupted
copy, and a list of the exported functions with no registered proof.
Verifies no routine. -/
def setup (object executable scratch : String) : IO Unit := do
  selfTests
  IO.FS.createDirAll scratch
  checkUncompressed executable scratch
  let unproved := (← verificationExports (← exportedFunctions object) executable).filter fun name =>
    !Routines.registry.any (·.symbol == name)
  IO.println "setup: the proof infrastructure builds and passes its checks."
  if unproved.isEmpty then
    IO.println "setup: every exported routine has a registered certificate."
  else
    IO.println s!"setup: not verified yet: {", ".intercalate unproved}. \
      `just prove` fails until each has an approved statement and a proof."

end RoutineChecks
