/-! Regression tests for the approval of composition statements, assembled and
run by `test_composition_approval.sh`, which compiles the fixture modules
`Routines.Composition.CheckerFixture` and `...CheckerFixtureBase` outside the
project. The same commands run on every variant of the fixture. -/

namespace CompositionChecksTest

def fixture : CompositionStatement where
  name := "checker_fixture"
  statement := `Routines.Composition.CheckerFixture.Registered
  theoremName := `Routines.CheckerFixture.registered

/-- The fixture's approval record. -/
def record (path : String) : CoreM Unit := do
  let [(_, digest)] := (← RoutineChecks.checkCompositions (fixture :: Routines.compositions)).take 1
    | throwError "the fixture was not checked"
  IO.FS.writeFile path s!"{fixture.name} {fixture.statement} {digest}\n"

/-- The check that `just verify` makes of one statement, with the given record. -/
def verify (path : String) : CoreM Unit := do
  let approved ← match RoutineChecks.parseApproved (← IO.FS.readFile path) with
    | .ok entries => pure entries
    | .error reason => throwError "{reason}"
  let checked ← RoutineChecks.checkCompositions (fixture :: Routines.compositions)
  for (composition, digest) in checked.take 1 do
    RoutineChecks.requireCompositionApproval composition digest approved
  RoutineChecks.rejectOrphans approved [fixture.name]
  IO.println "fixture accepted"

/-- Registry mistakes that need no altered module. -/
def registryCases : CoreM Unit := do
  let check := RoutineChecks.checkCompositions
  let rest := Routines.compositions
  let some routine := Routines.registry.head? | throwError "no routine is registered"
  let reject (what reason : String) (compositions : List CompositionStatement) : CoreM Unit := do
    let failure ← try
        discard (check compositions)
        pure none
      catch error => pure (some (← error.toMessageData.toString))
    let some message := failure | throwError "{what}: accepted, but must be rejected"
    unless (message.splitOn reason).length > 1 do
      throwError "{what}: rejected for an unexpected reason: {message}"
    IO.println s!"{what}: rejected as expected"
  reject "unregistered composition statement" "neither registers nor uses" rest
  reject "name used twice" "a name is used twice" (fixture :: fixture :: rest)
  reject "name of a routine" "a name is used twice"
    ({ fixture with name := routine.symbol } :: rest)
  reject "theorem of another statement" "must prove exactly"
    ({ fixture with theoremName := routine.theoremName } :: rest)
  reject "statement that is not a proof" "must be a theorem"
    ({ fixture with theoremName := fixture.statement } :: rest)
  reject "statement with parameters" "must have type Prop"
    ({ fixture with statement := `Routines.Composition.CheckerFixtureBase.Bounded } :: rest)
  reject "statement outside Routines.Composition" "must be defined under"
    ({ fixture with statement := `Routines.CheckerFixture.Elsewhere,
                    theoremName := `Routines.CheckerFixture.elsewhere } :: rest)
  reject "theorem in place of a statement" "must be a definition"
    ({ fixture with statement := fixture.theoremName } :: rest)

/-- The explicit form of a registered composition has every declaration of this
project that its digest covers. This selects them by module name, apart from the
review. -/
def completeReview : Elab.Command.CommandElabM Unit := do
  let some composition := Routines.compositions.getLast?
    | throwError "the review test requires a registered composition"
  let env ← getEnv
  let images ← Elab.Command.liftCoreM RoutineChecks.linkedImages
  let review ← StatementReview.compositionReview images composition.statement
  Elab.Command.liftCoreM do
    let shown ← (← StatementReviewTest.declarations review).mapM (StatementReviewTest.text · "name")
    let (encoded, _) ← StatementDigest.compositionDeclarations env images [composition.statement] {} #[] {}
    let expected ← encoded.filterMapM fun (constant, _) => do
      let moduleName ← StatementDigest.moduleOf env constant
      let ours := (`Riscfree).isPrefixOf moduleName || (`Routines).isPrefixOf moduleName
      return if ours then some (StatementReview.nameText constant) else none
    unless shown.qsort (· < ·) == expected.qsort (· < ·) do
      throwError "{composition.name}: the review does not have exactly the project's declarations"
    IO.println s!"{composition.name}: the review shows all {shown.size} project declarations"

/-- The review describes the linked images differently exactly when the digest
differs. The specification that the registry gives a symbol is in neither. -/
def describedImages (first second : Name) : CoreM Unit := do
  let env ← getEnv
  let images ← RoutineChecks.linkedImages
  let (encoded, used) ← StatementDigest.compositionDeclarations env images [fixture.statement] {} #[] {}
  let covered := StatementDigest.namesOf encoded
  let some specification := (images.find? (·.1 == first)).bind
      (·.2.find? (covered.contains ·.2)) |>.map (·.2)
    | throwError "the fixture does not use a specification of {first}"
  let change (image : Name) (edit : List (String × Name) → List (String × Name)) : StatementDigest.Images :=
    images.map fun (name, symbols) => (name, if name == image then edit symbols else symbols)
  let compare (what : String) (same : Bool) (left right : StatementDigest.Images) : CoreM Unit := do
    let digest := StatementDigest.computeComposition (symbol := fixture.name) (statement := fixture.statement)
    unless ((← digest left) == (← digest right)) == same do
      throwError "{what}: expected the digest to {if same then "stay" else "change"}"
    let shown (images : StatementDigest.Images) := StatementReview.imageTexts images used covered
    unless (shown left == shown right) == same do
      throwError "{what}: the review and the digest disagree: {shown left} and {shown right}"
  for image in [first, second] do
    compare s!"{image}: renamed routines" false images
      (change image (·.map fun (symbol, spec) => (symbol ++ "_renamed", spec)))
  compare "another registered specification" true images
    (change second (·.map fun (symbol, _) => (symbol, `Unrelated.Spec)))
  -- The statement uses both specifications, so both symbols stay bound.
  compare "exchanged specifications" true
    (change first fun _ => [("one", specification), ("two", fixture.statement)])
    (change first fun _ => [("one", fixture.statement), ("two", specification)])
  IO.println "linked images: the review shows what the digest covers"

/-- The digest binds an image to the routines whose specifications the statement
uses, and to no others, and to all of its routines if it uses none of them. The
fixture uses the specification of the first image's routine, and not the
second's. -/
def boundSymbols (first second : Name) : CoreM Unit := do
  let images ← RoutineChecks.linkedImages
  let digest (images : StatementDigest.Images) :=
    StatementDigest.computeComposition images fixture.name fixture.statement
  let merge (image : Name) : StatementDigest.Images := images.map fun (name, symbols) =>
    (name, if name == image then symbols ++ [("merged_by_the_compiler", `Unrelated.Spec)] else symbols)
  let rename (image : Name) : StatementDigest.Images := images.map fun (name, symbols) =>
    (name, if name == image then symbols.map fun (symbol, spec) => (symbol ++ "_renamed", spec)
      else symbols)
  let original ← digest images
  unless (← digest (merge first)) == original do
    throwError "an unrelated routine in the same image changed the digest"
  if (← digest (rename first)) == original then
    throwError "another routine for the image left the digest unchanged"
  if (← digest (merge second)) == original then
    throwError "another routine in an image without a specification left the digest unchanged"
  IO.println "routines that the compiler merges: bound only where the statement specifies them"

/-- The checks that `just check-specs` and an unregistered review make. -/
def unregistered (path : String) : Elab.Command.CommandElabM Unit := do
  let moduleName := fixture.statement.getPrefix
  let statements ← Elab.Command.liftCoreM do
    StatementDigest.checkCompositionClosures moduleName
    StatementDigest.candidateStatements moduleName
  unless statements == [fixture.statement] do throwError "candidates: {statements}"
  let images ← Elab.Command.liftCoreM StatementDigest.provisionalImages
  let review ← StatementReview.compositionReview images fixture.statement
  IO.FS.writeFile path (toString (← Elab.Command.liftCoreM <|
    StatementReviewTest.field review ["explicit", "images"]))

def composedModules : CoreM Unit := RoutineChecks.checkCompositionImports

def closures (moduleName : Name) : CoreM Unit := StatementDigest.checkCompositionClosures moduleName

/-- The fixture's arguments for the executed-instruction axiom check. -/
def axiomPaths (path : String) : CoreM Unit := do
  IO.FS.writeFile path ("\n".intercalate (← RoutineChecks.compositionAxiomPaths [fixture]) ++ "\n")

/-- The same for the first routine, with other theorems in its certificate. -/
def routineAxiomPaths (path : String) (theoremName decoding : Option Name := none) : CoreM Unit := do
  let some routine := Routines.registry.head? | throwError "no routine is registered"
  let changed := { routine with
    theoremName := theoremName.getD routine.theoremName
    decoding := decoding.getD routine.decoding }
  discard (RoutineChecks.checkCertificate changed (← RoutineChecks.linkedImages).head!.1)
  IO.FS.writeFile path ("\n".intercalate (← RoutineChecks.routineAxiomPaths [changed]) ++ "\n")

/-- The check covers every registered routine, decoding and composition theorem. -/
def axiomPathCoverage : CoreM Unit := do
  if Routines.compositions.isEmpty then
    throwError "the axiom-path test requires a registered composition"
  let arguments ← RoutineChecks.axiomPathArguments
  let groups := (arguments.zip (arguments.drop 2)).filterMap fun (flag, theoremName) =>
    if flag == "--module" then some theoremName else none
  let expected := Routines.registry.map (·.theoremName) ++
    (Routines.registry.map (·.decoding)).eraseDups ++ Routines.compositions.map (·.theoremName)
  unless groups == expected.map (·.toString) do
    throwError "axiom-path groups {groups}, expected {expected}"
  IO.println s!"axiom paths cover {Routines.registry.length} routines and \
    {Routines.compositions.length} compositions"

end CompositionChecksTest
