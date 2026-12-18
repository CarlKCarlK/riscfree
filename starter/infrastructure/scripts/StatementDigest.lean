import Lean
import Riscfree.RV32.CallContract

/-!
# Approval digest format

The versioned stream consists of UTF-8 atoms, each prefixed by its decimal
byte length and a colon. Tags and collection lengths distinguish the kernel
constructors and list boundaries. Names keep their string and numeric parts
separate. Expressions omit binder labels and elaborator metadata, which
carry no kernel meaning. Theorems contribute their types, since proof
identity cannot change a proposition. Definitions, opaque values, and
inductive reduction rules contribute their bodies.

Declarations are serialized by structural name in a deterministic order.
The digest also commits to the routine symbol and to the semantic toolchain
and dependency pins.
-/

open Lean

namespace StatementDigest

-- The map records each dependency and reuses its framed name when it occurs
-- again in this declaration. Every occurrence still contributes its bytes.
abbrev Dependencies := Std.HashMap Name String
abbrev Encode := StateT (String × Dependencies) (Except String)

@[inline] def framed (value : String) : String :=
  toString value.utf8ByteSize ++ ":" ++ value

@[inline] def emit (encoded : String) : Encode Unit :=
  modify fun (stream, dependencies) => (stream ++ encoded, dependencies)

@[inline] def atom (value : String) : Encode Unit := emit (framed value)

@[inline] def number (value : Nat) : Encode Unit := atom (toString value)

@[inline] def flag (value : Bool) : Encode Unit := atom (if value then "1" else "0")

@[inline] def sequence (encode : α → Encode Unit) (values : List α) : Encode Unit := do
  number values.length
  values.forM encode

def encodedName : Name → String
  | .anonymous => framed "anonymous"
  | .str parent suffix => framed "str" ++ encodedName parent ++ framed suffix
  | .num parent suffix => framed "num" ++ encodedName parent ++ framed (toString suffix)

@[inline] def name (constant : Name) : Encode Unit := emit (encodedName constant)

@[inline] def dependency (constant : Name) : Encode Unit :=
  modify fun (stream, dependencies) =>
    match dependencies[constant]? with
    | some encoded => (stream ++ encoded, dependencies)
    | none =>
      let encoded := encodedName constant
      (stream ++ encoded, dependencies.insert constant encoded)

def level : Level → Encode Unit
  | .zero => atom "zero"
  | .succ predecessor => atom "succ" *> level predecessor
  | .max left right => atom "max" *> level left *> level right
  | .imax left right => atom "imax" *> level left *> level right
  | .param parameter => atom "param" *> name parameter
  | .mvar _ => throw "unresolved universe metavariable"

@[inline] def binder : BinderInfo → Encode Unit
  | .default => atom "explicit"
  | .implicit => atom "implicit"
  | .strictImplicit => atom "strictImplicit"
  | .instImplicit => atom "instance"

partial def expression : Expr → Encode Unit
  | .bvar index => atom "bvar" *> number index
  | .fvar _ => throw "free variable in a declaration"
  | .mvar _ => throw "unresolved expression metavariable"
  | .sort sortLevel => atom "sort" *> level sortLevel
  | .const constant universes => atom "const" *> dependency constant *> sequence level universes
  | .app function argument => atom "app" *> expression function *> expression argument
  | .lam _ domain body info => atom "lambda" *> binder info *> expression domain *> expression body
  | .forallE _ domain body info => atom "forall" *> binder info *> expression domain *> expression body
  | .letE _ type value body nondependent =>
    atom "let" *> flag nondependent *> expression type *> expression value *> expression body
  | .lit (.natVal value) => atom "nat" *> number value
  | .lit (.strVal value) => atom "string" *> atom value
  | .mdata _ body => expression body
  | .proj structureName index value =>
    atom "projection" *> dependency structureName *> number index *> expression value

def declaration (info : ConstantInfo) : Encode Unit := do
  name info.name
  sequence name info.levelParams
  expression info.type
  match info with
  | .axiomInfo value => atom "axiom" *> flag value.isUnsafe
  | .thmInfo _ => atom "theorem"
  | .opaqueInfo value => atom "opaque" *> flag value.isUnsafe *> expression value.value
  | .defnInfo value =>
    atom "definition"
    atom (match value.safety with | .safe => "safe" | .partial => "partial" | .unsafe => "unsafe")
    atom (match value.hints with | .abbrev => "abbrev" | .opaque => "opaque" | .regular _ => "regular")
    expression value.value
  | .quotInfo value =>
    atom (match value.kind with | .type => "quot" | .ctor => "quot.mk" | .lift => "quot.lift" | .ind => "quot.ind")
  | .inductInfo value =>
    atom "inductive"
    number value.numParams
    number value.numIndices
    sequence dependency value.all
    sequence dependency value.ctors
    number value.numNested
    flag value.isRec
    flag value.isUnsafe
    flag value.isReflexive
  | .ctorInfo value =>
    atom "constructor"
    dependency value.induct
    number value.cidx
    number value.numParams
    number value.numFields
    flag value.isUnsafe
  | .recInfo value =>
    atom "recursor"
    sequence dependency value.all
    number value.numParams
    number value.numIndices
    number value.numMotives
    number value.numMinors
    flag value.k
    flag value.isUnsafe
    sequence (fun rule =>
      dependency rule.ctor *> number rule.nfields *> expression rule.rhs) value.rules

def moduleOf (env : Environment) (constant : Name) : CoreM Name := do
  let some index := env.getModuleIdxFor? constant
    | throwError "approval dependency {constant} is not an imported declaration"
  return env.header.modules[index.toNat]!.module

/-- Module prefixes outside every approval closure: machine-code certificates
for compiler helpers (`Helpers`), proof-only lemma libraries (`Memory`), and
helper experiments (`HelperExperiments`). Statements may use the byte-memory
models in `Riscfree.Memory.Model`, but never a certificate or a lemma about
them. -/
def excludedPrefixes : List Name := [`Helpers, `Memory, `HelperExperiments]

/-- The excluded prefix that contains `moduleName`, if any. -/
def excludedPrefix? (moduleName : Name) : Option Name :=
  excludedPrefixes.find? (·.isPrefixOf moduleName)

/-- Name-level self-test of the closure exclusion: each excluded family is
rejected, and the shared infrastructure, the models and the specification's
own module are not. Throws on any disagreement. -/
def exclusionSelfTest : IO Unit := do
  let rejected := [`Helpers.Memmove.Certificate, `Helpers.Memmove.Code, `Memory.Move,
    `Memory.RV32Words, `HelperExperiments.ClosureProbe]
  let accepted := [`Riscfree.Memory.Model, `Riscfree.RV32.CallContract, `Riscfree.Spec.Shared,
    `Routines.Popcount128.Spec, `HelpersExtra, `MemoryLayout]
  for moduleName in rejected do
    if (excludedPrefix? moduleName).isNone then
      throw (IO.userError s!"self-test: {moduleName} entered an approval closure, but must be excluded")
  for moduleName in accepted do
    if let some family := excludedPrefix? moduleName then
      throw (IO.userError s!"self-test: {moduleName} was excluded as {family}, but is allowed")
  IO.println "self-test: helper certificates and lemma libraries are excluded from approval closures"

-- A specification module and its shared dependencies cannot import other
-- routine modules, even when the imported implementation is unused, or any
-- module outside every approval closure.
partial def checkImports (env : Environment) (specModule : Name) (pending : List Name)
    (seen : NameSet) : CoreM Unit := do
  match pending with
  | [] => pure ()
  | current :: rest =>
    if seen.contains current then
      checkImports env specModule rest seen
    else
      if current != specModule && (`Routines).isPrefixOf current then
        throwError "{specModule} imports routine implementation module {current}"
      if let some family := excludedPrefix? current then
        throwError "{specModule} imports {current}, which is outside every approval closure ({family})"
      let some index := env.getModuleIdx? current
        | throwError "approval module {current} is not imported"
      let imports := env.header.moduleData[index.toNat]!.imports.toList.map (·.module)
      checkImports env specModule (imports ++ rest) (seen.insert current)

/-- Encodings made so far in this process, each with the dependencies in the
order in which a closure visits them. Closures share most of their
declarations, so checking many statements with one table encodes each
declaration once.

This reuses a computation, never a verdict. An encoding depends only on the
imported declaration, which cannot change within a process. Every statement
still walks its whole closure, applies its own module rules to every constant
in it, and hashes every byte. -/
abbrev Encodings := IO.Ref (Std.HashMap Name (String × List Name))

def newEncodings : BaseIO Encodings := IO.mkRef {}

def encode (constant : Name) (info : ConstantInfo) (encodings : Option Encodings) :
    CoreM (String × List Name) := do
  if let some table := encodings then
    if let some known := (← table.get)[constant]? then return known
  match (declaration info).run ("", {}) with
  | .error reason => throwError "cannot encode {constant}: {reason}"
  | .ok ((), (stream, dependencies)) =>
    let made := (stream, (dependencies.keysArray.qsort Name.quickLt).toList)
    if let some table := encodings then table.modify (·.insert constant made)
    return made

partial def declarations (env : Environment) (specModule : Name) (pending : List Name)
    (seen : NameSet) (encoded : Array (Name × String)) (encodings : Option Encodings := none) :
    CoreM (Array (Name × String)) := do
  match pending with
  | [] => return encoded
  | constant :: rest =>
    if seen.contains constant then
      declarations env specModule rest seen encoded encodings
    else
      let moduleName ← moduleOf env constant
      if moduleName != specModule && (`Routines).isPrefixOf moduleName then
        throwError "{specModule} depends on {constant} from routine implementation module {moduleName}"
      if let some family := excludedPrefix? moduleName then
        throwError "{specModule} depends on {constant} from {moduleName}, which is outside every \
          approval closure ({family})"
      let some info := env.find? constant
        | throwError "approval dependency {constant} is missing"
      let (stream, dependencies) ← encode constant info encodings
      declarations env specModule (dependencies ++ rest) (seen.insert constant)
        (encoded.push (constant, stream)) encodings

def sha256 (input : String) : IO String :=
  IO.Process.run { cmd := "python3", args := #["-c",
    "import hashlib, sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"] } (some input)

def behaviorType (env : Environment) (statement : Name) : CoreM Unit := do
  let some (.defnInfo info) := env.find? statement
    | throwError "{statement} must be a definition"
  let (``Riscfree.RV32.Behavior, #[_, _]) := info.type.consumeMData.getAppFnArgs
    | throwError "{statement} must have type Riscfree.RV32.Behavior Arguments Input"
  unless info.levelParams.isEmpty do
    throwError "{statement}: unexpected universe parameters"

def compute (symbol : String) (statement : Name) (encodings : Option Encodings := none) :
    CoreM String := do
  let env ← getEnv
  behaviorType env statement
  let specModule ← moduleOf env statement
  checkImports env specModule [specModule] {}
  let encoded ← declarations env specModule [statement, ``Riscfree.RV32.VerifiedCall] {} #[] encodings
  let toolchain ← IO.FS.readFile "lean-toolchain"
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let header := do
    atom "riscfree-behavioral-approval-v3"
    atom symbol
    name statement
    atom toolchain
    atom manifest
    number encoded.size
  let .ok ((), (header, _)) := header.run ("", {})
    | throwError "cannot encode approval header"
  let ordered := encoded.qsort (fun left right => left.1.lt right.1)
  let input := ordered.foldl (fun stream (_, bytes) => stream ++ bytes) header
  return (← sha256 input).trimAscii.toString

def printDigest (symbol : String) (statement : Name) : CoreM Unit := do
  IO.println s!"{symbol} {statement} {← compute symbol statement}"

/-! ## Composition statements

A composition statement is a closed `Prop` definition about several registered
routines. Its closure may use routine specifications and other composition
definitions, and no other module under `Routines`. The linked images of the
registered routines are the boundary: the digest commits to each image's name
and to the routines of the statement registered with it, not to its
instructions, which the checker compares with the executable. So recompiling
leaves an approval valid, as it does for a routine's specification, and naming
another image does not. -/

/-- A registered linked image, and the symbols registered with it, sorted, each
with its specification. -/
abbrev Images := List (Name × List (String × Name))

/-- The modules under `Routines.Composition`. A module named exactly
`Routines.Composition` is not one, and the checker rejects it. -/
def compositionModule (moduleName : Name) : Bool :=
  moduleName != `Routines.Composition && (`Routines.Composition).isPrefixOf moduleName

def specificationModule (moduleName : Name) : Bool :=
  (`Routines).isPrefixOf moduleName && moduleName.getString! == "Spec"

def propositionType (env : Environment) (statement : Name) : CoreM Unit := do
  let some (.defnInfo info) := env.find? statement
    | throwError "{statement} must be a definition"
  unless info.type.consumeMData == .sort .zero do
    throwError "{statement} must have type Prop and no parameters"
  unless info.levelParams.isEmpty do
    throwError "{statement}: unexpected universe parameters"
  unless compositionModule (← moduleOf env statement) do
    throwError "{statement} must be defined under Routines.Composition"

/-- The encoded closure of the pending constants, and the registered images it
reaches. -/
partial def compositionDeclarations (env : Environment) (images : Images) (pending : List Name)
    (seen : NameSet) (encoded : Array (Name × String)) (used : NameSet)
    (encodings : Option Encodings := none) : CoreM (Array (Name × String) × NameSet) := do
  match pending with
  | [] => return (encoded, used)
  | constant :: rest =>
    if seen.contains constant then
      compositionDeclarations env images rest seen encoded used encodings
    else if images.any (·.1 == constant) then
      compositionDeclarations env images rest (seen.insert constant) encoded (used.insert constant)
        encodings
    else
      let moduleName ← moduleOf env constant
      if (`Routines).isPrefixOf moduleName && !compositionModule moduleName &&
          !specificationModule moduleName then
        throwError "a composition statement depends on {constant} from routine implementation \
          module {moduleName}; it may name only the linked images of registered routines"
      if let some family := excludedPrefix? moduleName then
        throwError "a composition statement depends on {constant} from {moduleName}, which is \
          outside every approval closure ({family})"
      let some info := env.find? constant
        | throwError "approval dependency {constant} is missing"
      let (stream, dependencies) ← encode constant info encodings
      compositionDeclarations env images (dependencies ++ rest) (seen.insert constant)
        (encoded.push (constant, stream)) used encodings

/-- For each used image, the symbols that the approval binds to it: those whose
registered specification the statement also uses. The compiler may merge an
unrelated routine with the same machine code into an image; what it is called
there says nothing about this statement. If the statement uses an image without
the specification of any of its routines, the approval binds all of them. -/
def boundSymbols (images : Images) (used covered : NameSet) : List (Name × List String) :=
  (images.filter (used.contains ·.1)).mergeSort (fun left right => left.1.toString ≤ right.1.toString)
    |>.map fun (image, symbols) =>
      let specified := symbols.filter (covered.contains ·.2)
      (image, (if specified.isEmpty then symbols else specified).map (·.1))

def namesOf (encoded : Array (Name × String)) : NameSet :=
  encoded.foldl (fun names (constant, _) => names.insert constant) {}

/-- The approval digest of a composition statement. The header's tag differs
from a routine's, so neither kind of approval can stand for the other. -/
def computeComposition (images : Images) (symbol : String) (statement : Name)
    (encodings : Option Encodings := none) : CoreM String := do
  let env ← getEnv
  propositionType env statement
  let (encoded, used) ← compositionDeclarations env images [statement] {} #[] {} encodings
  let toolchain ← IO.FS.readFile "lean-toolchain"
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let boundary := boundSymbols images used (namesOf encoded)
  let header := do
    atom "riscfree-composition-approval-v1"
    atom symbol
    name statement
    atom toolchain
    atom manifest
    sequence (fun (image, symbols) => name image *> sequence atom symbols) boundary
    number encoded.size
  let .ok ((), (header, _)) := header.run ("", {})
    | throwError "cannot encode approval header"
  let ordered := encoded.qsort (fun left right => left.1.lt right.1)
  let input := ordered.foldl (fun stream (_, bytes) => stream ++ bytes) header
  return (← sha256 input).trimAscii.toString

/-- Whether Lean generated `constant` with a declaration that it belongs to: a
constructor, recursor, projection or `match` eliminator, or an unnamed proof.
Each is determined by a declaration that is shown, or is a proof. -/
def generated (env : Environment) (constant : Name) (hasSource : Bool) : Bool :=
  isAuxRecursor env constant || isSparseCasesOn env constant || isNoConfusion env constant || env.isProjectionFn constant ||
    Meta.isMatcherCore env constant ||
    match env.find? constant with
    | some (.ctorInfo _) | some (.recInfo _) => true
    | some (.thmInfo _) => !hasSource
    | _ => false

/-- A theorem in a composition module would state something that nobody is asked
to approve. Those modules hold definitions only: state a guarantee as a `Prop`
definition, register it, and keep proofs elsewhere. -/
def rejectStatedTheorems : CoreM Unit := do
  let env ← getEnv
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if compositionModule moduleName then
      for constant in data.constants do
        -- The fields of a structure in `Prop` are theorems too, and part of its definition.
        if constant matches .thmInfo _ && !env.isProjectionFn constant.name &&
            (← findDeclarationRangesCore? constant.name).isSome then
          throwError "{moduleName} states the theorem {constant.name}; a composition module holds \
            definitions only. Register what it guarantees as a `Prop` definition, or move it"

/-- Whether a type is `Prop`, possibly after arguments. -/
def propositional (type : Expr) : CoreM Bool :=
  -- Lean's limit on work is for one declaration here, not for all of them.
  withCurrHeartbeats <| Meta.MetaM.run' <| Meta.forallTelescopeReducing type fun _ result => do
    return (← Meta.whnf result) == .sort .zero

/-- The propositions, with or without parameters, that the composition modules
define and no registered statement uses: statements that nobody would be asked to
approve. Private, opaque and inductive ones count too. A definition with
parameters is a helper exactly when a registered statement uses it. -/
def uncoveredStatements (images : Images) (statements : List Name)
    (encodings : Option Encodings := none) : CoreM (Array Name) := do
  let env ← getEnv
  let (encoded, _) ← compositionDeclarations env images statements {} #[] {} encodings
  let covered := namesOf encoded
  let mut uncovered := #[]
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if compositionModule moduleName then
      for constant in data.constants do
        if constant matches .thmInfo _ || covered.contains constant.name then continue
        let hasSource := (← findDeclarationRangesCore? constant.name).isSome
        if generated env constant.name hasSource then continue
        -- Auxiliary forms of a covered declaration, such as its `below`.
        if !hasSource && covered.contains constant.name.getPrefix then continue
        if ← propositional constant.type then
          uncovered := uncovered.push constant.name
  return uncovered.qsort Name.lt

/-- The expressions that make up a declaration's meaning. -/
def meaning (env : Environment) (info : ConstantInfo) : Array Expr :=
  let constructors := match info with
    | .inductInfo value => value.ctors.toArray.filterMap fun constructor =>
        (env.find? constructor).map (·.type)
    | _ => #[]
  let value := match info with
    | .defnInfo value => #[value.value]
    | .opaqueInfo value => #[value.value]
    | _ => #[]
  #[info.type] ++ value ++ constructors

/-! ## Compositions that are not registered yet -/

/-- Every linked image of the project's routine modules, without symbols: the
boundary to assume while no registry can be read. -/
def provisionalImages : CoreM Images := do
  let env ← getEnv
  let mut images := []
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Routines).isPrefixOf moduleName && !compositionModule moduleName &&
        !specificationModule moduleName then
      for constant in data.constants do
        if constant matches .defnInfo _ && constant.type.isConstOf ``Riscfree.RV32.ExecutableImage then
          images := (constant.name, []) :: images
  return images

/-- The statements that a composition module offers for registration: its closed
propositions that no other of its definitions uses. -/
def candidateStatements (moduleName : Name) : CoreM (List Name) := do
  let env ← getEnv
  let some index := env.getModuleIdx? moduleName | throwError "module {moduleName} is not imported"
  let definitions := env.header.moduleData[index.toNat]!.constants.filter fun constant =>
    constant matches .defnInfo _ || constant matches .inductInfo _
  let used := definitions.foldl (fun names constant =>
    (meaning env constant).foldl (fun names part => part.getUsedConstants.foldl
      (fun names name => if name == constant.name then names else names.insert name) names) names)
    ({} : NameSet)
  return (definitions.filter fun constant => constant matches .defnInfo _ &&
    constant.type.consumeMData == .sort .zero && !used.contains constant.name).toList.map (·.name)

/-- Check that the closure of every proposition a composition module defines
could be approved, without needing a registry. -/
def checkCompositionClosures (moduleName : Name) (encodings : Option Encodings := none) :
    CoreM Unit := do
  let env ← getEnv
  let some index := env.getModuleIdx? moduleName | throwError "module {moduleName} is not imported"
  unless compositionModule moduleName do
    throwError "{moduleName}: put composition statements in a module under Routines.Composition"
  rejectStatedTheorems
  let mut statements := []
  for constant in env.header.moduleData[index.toNat]!.constants do
    let hasSource := (← findDeclarationRangesCore? constant.name).isSome
    if !(constant matches .thmInfo _) && !generated env constant.name hasSource then
      if ← propositional constant.type then statements := constant.name :: statements
  discard (compositionDeclarations env (← provisionalImages) statements {} #[] {} encodings)

end StatementDigest
