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

partial def declarations (env : Environment) (specModule : Name) (pending : List Name)
    (seen : NameSet) (encoded : Array (Name × String)) : CoreM (Array (Name × String)) := do
  match pending with
  | [] => return encoded
  | constant :: rest =>
    if seen.contains constant then
      declarations env specModule rest seen encoded
    else
      let moduleName ← moduleOf env constant
      if moduleName != specModule && (`Routines).isPrefixOf moduleName then
        throwError "{specModule} depends on {constant} from routine implementation module {moduleName}"
      if let some family := excludedPrefix? moduleName then
        throwError "{specModule} depends on {constant} from {moduleName}, which is outside every \
          approval closure ({family})"
      let some info := env.find? constant
        | throwError "approval dependency {constant} is missing"
      match (declaration info).run ("", {}) with
      | .error reason => throwError "cannot encode {constant}: {reason}"
      | .ok ((), (stream, dependencies)) =>
        declarations env specModule ((dependencies.keysArray.qsort Name.quickLt).toList ++ rest) (seen.insert constant)
          (encoded.push (constant, stream))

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

def compute (symbol : String) (statement : Name) : CoreM String := do
  let env ← getEnv
  behaviorType env statement
  let specModule ← moduleOf env statement
  checkImports env specModule [specModule] {}
  let encoded ← declarations env specModule [statement, ``Riscfree.RV32.VerifiedCall] {} #[]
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

/-- The project's own definitions and structures in the approval closure of
`statement` (those in `Routines` and `Riscfree` modules), grouped by module
and in source order. Generated helpers are skipped; the Sail model and Lean's
library are digested but not listed. -/
def reviewNames (statement : Name) : CoreM (Array (Name × Array Name)) := do
  let env ← getEnv
  behaviorType env statement
  let specModule ← moduleOf env statement
  let encoded ← declarations env specModule [statement, ``Riscfree.RV32.VerifiedCall] {} #[]
  let mut listed : Array (Name × Nat × Name) := #[]
  for (constant, _) in encoded do
    let moduleName ← moduleOf env constant
    let ours := (`Routines).isPrefixOf moduleName || (`Riscfree).isPrefixOf moduleName
    let kind := match env.find? constant with
      | some (.defnInfo _) | some (.inductInfo _) => true
      | _ => false
    if ours && kind && !constant.isInternalDetail && !isAuxRecursor env constant &&
        !(env.isProjectionFn constant) && !(Meta.isMatcherCore env constant) then
      let line := match ← findDeclarationRanges? constant with
        | some ranges => ranges.range.pos.line
        | none => 0
      listed := listed.push (moduleName, line, constant)
  -- The specification's module first, then domain-specific shared specifications
  -- (`Riscfree.Spec.*`), then the shared machine contract modules by name.
  let rank := fun (moduleName : Name) =>
    if moduleName == specModule then 0
    else if (`Riscfree.Spec).isPrefixOf moduleName then 1
    else 2
  let sorted := listed.qsort fun (leftModule, leftLine, _) (rightModule, rightLine, _) =>
    rank leftModule < rank rightModule ||
      (rank leftModule == rank rightModule &&
        (leftModule.lt rightModule || (leftModule == rightModule && leftLine < rightLine)))
  let mut groups : Array (Name × Array Name) := #[]
  for (moduleName, _, constant) in sorted do
    match groups.back? with
    | some (current, names) =>
      if current == moduleName then
        groups := groups.pop.push (current, names.push constant)
      else
        groups := groups.push (moduleName, #[constant])
    | none => groups := groups.push (moduleName, #[constant])
  return groups

open Elab Command in
/-- Print each definition that `reviewNames` lists, under its module. -/
def printReview (statement : Name) : CommandElabM Unit := do
  for (moduleName, names) in ← liftCoreM (reviewNames statement) do
    logInfo m!"━━ module {moduleName} ━━"
    for constant in names do
      elabCommand (← `(#print $(mkCIdent constant)))

end StatementDigest
