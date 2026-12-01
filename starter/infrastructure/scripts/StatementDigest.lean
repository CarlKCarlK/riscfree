import Lean
import Riscfree.RV32.FirstReturn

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

abbrev Stream := Array String
abbrev Encode := StateT (Stream × NameSet) (Except String)

def atom (value : String) : Encode Unit :=
  modify fun (stream, dependencies) => (stream.push (toString value.utf8ByteSize ++ ":" ++ value), dependencies)

def number (value : Nat) : Encode Unit := atom (toString value)

def flag (value : Bool) : Encode Unit := atom (if value then "1" else "0")

def sequence (encode : α → Encode Unit) (values : List α) : Encode Unit := do
  number values.length
  values.forM encode

def name : Name → Encode Unit
  | .anonymous => atom "anonymous"
  | .str parent suffix => do
    atom "str"
    name parent
    atom suffix
  | .num parent suffix => do
    atom "num"
    name parent
    number suffix

def dependency (constant : Name) : Encode Unit := do
  name constant
  modify fun (stream, dependencies) => (stream, dependencies.insert constant)

def level : Level → Encode Unit
  | .zero => atom "zero"
  | .succ predecessor => atom "succ" *> level predecessor
  | .max left right => atom "max" *> level left *> level right
  | .imax left right => atom "imax" *> level left *> level right
  | .param parameter => atom "param" *> name parameter
  | .mvar _ => throw "unresolved universe metavariable"

def binder : BinderInfo → Encode Unit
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

-- A specification module and its shared dependencies cannot import other
-- routine modules, even when the imported implementation is unused.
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
      let some index := env.getModuleIdx? current
        | throwError "approval module {current} is not imported"
      let imports := env.header.moduleData[index.toNat]!.imports.toList.map (·.module)
      checkImports env specModule (imports ++ rest) (seen.insert current)

partial def declarations (env : Environment) (specModule : Name) (pending : List Name)
    (seen : NameSet) (encoded : Array (Name × Stream)) : CoreM (Array (Name × Stream)) := do
  match pending with
  | [] => return encoded
  | constant :: rest =>
    if seen.contains constant then
      declarations env specModule rest seen encoded
    else
      let moduleName ← moduleOf env constant
      if moduleName != specModule && (`Routines).isPrefixOf moduleName then
        throwError "{specModule} depends on {constant} from routine implementation module {moduleName}"
      let some info := env.find? constant
        | throwError "approval dependency {constant} is missing"
      match (declaration info).run (#[], {}) with
      | .error reason => throwError "cannot encode {constant}: {reason}"
      | .ok ((), (stream, dependencies)) =>
        declarations env specModule (dependencies.toList ++ rest) (seen.insert constant)
          (encoded.push (constant, stream))

def sha256 (input : String) : IO String :=
  IO.Process.run { cmd := "python3", args := #["-c",
    "import hashlib, sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"] } (some input)

def codePredicate (env : Environment) (predicate : Name) : CoreM Unit := do
  let some (.defnInfo info) := env.find? predicate
    | throwError "{predicate} must be a definition"
  let .forallE _ domain result .default := info.type
    | throwError "{predicate} must have type Riscfree.RV32.Code → Prop"
  unless info.levelParams.isEmpty && domain == mkConst ``Riscfree.RV32.Code &&
      result == mkSort levelZero do
    throwError "{predicate} must have type Riscfree.RV32.Code → Prop"

def coverageOf (statement : Name) : Name := statement.getPrefix ++ `Coverage

def compute (symbol : String) (statement coverage : Name) : CoreM String := do
  let env ← getEnv
  codePredicate env statement
  codePredicate env coverage
  let specModule ← moduleOf env statement
  unless (← moduleOf env coverage) == specModule do
    throwError "{coverage} must be defined in {specModule}"
  checkImports env specModule [specModule] {}
  let encoded ← declarations env specModule [statement, coverage] {} #[]
  let toolchain ← IO.FS.readFile "lean-toolchain"
  let manifest ← IO.FS.readFile "lake-manifest.json"
  let header := do
    atom "riscfree-behavioral-approval-v1"
    atom symbol
    name statement
    name coverage
    atom toolchain
    atom manifest
    number encoded.size
  let .ok ((), (header, _)) := header.run (#[], {})
    | throwError "cannot encode approval header"
  let ordered := encoded.qsort (fun left right => left.1.lt right.1)
  let input := String.join (header.toList ++ ordered.toList.flatMap (·.2.toList))
  return (← sha256 input).trimAscii.toString

def printDigest (symbol : String) (statement : Name) : CoreM Unit := do
  IO.println s!"{symbol} {statement} {← compute symbol statement (coverageOf statement)}"

end StatementDigest
