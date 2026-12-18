
/-! # What a reviewer reads

`review_statement.py` appends this file to `StatementDigest.lean`. A review has
three parts, which stay apart from the moment they are made:

- `explicit`: every declaration of the project in the approval closure, written
  from the kernel's term, with every argument, instance and universe. The
  functions below write it directly, without Lean's printer, which leaves out
  arguments and which a module can change. This is what an approval covers.
- `readable`: the same definitions as Lean's `#print` shows them, to help the
  reader. It leaves out arguments that Lean infers, and may mislead.
- `source`: the source text, to help the reader too. Nothing checks its comments.

Nothing decides here what matters enough to show. Each declaration, the pinned
ones included, also has the hash of its part of the digest's input, so a digest
cannot change without a change in `explicit`. -/

namespace StatementReview

open StatementDigest

/-! ## The explicit form -/

/-- A name's part between `«»`, with everything but plain ASCII escaped, so that
no name can look like another one or like syntax. -/
def escaped (part : String) : String :=
  "«" ++ part.foldl (fun text character =>
    if ' ' ≤ character && character ≤ '~' && character != '\\' then text.push character
    else text ++ s!"\\u\{{String.ofList (Nat.toDigits 16 character.toNat)}}") "" ++ "»"

def letter (character : Char) : Bool := character.isAlpha || character == '_'

def following (character : Char) : Bool :=
  letter character || character.isDigit || character == '\'' || character == '!' || character == '?'

def partText (part : String) : String :=
  if !part.isEmpty && letter (String.Pos.Raw.get part 0) && part.all following then part else escaped part

def nameText : Name → String
  | .anonymous => "«anonymous»"
  | .str .anonymous part =>
    if ["fun", "let", "have", "proj", "Prop", "Type", "Sort", "max", "imax"].contains part then escaped part
    else partText part
  | .num .anonymous part => s!"{nameText .anonymous}.{part}"
  | .str parent part => s!"{nameText parent}.{partText part}"
  | .num parent part => s!"{nameText parent}.{part}"

def levelText : Level → String
  | .zero => "0"
  | .succ predecessor =>
    match (Level.succ predecessor).toNat with
    | some value => toString value
    | none => s!"({levelText predecessor} + 1)"
  | .max left right => s!"(max {levelText left} {levelText right})"
  | .imax left right => s!"(imax {levelText left} {levelText right})"
  | .param parameter => nameText parameter
  | .mvar _ => "«universe metavariable»"

/-- A bound variable: its name, for reading, and the number of binders around it,
which identifies it. -/
def variableText (scope : List String) (binder : Name) : String :=
  let name := match binder.eraseMacroScopes with
    | .str .anonymous part =>
      if part.all fun character => following character || isLetterLike character || isSubScriptAlnum character
      then part else escaped part
    | _ => "x"
  s!"{name}#{scope.length}"

def brackets : BinderInfo → String × String
  | .default => ("(", ")")
  | .implicit => ("{", "}")
  | .strictImplicit => ("⦃", "⦄")
  | .instImplicit => ("[", "]")

/-- The expression without elaborator metadata, which the digest omits too. -/
partial def bare (expression : Expr) : Expr :=
  expression.replace fun
    | .mdata _ body => some (bare body)
    | _ => none

/-- The term as the kernel has it. `f a b` has every argument of `f`. Only the
names of bound variables are not in the digest. -/
partial def term (scope : List String) (expression : Expr) : Format :=
  match expression with
  | .bvar index => scope[index]?.getD s!"«loose {index}»"
  | .fvar _ => "«free variable»"
  | .mvar _ => "«metavariable»"
  | .sort .zero => "Prop"
  | .sort (.succ .zero) => "Type"
  | .sort (.succ sortLevel) => f!"Type {levelText sortLevel}"
  | .sort sortLevel => f!"Sort {levelText sortLevel}"
  | .const constant [] => nameText constant
  | .const constant universes => s!"{nameText constant}.\{{", ".intercalate (universes.map levelText)}}"
  | .app .. =>
    expression.withApp fun function arguments =>
      .group (.nest 2 (arguments.foldl (fun text argument => text ++ .line ++ atomic scope argument)
        (atomic scope function)))
  | .lam .. => .group (.nest 2 ("fun" ++ lambda scope expression))
  | .forallE binder domain body info =>
    if info.isExplicit && !body.hasLooseBVar 0 then
      let left := match domain with
        | .forallE .. | .lam .. | .letE .. => .paren (term scope domain)
        | _ => term scope domain
      .group (left ++ " →" ++ .line ++ term ("«unused»" :: scope) body)
    else
      let name := variableText scope binder
      .group (.nest 2 ("∀ " ++ bound info name (term scope domain) ++ "," ++ .line ++ term (name :: scope) body))
  | .letE binder type value body nondependent =>
    let name := variableText scope binder
    .group ((if nondependent then "have " else "let ") ++
      .nest 2 (name ++ " : " ++ term scope type ++ " :=" ++ .line ++ term scope value ++ ";") ++ .line ++
      term (name :: scope) body)
  | .lit (.natVal value) => toString value
  | .lit (.strVal value) => "\"" ++ escaped value ++ "\""
  | .mdata _ body => term scope body
  | .proj structureName index value => f!"proj {nameText structureName} {index} {atomic scope value}"
where
  bound (info : BinderInfo) (name : String) (type : Format) : Format :=
    .group ((brackets info).1 ++ .nest 2 (name ++ " :" ++ .line ++ type) ++ (brackets info).2)
  lambda (scope : List String) : Expr → Format
    | .lam binder domain body info =>
      let name := variableText scope binder
      .line ++ bound info name (term scope domain) ++ lambda (name :: scope) body
    | body => " =>" ++ .line ++ term scope body
  atomic (scope : List String) (expression : Expr) : Format :=
    match expression with
    | .bvar _ | .const .. | .lit _ | .sort .zero | .sort (.succ .zero) => term scope expression
    | _ => .paren (term scope expression)

/-- A declaration with everything that the digest has of it. -/
def explicit (info : ConstantInfo) : String :=
  let universes := if info.levelParams.isEmpty then "" else
    s!".\{{", ".intercalate (info.levelParams.map nameText)}}"
  let names (constants : List Name) := ", ".intercalate (constants.map nameText)
  let start (kind : String) : Format :=
    .nest 4 (s!"{kind} {nameText info.name}{universes} :" ++ .line ++ term [] (bare info.type))
  let define (kind : String) (value : Expr) : Format :=
    .group (start kind) ++ " :=" ++ .nest 2 (.line ++ term [] (bare value))
  let unsafety (flag : Bool) := if flag then "unsafe " else ""
  let text : Format := match info with
    | .axiomInfo value => start s!"{unsafety value.isUnsafe}axiom"
    | .thmInfo _ => start "theorem"
    | .opaqueInfo value => define s!"{unsafety value.isUnsafe}opaque" value.value
    | .defnInfo value =>
      let safety := match value.safety with | .safe => "" | .partial => "partial " | .unsafe => "unsafe "
      let kind := match value.hints with | .abbrev => "abbrev" | .opaque => "never unfolded def" | .regular _ => "def"
      define s!"{safety}{kind}" value.value
    | .quotInfo value =>
      start (match value.kind with
        | .type => "quotient type" | .ctor => "quotient constructor"
        | .lift => "quotient lift" | .ind => "quotient induction")
    | .inductInfo value =>
      start s!"{unsafety value.isUnsafe}inductive" ++ .line ++ s!"constructors: {names value.ctors}" ++ .line ++
        s!"declared with: {names value.all}; parameters: {value.numParams}; indices: {value.numIndices}; \
          nested: {value.numNested}; recursive: {value.isRec}; reflexive: {value.isReflexive}"
    | .ctorInfo value =>
      start s!"{unsafety value.isUnsafe}constructor" ++ .line ++
        s!"of: {nameText value.induct}; position: {value.cidx}; parameters: {value.numParams}; fields: {value.numFields}"
    | .recInfo value =>
      value.rules.foldl (fun text rule => text ++ .line ++
          .nest 2 (s!"rule for {nameText rule.ctor} with {rule.nfields} fields:" ++ .line ++ term [] (bare rule.rhs)))
        (start s!"{unsafety value.isUnsafe}recursor" ++ .line ++
          s!"of: {names value.all}; parameters: {value.numParams}; indices: {value.numIndices}; \
            motives: {value.numMotives}; minors: {value.numMinors}; k: {value.k}")
  text.pretty (width := 110)

/-! ## The readable form -/

/-- Where Lean's own modules and those of the pinned dependencies are. -/
def pinnedDirectories : IO (Array System.FilePath) := do
  let lean ← IO.FS.realPath (← getLibDir (← findSysroot))
  let packages : System.FilePath := ".lake/packages"
  if ← packages.pathExists then return #[lean, ← IO.FS.realPath packages]
  return #[lean]

/-- Whether the project, rather than a pinned dependency or Lean, has compiled
`moduleName`. -/
def projectModule (pinned : Array System.FilePath) (moduleName : Name) : IO Bool := do
  if (`Routines).isPrefixOf moduleName || (`Riscfree).isPrefixOf moduleName then return true
  let file ← IO.FS.realPath (← findOLean moduleName)
  return !pinned.any fun directory => directory.components.isPrefixOf file.components

/-- The source of a project module, if it is there to quote. -/
def moduleSource? (moduleName : Name) (roots : List System.FilePath) :
    IO (Option (System.FilePath × Array String)) := do
  for root in roots do
    let path := System.mkFilePath (root.toString :: moduleName.components.map (·.toString))
      |>.addExtension "lean"
    if ← path.pathExists then
      return some (path, ((← IO.FS.readFile path).splitOn "\n").toArray)
  return none

/-- A project module could teach Lean's printer to show a definition as
something else. The explicit form does not use that printer, but the readable one
would mislead, so a review accepts no such module. -/
def rejectDisplayHooks (pinned : Array System.FilePath) : CoreM Unit := do
  let env ← getEnv
  let hooks := (PrettyPrinter.Delaborator.delabAttribute.ext.getState env).declNames.toList ++
    (PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.getState env).declNames.toList
  let mut checked : NameSet := {}
  for hook in hooks do
    if let some index := env.getModuleIdxFor? hook then
      let moduleName := env.header.moduleNames[index.toNat]!
      if checked.contains moduleName then continue
      checked := checked.insert moduleName
      if ← projectModule pinned moduleName then
        throwError "review: {moduleName} changes how Lean prints terms ({hook}), so the readable \
          form could not be trusted; use a definition or a `local notation` instead of notation"

/-- Options that abbreviate nothing but the arguments that Lean infers. -/
def inFull (options : Options) : Options := options
  |>.set `pp.fullNames true |>.set `pp.privateNames true |>.set `pp.fieldNotation false
  |>.set `pp.funBinderTypes true |>.set `pp.letVarTypes true
  |>.set `pp.deepTerms true |>.set `pp.maxSteps 10000000

open Elab Command in
/-- Lean's own `#print` of `constant`, called directly so that no module can
replace the command, with nothing abbreviated. -/
def printed (constant : Name) : CommandElabM String := do
  let saved := (← get).messages
  modify ({ · with messages := {} })
  let plain (scope : Scope) : Scope := { scope with
    opts := inFull scope.opts
    currNamespace := .anonymous
    openDecls := [] }
  withScope plain do
    elabPrint (← `(command| #print $(mkCIdent constant)))
  let messages := (← get).messages
  modify ({ · with messages := saved })
  let texts ← messages.toList.mapM (·.data.toString)
  if messages.hasErrors || texts.isEmpty then
    throwError "review: cannot print {constant}: {"\n".intercalate texts}"
  return ("\n".intercalate texts).trimAsciiEnd.toString

/-- For a definition by recursion, its defining equation, as the kernel-checked
theorem that Lean derives from the definition. -/
def recursiveEquation? (info : ConstantInfo) : MetaM (Option String) := do
  let some value := info.value? | return none
  let env ← getEnv
  unless (value.find? fun part => part.isConst &&
      (isBRecOnRecursor env part.constName! || part.constName! == ``WellFounded.fix)).isSome do
    return none
  let some equation ← Meta.getUnfoldEqnFor? info.name (nonRec := true) | return none
  let .thmInfo equation ← getConstInfo equation | return none
  withOptions inFull do return some (← Meta.ppExpr equation.type).pretty

/-- The line where `constant` is declared, or else the declaration it is named under. -/
partial def sourceLine (constant : Name) : CoreM Nat := do
  if constant.isAnonymous then return 0
  match ← findDeclarationRangesCore? constant with
  | some ranges => return ranges.range.pos.line
  | none => sourceLine constant.getPrefix

/-! ## The review -/

/-- The SHA-256 of each text, in order. -/
def hashes (texts : Array String) : IO (Array String) := do
  let output ← IO.Process.run { cmd := "python3", args := #["-c",
    "import hashlib, sys\n\
     data = sys.stdin.buffer\n\
     while size := data.readline():\n\
     \x20   print(hashlib.sha256(data.read(int(size))).hexdigest())"] }
    (some (texts.foldl (fun input text => input ++ s!"{text.utf8ByteSize}\n" ++ text) ""))
  let found := (output.trimAscii.toString.splitOn "\n").toArray
  unless found.size == texts.size do throw (IO.userError "review: cannot hash the declarations")
  return found

/-- The readable form of a definition. -/
def readable (info : ConstantInfo) : Elab.Command.CommandElabM String := do
  let mut text ← printed info.name
  if let .opaqueInfo value := info then
    let value ← Elab.Command.liftTermElabM do
      withOptions inFull do
        return (← Meta.ppExpr value.value).pretty
    text := text ++ s!"\nopaque value, which the approval covers:\n{value}"
  -- The kernel's form of a recursive definition is hard to read. Add Lean's
  -- proven equation for it.
  if let some equation ← Elab.Command.liftTermElabM (recursiveEquation? info) then
    text := text ++ s!"\nrecursive; Lean proves from the form above that\n{equation}"
  return text

/-- The review of the closure `encoded`, whose linked images are described by
`images`. `rank` orders the modules, and `roots` are the source directories to
quote from. Every project declaration is in the explicit form. The readable one
leaves out those that Lean generates from another one. -/
def review (statement : Name) (images : List String) (encoded : Array (Name × String))
    (rank : Name → Nat) (roots : List System.FilePath) : Elab.Command.CommandElabM Json := do
  let env ← getEnv
  let directories ← pinnedDirectories
  Elab.Command.liftCoreM (rejectDisplayHooks directories)
  let mut owned : NameMap Bool := {}
  let mut pinned : NameMap (Array String) := {}
  let mut listed := #[]
  for (constant, stream) in encoded.qsort (fun left right => left.1.lt right.1) do
    let moduleName ← Elab.Command.liftCoreM (moduleOf env constant)
    let ours ← match owned.find? moduleName with
      | some ours => pure ours
      | none => projectModule directories moduleName
    owned := owned.insert moduleName ours
    if ours then
      let made := generated env constant (← findDeclarationRangesCore? constant).isSome
      listed := listed.push
        (made, moduleName, ← Elab.Command.liftCoreM (sourceLine constant), constant, stream)
    else
      pinned := pinned.insert moduleName (((pinned.find? moduleName).getD #[]).push stream)
  let ordered := listed.qsort fun (leftMade, leftModule, leftLine, left, _) (rightMade, rightModule, rightLine, right, _) =>
    if leftMade != rightMade then rightMade
    else if leftModule == rightModule then
      leftLine < rightLine || (leftLine == rightLine && left.lt right)
    else
      rank leftModule < rank rightModule ||
        (rank leftModule == rank rightModule && leftModule.lt rightModule)
  let packages := pinned.toList.toArray
  let sums ← hashes (ordered.map (·.2.2.2.2) ++ packages.map fun (_, streams) => "".intercalate streams.toList)
  let mut declarations := #[]
  let mut readables := #[]
  let mut sources := #[]
  let mut current := Name.anonymous
  let mut source := none
  let mut quoted := 0
  for ((made, moduleName, _, constant, _), sum) in ordered.zip sums do
    let some info := env.find? constant | throwError "approval dependency {constant} is missing"
    declarations := declarations.push <| Json.mkObj
      [("name", nameText constant), ("module", nameText moduleName), ("generated", made),
       ("sha256", sum), ("text", explicit info)]
    if made then continue
    readables := readables.push (nameText constant, Json.str (← readable info))
    if moduleName != current then
      current := moduleName
      source ← moduleSource? moduleName roots
      quoted := 0
    if let (some (path, lines), some ranges) := (source, ← findDeclarationRangesCore? constant) then
      let (first, last) := (ranges.range.pos.line, ranges.range.endPos.line)
      if quoted < last && 0 < first && first ≤ last && last ≤ lines.size then
        sources := sources.push (nameText constant, Json.str <|
          "\n".intercalate (s!"{path}:{first}" :: (lines.extract (first - 1) last).toList))
        quoted := last
  return Json.mkObj [
    ("statement", nameText statement),
    ("explicit", Json.mkObj [
      ("images", Json.arr (images.toArray.map Json.str)),
      ("declarations", Json.arr declarations),
      ("pinned", Json.mkObj <| (packages.zip (sums.extract ordered.size sums.size)).toList.map
        fun ((moduleName, streams), sum) =>
          (nameText moduleName, Json.str s!"{streams.size} declarations, {sum}"))]),
    ("readable", Json.mkObj readables.toList),
    ("source", Json.mkObj sources.toList)]

/-- The review of a routine's specification: its module first, then the shared
specification definitions, then the machine contract. -/
def routineReview (statement : Name) (roots : List System.FilePath := ["proof"])
    (encodings : Option Encodings := none) :
    Elab.Command.CommandElabM Json := do
  let env ← getEnv
  let (specModule, encoded) ← Elab.Command.liftCoreM do
    behaviorType env statement
    let specModule ← moduleOf env statement
    return (specModule,
      ← StatementDigest.declarations env specModule [statement, ``Riscfree.RV32.VerifiedCall] {} #[]
        encodings)
  review statement [] encoded (roots := roots) fun moduleName =>
    if moduleName == specModule then 0
    else if (`Riscfree.Spec).isPrefixOf moduleName then 1
    else 2

/-- The linked images that a composition's approval covers, each with the symbols
that the digest binds to it, and nothing else. Which specification the registry
gives a symbol is not in the digest. A specification that the statement uses is
among the declarations. -/
def imageTexts (images : Images) (used covered : NameSet) : List String :=
  (boundSymbols images used covered).map fun (image, symbols) =>
    s!"linked image {nameText image}: {", ".intercalate symbols}"

/-- The review of a composition statement: the linked images that it names, then
its module, the other composition modules, the routine specifications, the shared
specification definitions and the machine contract. -/
def compositionReview (images : Images) (statement : Name)
    (roots : List System.FilePath := ["proof"]) (encodings : Option Encodings := none) :
    Elab.Command.CommandElabM Json := do
  let env ← getEnv
  let (own, encoded, used) ← Elab.Command.liftCoreM do
    propositionType env statement
    return (← moduleOf env statement, ← compositionDeclarations env images [statement] {} #[] {} encodings)
  review statement (imageTexts images used (namesOf encoded)) encoded (roots := roots) fun moduleName =>
    if moduleName == own then 0
    else if compositionModule moduleName then 1
    else if specificationModule moduleName then 2
    else if (`Riscfree.Spec).isPrefixOf moduleName then 3
    else 4

end StatementReview
