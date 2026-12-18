
/-! Regression tests for the two forms of a review, assembled and run by
`test_composition_approval.sh`. -/

namespace StatementReviewTest

open Elab.Command

def field (json : Json) (path : List String) : CoreM Json :=
  path.foldlM (init := json) fun json name =>
    match json.getObjVal? name with
    | .ok value => pure value
    | .error reason => throwError reason

def text (json : Json) (name : String) : CoreM String := do
  match (← field json [name]).getStr? with
  | .ok value => pure value
  | .error reason => throwError reason

def declarations (review : Json) : CoreM (Array Json) := do
  match (← field review ["explicit", "declarations"]).getArr? with
  | .ok values => pure values
  | .error reason => throwError reason

/-- Write the explicit form of the fixture's review, and the readable one beside it. -/
def review (sources path : String) : CommandElabM Unit := do
  let shown ← StatementReview.compositionReview [] `Routines.Composition.CheckerFixture.Registered
    ["proof", sources]
  liftCoreM do
    let texts ← (← declarations shown).mapM (text · "text")
    IO.FS.writeFile path ("\n".intercalate texts.toList)
    IO.FS.writeFile (path ++ ".readable") (toString (← field shown ["readable"]))

/-- Whenever the digest tells two declarations apart, the explicit form does. The
pairs differ in the least way that each part of a declaration can. -/
def distinctForms : CoreM Unit := do
  let nat := mkConst ``Nat
  let define (value : Expr) (name := `sample) (type := nat) (levels : List Name := [])
      (hints := ReducibilityHints.abbrev) (safety := DefinitionSafety.safe) : ConstantInfo :=
    .defnInfo { name, levelParams := levels, type, value, hints, safety }
  let zero := mkNatLit 0
  let raw (value : Nat) := Expr.lit (.natVal value)
  let function (info : BinderInfo) := Expr.lam `x nat (.bvar 0) info
  let pi (info : BinderInfo) := Expr.forallE `x nat nat info
  let two (index : Nat) := Expr.lam `x nat (.lam `x nat (.bvar index) .default) .default
  let quotient (kind : QuotKind) : ConstantInfo :=
    .quotInfo { name := `sample, levelParams := [], type := nat, kind }
  let pairs : List (String × ConstantInfo × ConstantInfo) := [
    ("implicit argument", define (mkApp2 (mkConst ``id) nat zero), define (mkApp2 (mkConst ``id) (mkConst ``Int) zero)),
    ("numeral and literal", define (raw 5), define (mkNatLit 5)),
    ("number and string", define (raw 5), define (.lit (.strVal "5"))),
    ("universe", define (mkConst ``id [.zero]), define (mkConst ``id [.succ .zero])),
    ("universe parameter", define (.sort (.param `u)) (levels := [`u]), define (.sort (.param `v)) (levels := [`v])),
    ("binder kind", define (function .implicit), define (function .instImplicit)),
    ("strict binder", define (function .implicit), define (function .strictImplicit)),
    ("binder kind in an unused hypothesis", define (pi .default), define (pi .implicit)),
    ("let and have", define (.letE `x nat zero (.bvar 0) false), define (.letE `x nat zero (.bvar 0) true)),
    ("shadowed variable", define (two 0), define (two 1)),
    ("projection", define (.proj ``Prod 0 zero), define (.proj ``Prod 1 zero)),
    ("grouping of an application", define (mkApp2 nat nat nat), define (mkApp nat (mkApp nat nat))),
    ("grouping of arrows", define (← mkArrow (← mkArrow nat nat) nat), define (← mkArrow nat (← mkArrow nat nat))),
    ("reducibility", define zero, define zero (hints := .regular 1)),
    ("safety", define zero, define zero (safety := .unsafe)),
    ("name with a dot", define zero (name := .str .anonymous "a.b"), define zero (name := `a.b)),
    ("name with a number", define zero (name := .str `a "1"), define zero (name := .num `a 1)),
    ("name with another alphabet", define (.const (.str .anonymous "\u0430") []), define (.const `a [])),
    ("name with a hidden character", define (.const (.str .anonymous "a\u200b") []), define (.const `a [])),
    ("number under no name and under an empty one", define zero (name := .num .anonymous 0),
      define zero (name := .num (.str .anonymous "") 0)),
    ("number under no name and under its placeholder", define zero (name := .num .anonymous 0),
      define zero (name := .num (.str .anonymous "«anonymous»") 0)),
    ("quotient type and constructor", quotient .type, quotient .ctor),
    ("quotient constructor and lift", quotient .ctor, quotient .lift),
    ("quotient lift and induction", quotient .lift, quotient .ind),
    ("constant named as syntax", define (.const `Prop []), define (.sort .zero)),
    ("opaque value", .opaqueInfo { name := `sample, levelParams := [], type := nat, value := raw 1, isUnsafe := false, all := [] },
      .opaqueInfo { name := `sample, levelParams := [], type := nat, value := raw 2, isUnsafe := false, all := [] })]
  for (what, left, right) in pairs do
    let stream (info : ConstantInfo) : CoreM String :=
      match (StatementDigest.declaration info).run ("", {}) with
      | .ok ((), (stream, _)) => pure stream
      | .error reason => throwError "{what}: {reason}"
    if (← stream left) == (← stream right) then throwError "{what}: the digest does not tell them apart"
    if StatementReview.explicit left == StatementReview.explicit right then
      throwError "{what}: both are shown as {StatementReview.explicit left}"
  -- Metadata is in neither.
  let marked := define (mkApp (.mdata {} (mkApp nat nat)) nat)
  unless StatementReview.explicit marked == StatementReview.explicit (define (mkApp2 nat nat nat)) do
    throwError "metadata changes the explicit form"
  IO.println s!"explicit form: {pairs.length} pairs of declarations told apart"

end StatementReviewTest
