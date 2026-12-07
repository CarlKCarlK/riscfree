import Riscfree.RV32.DecodeClasses
import Riscfree.RV32.Supported

/-!
# Reusing verified Sail decoding on linked words

The classifier selects a theorem to try. Lean checks the theorem's conclusion
against the actual word, AST and state, including the explicit precedence
and extension premises. The ordinary decoder remains available for other
words and for goals that do not fit this tactic.
-/

open Lean Meta Elab Tactic LeanRV32D.Functions
private def decodeClassTheorem (goal : MVarId) : MetaM Name := goal.withContext do
  let some (_, decoding, _) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "expected a Sail decoding equality"
  unless decoding.isAppOfArity ``ext_decode 2 || decoding.isAppOfArity ``encdec_backwards 2 do
    throwError "expected ext_decode or encdec_backwards"
  let some ⟨32, word⟩ ← getBitVecValue? decoding.getAppArgs[0]!
    | throwError "expected a literal 32-bit instruction word"
  let some fields := Riscfree.RV32.classify word
    | throwError "word has no RV32IM agreement theorem"
  return `Riscfree.RV32.DecodeClasses ++ Name.mkSimple ("decode" ++ fields.mnemonic.name.toUpper)

/-- Use the reusable agreement theorem exclusively, and fail if it does not apply. -/
elab "decode_word_class" "[" facts:term,* "]" : tactic => do
  withMainContext do
    let goal ← getMainGoal
    let remaining ← getGoals
    let theoremName ← decodeClassTheorem goal
    let factProofs ← facts.getElems.mapM fun fact => elabTerm fact none
    Term.synthesizeSyntheticMVarsNoPostponing
    let premises ← goal.applyConst theoremName
    for premise in premises do
      unless ← premise.isAssigned do
        premise.withContext do
          let available ← factProofs.findM? fun fact => commitWhen do
            isDefEq (← inferType fact) (← premise.getType)
          if let some fact := available then
            premise.assign fact
          else
            setGoals [premise]
            evalTactic (← `(tactic| decide))
    setGoals remaining.tail

/-- Try the reusable agreement theorem before the existing checked decoder. -/
macro "decode_word_fast" "[" facts:term,* "]" : tactic =>
  `(tactic| first
    | (solve | decode_word_class [$facts,*])
    | (show LeanRV32D.Functions.encdec_backwards _ _ = _; decode_word [$facts,*]))

/-- Prove decoding of every entry of a literal table, with checked fallback. -/
macro "decode_table_fast" table:ident "[" facts:term,* "]" : tactic =>
  `(tactic| (
    unfold $table
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' apply And.intro
    all_goals decode_word_fast [$facts,*]))

/-- Prove decoding for the entries whose word differs from the trap marker. -/
macro "decode_table_fast_without_traps" table:ident "[" facts:term,* "]" : tactic =>
  `(tactic| (
    unfold $table
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' apply And.intro
    all_goals
      intro ordinary
      first
      | exact False.elim (ordinary rfl)
      | decode_word_fast [$facts,*]))
