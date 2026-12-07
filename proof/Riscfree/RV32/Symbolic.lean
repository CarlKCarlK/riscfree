import Riscfree.RV32.Concrete
import Riscfree.RV32.ByteCalls

/-! Proof-producing automation for bounded blocks of an existing linked trace. -/

namespace Riscfree.RV32.Symbolic

open LeanRV32D LeanRV32D.Functions RV32IM
open Lean Elab Tactic Meta

/-- Prepend one retired instruction. This orientation matches the trace constructor's count. -/
theorem prepend {images range policy stop start middle final remaining}
    (head : LinkedTrace images range policy stop 1 start middle)
    (tail : LinkedTrace images range policy stop remaining middle final) :
    LinkedTrace images range policy stop (remaining + 1) start final := by
  rw [Nat.add_comm]
  exact head.append tail

private def runBlock (start count : Nat) (proveEdge : Nat → TacticM Unit) : TacticM Unit := do
  if count == 0 then
    throwError "symbolic_run: expected a positive instruction count"
  for offset in [:count] do
    let tableIndex := start + offset
    try
      let goal :: otherGoals ← getUnsolvedGoals | throwError "no block goal"
      setGoals [goal]
      let target ← withMainContext <| whnf (← goal.getType)
      unless target.isAppOfArity ``LinkedTrace 7 do
        throwError "expected a LinkedTrace block"
      let args := target.getAppArgs
      let stepsLeft := count - offset
      unless ← withMainContext (isDefEq args[4]! (mkNatLit stepsLeft)) do
        throwError "expected a LinkedTrace with {stepsLeft} remaining instructions"
      let tail ← if stepsLeft == 1 then
        pure []
      else withMainContext do
        let middle ← mkFreshExprMVar (some (← inferType args[5]!))
        let remaining := mkNatLit (stepsLeft - 1)
        let trace := mkAppN (mkConst ``LinkedTrace) (args.extract 0 4)
        let edge ← mkFreshExprSyntheticOpaqueMVar (mkApp3 trace (mkNatLit 1) args[5]! middle)
        let tail ← mkFreshExprSyntheticOpaqueMVar (mkApp3 trace remaining middle args[6]!)
        let proof := mkAppN (mkConst ``prepend)
          #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!, middle, args[6]!, remaining, edge, tail]
        unless ← isDefEq target (← inferType proof) do
          throwError "could not compose the edge with its continuation"
        goal.assign proof
        setGoals [edge.mvarId!]
        pure [tail.mvarId!]
      proveEdge offset
      let pending ← getUnsolvedGoals
      unless pending.isEmpty do
        withMainContext do
          throwError "the step tactic left an unresolved premise:{indentExpr (← getMainTarget)}"
      setGoals (tail ++ otherGoals)
    catch error =>
      let detail ← match error with
        | .error .. => pure error.toMessageData
        | .internal id _ =>
          unless id == abortTacticExceptionId do throw error
          let logged := (← Core.getMessageLog).toList.reverse.find? (·.severity == .error)
          pure <| logged.map (·.data) |>.getD (m!"Lean could not elaborate the edge; check the PC, opcode, and snapshot")
      throwError "symbolic_run: table index {tableIndex} (relative byte PC {tableIndex * 4}):{indentD detail}"

private def startingSnapshot (requireConcrete : Bool) : TacticM Term := do
  let goal ← whnf (← getMainTarget)
  unless goal.isAppOfArity ``LinkedTrace 7 do
    throwError "expected a LinkedTrace edge"
  let start ← instantiateMVars goal.getAppArgs[5]!
  unless start.isAppOfArity ``sync 5 do
    throwError "expected a synchronized starting state; expose it with change"
  if requireConcrete then
    unless ← isDefEq (← inferType start.appArg!) (mkConst ``Concrete.Snapshot) do
      throwError "expected Concrete.Snapshot; bind the starting snapshot to apply a custom edge rule"
  Term.exprToSyntax start.appArg!

/-- Prove a finite block. The body proves one `LinkedTrace` edge using
the supplied table index. Start a new block after a control transfer. -/
elab "symbolic_run" "from" start:num "for" count:num "via" index:ident "=>" body:tacticSeq :
    tactic => do
  runBlock start.getNat count.getNat fun offset => do
    let sourceIndex := Syntax.mkNumLit (toString (start.getNat + offset))
    evalTactic (← `(tactic| let $index : Nat := $sourceIndex))
    evalTactic body

/-- Also bind the synchronized starting snapshot for a custom edge rule. -/
elab "symbolic_run" "from" start:num "for" count:num "via" index:ident "," snapshot:ident
    "=>" body:tacticSeq : tactic => do
  runBlock start.getNat count.getNat fun offset => withMainContext do
    let sourceIndex := Syntax.mkNumLit (toString (start.getNat + offset))
    let state ← startingSnapshot false
    evalTactic (← `(tactic| let $index : Nat := $sourceIndex))
    evalTactic (← `(tactic| let $snapshot := $state))
    evalTactic body

/-- Compose explicit checked edge proofs at a boundary where the standard
edge tactics do not apply. The numbers in diagnostics refer to the supplied
consecutive instruction indices. -/
elab "symbolic_run" "from" start:num "using" "[" steps:term,* "]" : tactic => do
  let steps := steps.getElems
  runBlock start.getNat steps.size fun offset => do
    evalTactic (← `(tactic| exact $(steps[offset]!)))

/-- Use the standard snapshot write without choosing a concrete value for
the destination register. -/
theorem writesNext {state : Concrete.Snapshot} (destination : Fin 32) (value : BitVec 32) :
    Writes state (state.write (state.pc + 4#32) destination value) destination value :=
  Concrete.writes rfl rfl

macro "symbolic_read" : tactic => `(tactic|
  first | exact syncRead _ (by exact of_decide_eq_true rfl) | rfl)

elab "symbolic_alu_failure" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.isAppOfArity ``Eq 3 then
    let result := target.appArg!
    if result.isAppOfArity ``Option.some 2 then
      let final := result.appArg!
      if final.isMVar || (final.isAppOfArity ``sync 5 && final.appArg!.isMVar) then
        throwError "symbolic_alu: the ending snapshot is unresolved; give the existential a snapshot witness or supply an explicit Writes proof with the starting snapshot"
  throwError "symbolic_alu: expected ADDI, ANDI, OR, ADD, SRLI, SLLI, AND, SUB, XORI, or AUIPC with a tracked destination and the computed next snapshot"

/-- Close a Sail `step` goal for a supported ALU opcode. Fetch and decode
come from the caller's linked context. Other opcodes use their explicit rules. -/
macro "symbolic_alu " fetched:term ", " decoded:term "with" update:term : tactic => `(tactic|
  first
  | exact Step.mv $fetched $decoded (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.addi $fetched $decoded (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.andi $fetched $decoded (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.or $fetched $decoded (by symbolic_read) (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.add $fetched $decoded (by symbolic_read) (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.srli $fetched $decoded (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.slli $fetched $decoded (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.and $fetched $decoded (by symbolic_read) (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.sub $fetched $decoded (by symbolic_read) (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.xori $fetched $decoded (by symbolic_read) (by exact of_decide_eq_true rfl) $update
  | exact Step.auipc $fetched $decoded (by exact of_decide_eq_true rfl) $update
  | symbolic_alu_failure)

macro "symbolic_alu " fetched:term ", " decoded:term : tactic =>
  `(tactic| symbolic_alu $fetched, $decoded with (writesNext _ _))

/-- Advance the PC without writing a general-purpose register. -/
theorem nextPC {state : Concrete.Snapshot} (target : BitVec 32) :
    Jumps state { state with pc := target } target :=
  Concrete.jumps rfl

theorem spWithinSync {base : BitVec 32} {frame : Machine} {range : StackRange}
    {state : Concrete.Snapshot}
    (low : range.low ≤ (state.value 2).toNat) (high : (state.value 2).toNat ≤ range.high) :
    range.spWithin (sync base frame state) :=
  ⟨_, (readReg_succ (reg := Register.x2)).mp (syncRead state (index := 2) (by exact of_decide_eq_true rfl)), low, high⟩

/-- Start a pure ALU edge with the ordinary checked linked context.
The two remaining goals are the starting and ending stack bounds. -/
elab "symbolic_pure" context:term "at" index:term : tactic => withMainContext do
  let state ← startingSnapshot true
  evalTactic (← `(tactic| (
    obtain ⟨fetched, decoded⟩ := WordContext.fetched $context $state ⟨$index, by exact of_decide_eq_true rfl⟩ (by rfl)
    refine WordContext.pureOne $context (state := $state) ⟨$index, by exact of_decide_eq_true rfl⟩
      (by rfl) (by symbolic_alu fetched, decoded) ?_ ?_ (by rfl))))

/-- End a block at a BEQ. The exit snapshot retains a symbolic PC
conditional on the comparison. Prove target alignment and both stack facts. -/
elab "symbolic_beq" context:term "at" index:term : tactic => withMainContext do
  let state ← startingSnapshot true
  evalTactic (← `(tactic|
    refine WordContext.beq $context (state := $state)
      ⟨$index, by exact of_decide_eq_true rfl⟩ rfl rfl (by symbolic_read)
      (by symbolic_read) ?_ (nextPC _) ?_ ?_))

/-- End a block at a JAL to x0. Prove target alignment and both stack facts. -/
elab "symbolic_jump" context:term "at" index:term : tactic => withMainContext do
  let state ← startingSnapshot true
  evalTactic (← `(tactic|
    refine WordContext.jump $context (state := $state)
      ⟨$index, by exact of_decide_eq_true rfl⟩ rfl rfl ?_ (nextPC _) ?_ ?_))

/-- Set up a memory edge, leaving policy, memory-content, and stack facts
as goals. WordContext supplies the proved word permission. Byte permissions
are separate. -/
private def memoryEdge (opcode : Name) (context index : Term) (value : Option Term) :
    TacticM Unit := withMainContext do
  let state ← startingSnapshot true
  let edgeTactic ← match opcode, value with
    | `lw, some loaded => `(tactic|
      refine WordContext.lw $context (state := $state) (value := $loaded)
        ⟨$index, by exact of_decide_eq_true rfl⟩ rfl rfl (by symbolic_read)
        ?_ ?_ (by exact of_decide_eq_true rfl) (writesNext _ _) ?_ ?_)
    | `lbu, some loaded => `(tactic|
      refine WordContext.lbu $context (state := $state) (value := $loaded)
        ⟨$index, by exact of_decide_eq_true rfl⟩ rfl rfl (by symbolic_read)
        ?_ ?_ ?_ (by exact of_decide_eq_true rfl) (writesNext _ _) ?_ ?_)
    | `sw, none => `(tactic|
      refine WordContext.sw $context (state := $state)
        ⟨$index, by exact of_decide_eq_true rfl⟩ rfl rfl (by symbolic_read)
        (by symbolic_read) ?_ (nextPC _) ?_ ?_)
    | `sb, none => `(tactic|
      refine WordContext.sb $context (state := $state)
        ⟨$index, by exact of_decide_eq_true rfl⟩ rfl rfl (by symbolic_read)
        (by symbolic_read) ?_ ?_ (nextPC _) ?_ ?_)
    | _, _ => throwError "symbolic_memory: use lw or lbu with returning, or sw or sb"
  evalTactic edgeTactic

elab "symbolic_memory" opcode:ident context:term "at" index:term : tactic =>
  memoryEdge opcode.getId context index none

elab "symbolic_memory" opcode:ident context:term "at" index:term "returning" loaded:term :
    tactic => memoryEdge opcode.getId context index (some loaded)

end Riscfree.RV32.Symbolic
