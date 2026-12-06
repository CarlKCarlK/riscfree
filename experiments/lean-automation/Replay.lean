import Lean.Replay
import LeanChecker.Replay
import Lean.Util.CollectAxioms

open Lean

-- Adapted from scripts/KernelCheck.lean. Each proof is replayed with its
-- generated auxiliaries against the same imported environment.
unsafe def main (arguments : List String) : IO UInt32 := do
  let (module, reportAxioms) ← match arguments with
    | [module] => pure (module, false)
    | [module, "--report-axioms"] => pure (module, true)
    | _ => throw (IO.userError "expected one module name and optional --report-axioms")
  initSearchPath (← findSysroot)
  let mFile ← findOLean module.toName
  let files ← #[mFile, OLeanLevel.server.adjustFileName mFile,
    OLeanLevel.private.adjustFileName mFile].filterM fun file => liftM file.pathExists
  let parts ← readModuleDataParts files
  let some (mod, _) := parts[0]? | throw (IO.userError "cannot read module data")
  let some (data, _) := parts.back? | throw (IO.userError "cannot read private module data")
  let (_, state) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport state mod.imports {} 0 false false (isModule := true)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for (name, info) in data.constNames.zip data.constants do
    constants := constants.insert name info
  let theorems := data.constNames.filter fun name =>
    name == name.getRoot && name.toString.startsWith "pilot_"
  if theorems.isEmpty then
    throw (IO.userError "no declarations to replay")
  for name in theorems do
    let some (.thmInfo _) := constants[name]? | throw (IO.userError s!"missing theorem {name}")
    let mut pending := #[name]
    let mut declarations : Std.HashMap Name ConstantInfo := {}
    while !pending.isEmpty do
      let dependency := pending.back!
      pending := pending.pop
      unless declarations.contains dependency do
        if let some info := constants[dependency]? then
          declarations := declarations.insert dependency info
          pending := pending ++ info.getUsedConstantsAsSet.toArray
    let started ← IO.monoNanosNow
    let replayed ← env.replay' declarations
    let elapsed := (← IO.monoNanosNow) - started
    let (_, audit) := ((CollectAxioms.collect name).run replayed).run {}
    for (goal, original) in [
      ("outsideCode", `Riscfree.RawVec.Insert.outsideCode.narrow),
      ("slotSucc", `Riscfree.RawVec.Insert.Call.slotSucc),
      ("slotMono", `Riscfree.RawVec.Insert.Call.slotMono),
      ("slotFits", `Riscfree.RawVec.Insert.slotFits),
      ("headerOffset", `Riscfree.RawVec.Insert.headerOffset),
      ("frameAddress", `Riscfree.SortedMap.Remove.frameAddress),
      ("disjointBelow", `Riscfree.RV32.ByteRange.disjointBelow)] do
      if name.toString.startsWith s!"pilot_{goal}_" && audit.visited.contains original then
        throw (IO.userError s!"{name} uses the original proof {original}")
    unless reportAxioms do
      for axiomName in audit.axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throw (IO.userError s!"unexpected axiom {axiomName} in {name}")
    IO.println s!"REPLAY {name} {elapsed} {audit.axioms}"
  env.freeRegions
  return 0
