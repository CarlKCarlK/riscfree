import Lean

open Lean Elab Command

elab "#pilot " label:str cmd:command : command => do
  let started ← IO.monoNanosNow
  elabCommand cmd
  let elapsed := (← IO.monoNanosNow) - started
  liftIO <| IO.println s!"PILOT {label.getString} {elapsed}"
