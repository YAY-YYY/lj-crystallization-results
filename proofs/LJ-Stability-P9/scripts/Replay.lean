import Lean
import Lean.Replay

/-! Optional independent kernel replay of a group of compiled modules.
Their direct imports outside the group form the starting environment.
The group itself must be acyclic relative to those imports. -/
open Lean

def main (modules : List String) : IO Unit := do
  if modules.isEmpty then throw <| IO.userError "supply at least one module name"
  initSearchPath (← findSysroot)
  let names := modules.map String.toName
  let mut entries : Array (Name × ModuleData) := #[]
  let mut deps : Array Import := #[]
  for name in names do
    let (md, _) ← readModuleData (← findOLean name)
    for dep in md.imports do
      if !names.contains dep.module && !deps.any (fun d => d.module == dep.module) then
        deps := deps.push dep
    entries := entries.push (name, md)
  let mut env ← importModules deps {} (trustLevel := 0)
  let mut count := 0
  let mut seen : Std.HashMap Name Name := {}
  for (name, md) in entries do
    let mut consts : Std.HashMap Name ConstantInfo := {}
    let mut generated := 0
    for ci in md.constants do
      -- As in Lean.Environment.replay, compiler-only declarations do not
      -- participate in the new kernel environment.
      if ci.isUnsafe || ci.isPartial then
        generated := generated+1
      else if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Axiom declaration {ci.name}"
      else if env.contains ci.name then
        throw <| IO.userError s!"Re-imported declaration {ci.name}"
      else
        let key := privateToUserName ci.name
        if let some earlier := seen[key]? then
          throw <| IO.userError s!"Separate these modules: {ci.name} and {earlier}"
        seen := seen.insert key ci.name
        consts := consts.insert ci.name ci
    let t ← IO.monoMsNow
    env ← env.replay consts
    count := count + consts.size
    IO.println s!"{name} checked {consts.size} others {generated} ms {(← IO.monoMsNow)-t}"
    (← IO.getStdout).flush
  IO.println s!"REPLAY OK {entries.size} modules {count} declarations"


