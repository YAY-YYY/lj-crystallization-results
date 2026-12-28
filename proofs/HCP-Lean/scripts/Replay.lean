import Lean.Replay
import Lean.Environment
import Lean.Util.Path

/-!
An additional, independent pass over project declarations.
The input environment is only used to retrieve object data in dependency order.
The receiving environment contains the external dependencies alone. No local
declaration is present before replay. This tool is never imported by a proof.
-/
open Lean

def localModule (n : Name) : Bool := (`LJ).isPrefixOf n

def identicalTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x == y
  | _, _ => false

def replayOne (env : Environment) (m : Name) (data : ModuleData) :
    IO (Environment × Nat × Nat × Nat) := do
  let mut records : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut same := 0
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then
      -- Code-generation specializations cannot be premises of a safe proof.
      let tail := ci.name.getString!
      if ci.isUnsafe && (tail == "_cstage1" || tail == "_cstage2" ||
          tail.startsWith "_spec_" || tail.startsWith "_elambda_") then continue
      if ci.isPartial && tail == "_unsafe_rec" then continue
      throw (IO.userError s!"unexpected unsafe or partial declaration in {m}: {ci.name}")
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"axiom in {m}: {ci.name}")
    if ci.getUsedConstantsAsSet.contains `sorryAx then
      throw (IO.userError s!"unproved declaration in {m}: {ci.name}")
    if let some old := env.toKernelEnv.constants.find? ci.name then
      -- The same equation theorem may be realized in two independent imports.
      if identicalTheorem old ci then
        same := same + 1
        continue
      throw (IO.userError s!"different declarations of {ci.name} in {m}")
    if records.contains ci.name then throw (IO.userError s!"duplicate {ci.name} inside {m}")
    if let .thmInfo _ := ci then proofs := proofs + 1
    records := records.insert ci.name ci
  -- Module-private names are distinct in the kernel, while elaboration's
  -- per-module index erases their module prefixes. Keep the checked kernel
  -- environment and start a fresh index at this exact module boundary.
  let checked ← Environment.replay records env
  let result := Environment.ofKernelEnv checked.toKernelEnv
  for ci in data.constants do
    if !(ci.isUnsafe || ci.isPartial) && (result.toKernelEnv.constants.find? ci.name).isNone then
      throw (IO.userError s!"declaration not replayed in {m}: {ci.name}")
  return (result, records.size, proofs, same)

def runChecks (packages : Array Import) (size : Nat)
    (read : Nat → IO (Name × ModuleData)) : IO Unit := do
  if size == 0 then throw (IO.userError "no declarations to check")
  let mut env ← importModules packages {} (trustLevel := 0)
  if env.header.moduleNames.any localModule then throw (IO.userError "unexpected local dependency")
  IO.println s!"Lean {Lean.versionString} kernel replay, trust level {env.header.trustLevel}, modules {size}"
  (← IO.getStdout).flush
  let mut n := 0
  let mut k := 0
  let mut compiled := 0
  let mut copies := 0
  let mut seen : NameSet := {}
  for j in [:size] do
    let (m, data) ← read j
    if !localModule m || seen.contains m then throw (IO.userError s!"unexpected module {m}")
    for imp in data.imports do
      unless seen.contains imp.module || env.header.moduleNames.contains imp.module do
        throw (IO.userError s!"missing import {imp.module} of {m}")
    let start ← IO.monoMsNow
    let (next, count, proofs, same) ← replayOne env m data
    env := next
    n := n + count
    k := k + proofs
    compiled := compiled + data.constants.size - count - same
    copies := copies + same
    seen := seen.insert m
    IO.println s!"{j+1}/{size} {m} {count} declarations {proofs} theorems {((← IO.monoMsNow)-start)} ms"
    (← IO.getStdout).flush
  if seen.contains `LJ.Theorem1 then
    for name in [`LJ.two_site_hcp, `LJ.two_site_points_explicit, `LJ.theorem_one, `LJ.minimum_unique] do
      unless (env.toKernelEnv.constants.find? name).isSome do throw (IO.userError s!"missing {name}")
  if seen.contains `LJ.Crystal then
    for name in [`LJ.arbitrary_periodic, `LJ.hcp_minimizers, `LJ.primitive_minimizer] do
      unless (env.toKernelEnv.constants.find? name).isSome do throw (IO.userError s!"missing {name}")
  IO.println s!"Excluded {compiled} compiler implementation details flagged as unsafe or partial."
  IO.println s!"Found {copies} repeated identical theorem records."
  IO.println s!"PASS: {size} modules, {n} declarations, {k} theorems"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let "stream" :: count :: packages := args then
    let some size := count.toNat? | throw (IO.userError "expected a module count")
    let input ← IO.getStdin
    let imports := packages.toArray.map fun m => ({ module := m.toName } : Import)
    runChecks imports size fun _ => do
      let name := (← input.getLine).trim
      let path := (← input.getLine).trim
      if name.isEmpty || path.isEmpty then throw (IO.userError "incomplete module stream")
      let (data, _) ← readModuleData path
      return (name.toName, data)
    return
  let roots := if args.isEmpty then [`LJ.Crystal, `LJ] else args.map String.toName
  if !roots.all localModule then throw (IO.userError "expected names of LJ modules")
  let src ← importModules (roots.toArray.map fun m => { module := m }) {} (trustLevel := 0)
  let mut packages : Array Import := #[]
  let mut modules := #[]
  for m in src.header.moduleNames, data in src.header.moduleData do
    if localModule m then
      modules := modules.push (m, data)
      for imp in data.imports do
        if !localModule imp.module && !packages.any (·.module == imp.module) then
          packages := packages.push {module := imp.module}
  runChecks packages modules.size fun i => return modules[i]!
