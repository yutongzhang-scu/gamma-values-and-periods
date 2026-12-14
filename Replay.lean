import Mathlib
import Lean.Replay

open Lean

/- Read only the compiled project declarations. Replay them in a kernel
environment that starts with Mathlib and does not import GammaPeriods. -/
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  if env.header.moduleNames.any ((`GammaPeriods).isPrefixOf ·) then
    throwError "Expected a base environment without project imports"
  let root ← IO.FS.readFile "GammaPeriods.lean"
  let modules := ((root.splitOn "\n").filter (·.startsWith "import ")).map
    (fun line ↦ (line.drop 7).toString.trimAscii.toString.toName) ++ [`GammaPeriods]
  if modules.length != 144 then throwError "Unexpected number of project modules"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut total := 0
  for mod in modules do
    let file ← findOLean mod
    let (md, _) ← readModuleData file
    for ci in md.constants do
      if (ci.isUnsafe || ci.isPartial) && ci.name.toString.endsWith "._unsafe_rec" then
        logInfo m!"Compiler recursion helper excluded from replay: {ci.name}"
        continue
      if ci.isUnsafe || ci.isPartial then
        throwError "Unexpected non-total declaration {ci.name}"
      if ci.isAxiom then
        throwError "Unexpected primitive declaration {ci.name}"
      total := total + 1
      if let some old := decls[ci.name]? then
        unless old.type == ci.type && old.value? == ci.value? do
          throwError "Different declarations with the same name {ci.name}"
      decls := decls.insert ci.name ci
  if decls.isEmpty then throwError "No project declarations found"
  let checked ← env.toKernelEnv.replay decls
  for (name, _) in decls.toList do
    unless (checked.find? name).isSome do
      throwError "Missing declaration after replay {name}"
  logInfo m!"PASS | replayed {modules.length} modules | {total} declarations | {decls.size} distinct names"
