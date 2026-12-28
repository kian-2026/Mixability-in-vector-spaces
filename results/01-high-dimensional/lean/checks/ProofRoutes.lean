import Lean

/-! Check that the geometric and the two numerical routes use their
own upstream constants. Stop traversal at non-project declarations. -/
open Lean

def route (env : Environment) (own : Std.HashSet Name)
    (root : Name) (required forbidden : List Name) : IO Unit := do
  let mut todo := [root]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    unless own.contains n do continue
    let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    for u in c.getUsedConstantsAsSet do
      if !seen.contains u then todo := u :: todo
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"{root} did not use {n}"
  for n in forbidden do
    if seen.contains n then throw <| IO.userError s!"{root} also used {n}"
  IO.println s!"{root} verified. Uses {required}. Avoids {forbidden}."

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected a list of modules"
  let mods := (← IO.FS.lines file).map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) (mods.map fun m => {module := m}) {} 0
  let mut own := {}
  for m in mods do
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    for c in env.header.moduleData[i.toNat]!.constants do
      own := Std.HashSet.insert own c.name
  let g := `KLS.klsConjecture
  let p := `KLS149963.universalPoincareUpper_lt_fifteen
  let q := `KLSConstantImprovement.OriginalQuartic13999Endpoint.universal_poincare_lt_fourteen
  let main := `ConvexMix.Body.theorem1_verified
  let tr := `ConvexMix.Body.volume_transport
  let rows := `ConvexMix.Body.four_rows_transport
  route env own `ConvexMix.Body.theorem1_ambient [main,g] [p,q,rows]
  if mods.contains `Threshold14000 then
    route env own `ConvexMix.Body.realization14000 [p,tr,rows] [g,q,main]
  if mods.contains `Threshold9000 then
    route env own `ConvexMix.Body.realization9000 [q,tr,rows] [g,p,main]
