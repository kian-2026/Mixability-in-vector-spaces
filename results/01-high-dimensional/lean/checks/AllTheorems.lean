import Lean
import Lean.Replay

/-!
Replay all theorem declarations in a list of local modules into an empty Lean kernel.
The list is read straight from the project sources by the calling script.
This program runs as a separate executable. No proof imports it.
-/
open Lean

def main (args : List String) : IO Unit := do
  let file :: targets :: [] := args
    | throw <| IO.userError "expected a file of local modules and a file of required results"
  let mods := (← IO.FS.lines file).map String.toName
  let required := (← IO.FS.lines targets).map String.toName
  if mods.isEmpty || required.isEmpty then throw <| IO.userError "Empty audit"
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) (mods.map fun m => {module := m}) {} 0
  let mut decls := #[]
  for m in mods do
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"Missing module {m}"
    for c in env.header.moduleData[i.toNat]!.constants do
      let n := c.name
      match c with
      | .axiomInfo _ => throw <| IO.userError s!"Local axiom {n}"
      | .thmInfo _ => decls := decls.push n
      | _ => pure ()
  let names := (Std.HashSet.ofArray (decls ++ required)).toArray.toList.mergeSort (fun a b => Name.quickCmp a b != .gt)
  IO.println s!"Modules: {mods.size}, local theorems (including internal): {decls.size}, required entries: {required.size}"
  let mut todo := names
  let mut deps : Std.HashMap Name ConstantInfo := {}
  let mut ax : List String := []
  let mut theorems := 0
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if deps.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial constant {n}"
    deps := deps.insert n ci
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      ax := n.toString :: ax
    | .inductInfo v => todo := v.all ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | .thmInfo _ => theorems := theorems + 1
    | _ => pure ()
    for d in ci.getUsedConstantsAsSet do
      if !deps.contains d then todo := d :: todo
  IO.println s!"Dependency closure: {deps.size} constants, {theorems} theorems"
  IO.println s!"Axioms: {ax}"
  (← IO.getStdout).flush
  let base ← mkEmptyEnvironment 0
  let fresh ← base.toKernelEnv.replay deps
  for n in names do
    let some (.thmInfo t) := fresh.find? n
      | throw <| IO.userError s!"Not a replayed theorem: {n}"
    let some (.thmInfo orig) := env.find? n
      | throw <| IO.userError s!"Not an input theorem: {n}"
    if t.type != orig.type || t.value != orig.value then
      throw <| IO.userError s!"Changed theorem: {n}"
  for n in required do IO.println s!"Kernel replay passed: {n}"
  IO.println s!"Identical types and proof terms: {names.length}"

