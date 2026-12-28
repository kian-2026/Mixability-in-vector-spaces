import Lean
import Lean.Replay

/-!
Replay the transitive constants of named theorems into an empty Lean kernel.
This program runs as a separate executable. No proof imports it.
-/
open Lean

def main (args : List String) : IO Unit := do
  let mod :: target :: other := args
    | throw <| IO.userError "expected a module and one or more theorem names"
  let names := (target :: other).map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := false) #[{module := mod.toName}] {} 0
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
    IO.println s!"Kernel replay passed: {n}"
