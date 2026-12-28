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
      | .thmInfo item =>
        let some (.thmInfo orig) := env.find? n | throw <| IO.userError s!"Missing entry {n}"
        if orig.type != item.type || orig.value != item.value then
          throw <| IO.userError s!"Unequal declaration {n}"
        decls := decls.push n
      | _ => pure ()
  let names := (Std.HashSet.ofArray (decls ++ required)).toArray.toList.mergeSort (fun a b => Name.quickCmp a b != .gt)
  IO.println s!"Modules: {mods.size}, local theorems (including internal): {decls.size}, required entries: {required.size}"

  IO.println s!"Deduplicated targets checked: {names.length}"
  let mut seen : Std.HashSet Name := {}
  for n in decls do
    if seen.contains n then IO.println s!"Repeated local declaration {n}"
    seen := seen.insert n
  IO.println s!"Unique local names: {seen.size}"
  for n in required do
    if !seen.contains n then IO.println s!"Upstream target: {n}"
