import Lean.Replay
import Lean.CoreM

/-!
Run the Lean 4.36 kernel replay API for one module per process. This avoids
sharing or manually releasing imported regions across concurrent replays.
The loader follows LeanChecker.lean in the Lean distribution (Apache-2.0,
copyright 2023 Kim Morrison, authors Kim Morrison and Sebastian Ullrich).
-/

open Lean

def main (args : List String) : IO Unit := do
  let [target] := args | throw (IO.userError "Expected one Lean module name")
  initSearchPath (← findSysroot)
  let path ← findOLean target.toName
  let paths := #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw (IO.userError s!"Cannot load {target}")
  let some (header, _) := parts[0]? | throw (IO.userError s!"Missing header for {target}")
  let (_, imports) ← (importModulesCore header.imports).run
  let env ← finalizeImport imports header.imports {} 0 false false (isModule := true)
  let mut decls := ∅
  for c in data.constants do
    decls := decls.insert c.name c
  discard <| env.toKernelEnv.replay decls
  IO.println s!"Replayed {target} ({data.constants.size} declarations)"
