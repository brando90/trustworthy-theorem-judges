-- 12-03-2026: adapted from sibling cert-judge Exp91 after Exp51 prereg push.
import Mathlib
open Lean
partial def syntaxDepth (s : Syntax) : Nat :=
  1 + s.getArgs.foldl (fun n child => max n (syntaxDepth child)) 0
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  let mut env ← importModules (loadExts := true) #[{ module := `Mathlib }] {} 0
  for ext in (← scopedEnvExtensionsRef.get) do
    env := ext.activateScoped env `List
  for path in args do
    try
      let stx ← Parser.testParseFile env path
      IO.println (Json.compress (Json.mkObj [("path", toJson path), ("depth", toJson (syntaxDepth stx.raw))]))
    catch _ =>
      IO.println (Json.compress (Json.mkObj [("path", toJson path), ("error", toJson "parse_failed")]))
