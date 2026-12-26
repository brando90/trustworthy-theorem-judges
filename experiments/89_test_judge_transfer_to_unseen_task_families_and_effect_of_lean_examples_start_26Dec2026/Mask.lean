import Mathlib
import Plausible

open Lean Parser
-- Enable the scoped list permutation notation used in ordinary signatures.
-- No declaration from a submitted file is elaborated.
open List

private def offset (p : Option String.Pos) : Int :=
  match p with
  | some v => Int.ofNat v.byteIdx
  | none => -1

private partial def scan (s : Syntax) (depth : Nat := 0) : Array Json := Id.run do
  let kind := s.getKind.toString
  let mut result := #[]
  if depth == 0 || kind == "lemma" || kind.startsWith "Lean.Parser.Command." then
    result := result.push (toJson (depth, kind, offset s.getPos?, offset s.getTailPos?))
  if depth > 6 || kind == "Lean.Parser.Command.moduleDoc" || kind.startsWith "Lean.Parser.Command.declVal" then return result
  for t in s.getArgs do
    result := result ++ (scan t (depth+1))
  return result

set_option maxHeartbeats 0 in
run_cmd do
  let fileList ← IO.getEnv "MASK_FILES"
  let some fs := fileList | throwError "MASK_FILES is required"
  let pm : ParserModuleContext := {env := ← getEnv, options := ← getOptions}
  for path in fs.splitOn "\n" do
    let src ← IO.FS.readFile path
    let ctx := mkInputContext src path false
    let (_, initial, msgs) ← parseHeader ctx
    let mut state := initial
    let mut log := msgs
    let mut terminal := false
    for _ in [:2000] do
      let (cmd, st', log') := parseCommand ctx pm state log
      log := log'
      if isTerminalCommand cmd then
        terminal := true
        break
      if st'.pos.byteIdx <= state.pos.byteIdx then throwError "nonadvancing command"
      state := st'
      IO.println ("TREE " ++ (toJson (scan cmd)).compress)
    if !terminal then throwError "command limit exceeded"
    if log.hasErrors then
      for m in log.toList do
        IO.println ("ERR " ++ (toJson (← m.toString)).compress)
    IO.println "DONE"
