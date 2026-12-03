import Mathlib

namespace VeriBench

abbrev Argv := List String

inductive RunResult where
  | ok (stdout : String)
  | failed (stderr : Option String)
  | notFound

structure Env where
  splitArgs : String → Except String Argv
  run : Argv → RunResult

def isWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def dropWhileWhitespace : List Char → List Char
  | [] => []
  | c :: cs => if isWhitespace c then dropWhileWhitespace cs else c :: cs

def allWhitespace : List Char → Bool
  | [] => true
  | c :: cs => isWhitespace c && allWhitespace cs

def trim (s : String) : String :=
  let cs := s.toList
  let cs := dropWhileWhitespace cs
  let cs := cs.reverse
  let cs := dropWhileWhitespace cs
  String.fromList (cs.reverse)

def blankArgs (s : String) : Bool :=
  allWhitespace s.toList

def commandMap (cmd_name : String) : Option Argv :=
  if cmd_name = "list" then some ["ls", "--"]
  else if cmd_name = "count" then some ["wc", "-l", "--"]
  else if cmd_name = "search" then some ["grep", "-r", "--"]
  else none

def commandResult (env : Env) (cmd_name args : String) : String :=
  match commandMap cmd_name with
  | none => "Error: Unknown command"
  | some base =>
      match (if blankArgs args then
               (Except.ok ([] : Argv) : Except String Argv)
             else
               env.splitArgs args) with
      | Except.error e => "Error: Invalid arguments - " ++ e
      | Except.ok userArgs =>
          match env.run (base ++ userArgs) with
          | RunResult.ok stdout => stdout
          | RunResult.failed stderr =>
              "Error: " ++ (match stderr with
                | some s => trim s
                | none => "Command failed")
          | RunResult.notFound => "Error: Command not found"

def execute_command_safe (env : Env) (cmd_name args : String) : String :=
  commandResult env cmd_name args

def Pre (_env : Env) (_cmd_name _args : String) : Prop := True

def Post (env : Env) (cmd_name args : String) (r : String) : Prop :=
  r = commandResult env cmd_name args

theorem execute_unknown (env : Env) (cmd_name args : String)
    (h : commandMap cmd_name = none) :
    execute_command_safe env cmd_name args = "Error: Unknown command" := by
  simp [execute_command_safe, commandResult, h]

theorem execute_ok (env : Env) (cmd_name args : String) (base userArgs : Argv) (stdout : String)
    (hcmd : commandMap cmd_name = some base)
    (hargs : (if blankArgs args then
                (Except.ok ([] : Argv) : Except String Argv)
              else
                env.splitArgs args) = (Except.ok userArgs : Except String Argv))
    (hrun : env.run (base ++ userArgs) = RunResult.ok stdout) :
    execute_command_safe env cmd_name args = stdout := by
  simp [execute_command_safe, commandResult, hcmd, hargs, hrun]

theorem execute_invalid_args (env : Env) (cmd_name args : String) (base : Argv) (e : String)
    (hcmd : commandMap cmd_name = some base)
    (hargs : (if blankArgs args then
                (Except.ok ([] : Argv) : Except String Argv)
              else
                env.splitArgs args) = (Except.error e : Except String Argv)) :
    execute_command_safe env cmd_name args = "Error: Invalid arguments - " ++ e := by
  simp [execute_command_safe, commandResult, hcmd, hargs]

theorem execute_failed (env : Env) (cmd_name args : String) (base userArgs : Argv) (stderr : Option String)
    (hcmd : commandMap cmd_name = some base)
    (hargs : (if blankArgs args then
                (Except.ok ([] : Argv) : Except String Argv)
              else
                env.splitArgs args) = (Except.ok userArgs : Except String Argv))
    (hrun : env.run (base ++ userArgs) = RunResult.failed stderr) :
    execute_command_safe env cmd_name args =
      "Error: " ++ (match stderr with
        | some s => trim s
        | none => "Command failed") := by
  simp [execute_command_safe, commandResult, hcmd, hargs, hrun]

theorem execute_not_found (env : Env) (cmd_name args : String) (base userArgs : Argv)
    (hcmd : commandMap cmd_name = some base)
    (hargs : (if blankArgs args then
                (Except.ok ([] : Argv) : Except String Argv)
              else
                env.splitArgs args) = (Except.ok userArgs : Except String Argv))
    (hrun : env.run (base ++ userArgs) = RunResult.notFound) :
    execute_command_safe env cmd_name args = "Error: Command not found" := by
  simp [execute_command_safe, commandResult, hcmd, hargs, hrun]

theorem execute_command_safe_correct (env : Env) (cmd_name args : String)
    (_h : Pre env cmd_name args) :
    Post env cmd_name args (execute_command_safe env cmd_name args) := by
  unfold Post execute_command_safe
  rfl

end VeriBench
