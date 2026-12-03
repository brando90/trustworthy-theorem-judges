import Mathlib

/-- Result of running a subprocess (abstracted). -/
inductive RunResult where
  | ok (stdout : String)
  | failed (stderr : String)
  | notFound
  deriving Repr

/-- The external environment: `shlex.split` and `subprocess.run`. -/
structure Env where
  split : String → Except String (List String)
  run : List String → RunResult

def commandMap (n : String) : Option (List String) :=
  if n = "list" then some ["ls", "--"]
  else if n = "count" then some ["wc", "-l", "--"]
  else if n = "search" then some ["grep", "-r", "--"]
  else none

/-- Build the argv: base plus shlex-split arguments if args is non-blank. -/
def parseArgs (env : Env) (base : List String) (args : String) : Except String (List String) :=
  if args.trim ≠ "" then
    match env.split args with
    | .ok l => .ok (base ++ l)
    | .error e => .error e
  else .ok base

def execute (env : Env) (cmd args : String) : String :=
  match commandMap cmd with
  | none => "Error: Unknown command"
  | some base =>
    match parseArgs env base args with
    | .error e => "Error: Invalid arguments - " ++ e
    | .ok argv =>
      match env.run argv with
      | .ok out => out
      | .failed err => "Error: " ++ (if err ≠ "" then err.trim else "Command failed")
      | .notFound => "Error: Command not found"

def Pre (_env : Env) (_cmd _args : String) : Prop := True

def Post (env : Env) (cmd args out : String) : Prop :=
  (commandMap cmd = none → out = "Error: Unknown command") ∧
  (∀ base e, commandMap cmd = some base → parseArgs env base args = .error e →
      out = "Error: Invalid arguments - " ++ e) ∧
  (∀ base argv, commandMap cmd = some base → parseArgs env base args = .ok argv →
      (∀ o, env.run argv = .ok o → out = o) ∧
      (∀ s, env.run argv = .failed s →
        out = "Error: " ++ (if s ≠ "" then s.trim else "Command failed")) ∧
      (env.run argv = .notFound → out = "Error: Command not found"))

theorem execute_correct (env : Env) (cmd args : String)
    (h : Pre env cmd args) : Post env cmd args (execute env cmd args) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    simp [execute, hc]
  · intro base e hb he
    simp [execute, hb, he]
  · intro base argv hb ha
    refine ⟨?_, ?_, ?_⟩
    · intro o ho
      simp [execute, hb, ha, ho]
    · intro s hs
      simp [execute, hb, ha, hs]
    · intro hn
      simp [execute, hb, ha, hn]

theorem commandMap_list : commandMap "list" = some ["ls", "--"] := by
  simp [commandMap]

theorem commandMap_count : commandMap "count" = some ["wc", "-l", "--"] := by
  simp [commandMap]

theorem commandMap_search : commandMap "search" = some ["grep", "-r", "--"] := by
  simp [commandMap]

theorem commandMap_unknown (cmd : String) (h1 : cmd ≠ "list") (h2 : cmd ≠ "count")
    (h3 : cmd ≠ "search") : commandMap cmd = none := by
  simp [commandMap, h1, h2, h3]

theorem execute_unknown (env : Env) (cmd args : String) (h1 : cmd ≠ "list")
    (h2 : cmd ≠ "count") (h3 : cmd ≠ "search") :
    execute env cmd args = "Error: Unknown command" := by
  simp [execute, commandMap_unknown cmd h1 h2 h3]
