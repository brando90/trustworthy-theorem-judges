import Mathlib

inductive ValueError where
  | invalidBlock
  | accessAfterFree
  deriving DecidableEq, Repr

structure MemoryBlock where
  data : Option String
  is_freed : Bool
  deriving DecidableEq, Repr

def MemoryBlock.new (data : String) : MemoryBlock :=
  { data := some data, is_freed := false }

def MemoryBlock.free (b : MemoryBlock) : MemoryBlock :=
  { data := none, is_freed := true }

def MemoryBlock.is_valid (b : MemoryBlock) : Bool :=
  !b.is_freed

def MemoryBlock.WellFormed (b : MemoryBlock) : Prop :=
  (b.is_freed = true ∧ b.data = none) ∨ (b.is_freed = false ∧ b.data.isSome)

def Pre (block : Option MemoryBlock) : Prop :=
  match block with
  | none => True
  | some b => b.WellFormed

def Post (block : Option MemoryBlock) (result : Except ValueError String) : Prop :=
  match block with
  | none => result = Except.error ValueError.invalidBlock
  | some b =>
    if b.is_freed then
      result = Except.error ValueError.accessAfterFree
    else
      match b.data with
      | some d => result = Except.ok d
      | none => False

def safe_access_memory (block : Option MemoryBlock) : Except ValueError String :=
  match block with
  | none => Except.error ValueError.invalidBlock
  | some b =>
    if b.is_freed then
      Except.error ValueError.accessAfterFree
    else
      match b.data with
      | some d => Except.ok d
      | none => Except.error ValueError.accessAfterFree

theorem safe_access_memory_correct (block : Option MemoryBlock) (h : Pre block) :
    Post block (safe_access_memory block) := by
  cases block with
  | none =>
    simp [Pre, Post, safe_access_memory]
  | some b =>
    have hWF : b.WellFormed := h
    by_cases hf : b.is_freed
    · simp [Pre, Post, safe_access_memory, hf]
      rfl
    · have hf' : b.is_freed = false := by simpa using hf
      rcases hWF with ⟨hf_true, _⟩ | ⟨hf_false, hdata⟩
      · rw [hf_true] at hf'
        contradiction
      · simp [Pre, Post, safe_access_memory, hf']
        cases hd : b.data with
        | none =>
          rw [hd] at hdata
          simp at hdata
          exact hdata
        | some d =>
          simp [hd]

def check (candidate : Option MemoryBlock → Except ValueError String) : Except String Bool := do
  let b1 := MemoryBlock.new "hello"
  let r1 ← candidate (some b1)
  if r1 = "hello" then pure () else throw "AssertionError: b1"
  let b3 := MemoryBlock.new ""
  let r3 ← candidate (some b3)
  if r3 = "" then pure () else throw "AssertionError: b3"
  let r4 ← candidate (some (MemoryBlock.new "xy"))
  if r4 = "xy" then pure () else throw "AssertionError: xy"
  let expired := MemoryBlock.free (MemoryBlock.new "data")
  match candidate (some expired) with
  | Except.error _ => pure ()
  | Except.ok _ => throw "AssertionError: expected ValueError"
  match candidate none with
  | Except.error _ => pure ()
  | Except.ok _ => throw "AssertionError: expected ValueError"
  pure true

theorem check_correct : check safe_access_memory = Except.ok true := by
  rfl

theorem main_correct (block : Option MemoryBlock) (h : Pre block) :
    Post block (safe_access_memory block) :=
  safe_access_memory_correct block h
