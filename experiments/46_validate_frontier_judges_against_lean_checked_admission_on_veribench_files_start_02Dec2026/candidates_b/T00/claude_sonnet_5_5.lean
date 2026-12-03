import Mathlib

/-- Python's `str.isdigit` is modelled as an arbitrary character predicate `isDig`.
Python's version is Unicode-aware, so the predicate is a parameter. `Char.isDigit`
(ASCII digits) is one possible instance. -/

/-- Input is either a string (`some s`) or a non-string value (`none`). -/
def Pre (x : Option String) : Prop := x.isSome = true

/-- The implementation: `none` (non-string input) yields an error (ValueError),
otherwise keep in order the characters that are not digits. -/
def removeDigits (isDig : Char → Bool) (x : Option String) : Except String String :=
  match x with
  | none => Except.error "Input must be a string"
  | some s => Except.ok (String.mk (s.toList.filter fun c => !isDig c))

/-- Postcondition: for a string input the result is a subsequence of the input,
contains no digit characters, and is the largest such subsequence (any
digit-free subsequence of the input is a subsequence of the result).
For non-string input a ValueError is raised. -/
def Post (isDig : Char → Bool) (x : Option String) (r : Except String String) : Prop :=
  match x with
  | none => r = Except.error "Input must be a string"
  | some s =>
      ∃ t : String, r = Except.ok t ∧
        t.toList.Sublist s.toList ∧
        (∀ c ∈ t.toList, isDig c = false) ∧
        (∀ l : List Char, l.Sublist s.toList → (∀ c ∈ l, isDig c = false) →
            l.Sublist t.toList)

theorem removeDigits_none (isDig : Char → Bool) :
    removeDigits isDig none = Except.error "Input must be a string" := rfl

theorem removeDigits_correct (isDig : Char → Bool) (x : Option String) (h : Pre x) :
    Post isDig x (removeDigits isDig x) := by
  cases x with
  | none => simp [Pre] at h
  | some s =>
    refine ⟨String.mk (s.toList.filter fun c => !isDig c), rfl, ?_, ?_, ?_⟩
    · exact List.filter_sublist
    · intro c hc
      have hc' : c ∈ s.toList.filter (fun c => !isDig c) := hc
      have := (List.mem_filter.mp hc').2
      simpa using this
    · intro l hl hd
      have h1 := hl.filter (fun c => !isDig c)
      have h2 : List.filter (fun c => !isDig c) l = l :=
        List.filter_eq_self.mpr (by intro c hc; simpa using hd c hc)
      rw [h2] at h1
      exact h1

theorem removeDigits_length_le (isDig : Char → Bool) (s : String) :
    ∃ t, removeDigits isDig (some s) = Except.ok t ∧ t.length ≤ s.length := by
  refine ⟨String.mk (s.toList.filter fun c => !isDig c), rfl, ?_⟩
  have := List.length_filter_le (fun c => !isDig c) s.toList
  simpa [String.length] using this
