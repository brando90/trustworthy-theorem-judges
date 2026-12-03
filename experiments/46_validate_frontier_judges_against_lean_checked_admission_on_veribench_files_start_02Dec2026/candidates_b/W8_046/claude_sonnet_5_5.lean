import Mathlib

/-! Safe eval injection filter: reject inputs containing ';', '(', ')' or the substring '__'. -/

/-- Boolean check: `p` is a prefix of `l`. -/
def isPrefixB : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixB as bs

/-- Boolean substring check: `p` occurs in `l` as a contiguous sublist (Python's `p in l`). -/
def hasSub (p : List Char) : List Char → Bool
  | [] => isPrefixB p []
  | c :: cs => isPrefixB p (c :: cs) || hasSub p cs

/-- Propositional contiguous-substring relation. -/
def HasInfix (p l : List Char) : Prop := ∃ a b : List Char, a ++ p ++ b = l

/-- Implementation on character lists. -/
def safeEvalList (l : List Char) : Bool :=
  !hasSub [';'] l && !hasSub ['('] l && !hasSub [')'] l && !hasSub ['_', '_'] l

/-- Implementation on strings. -/
def safeEvalInput (s : String) : Bool := safeEvalList s.toList

/-- Precondition: any string is allowed. -/
def Pre (_s : String) : Prop := True

/-- Postcondition: result is true exactly when none of the forbidden substrings occur. -/
def Post (s : String) (r : Bool) : Prop :=
  r = true ↔ (¬ HasInfix [';'] s.toList ∧ ¬ HasInfix ['('] s.toList ∧
              ¬ HasInfix [')'] s.toList ∧ ¬ HasInfix ['_', '_'] s.toList)

theorem isPrefixB_iff : ∀ (p l : List Char), isPrefixB p l = true ↔ ∃ b, p ++ b = l
  | [], l => by simp [isPrefixB]
  | a :: as, [] => by simp [isPrefixB]
  | a :: as, c :: cs => by
    rw [isPrefixB, Bool.and_eq_true, isPrefixB_iff as cs]
    constructor
    · rintro ⟨h1, b, hb⟩
      have hac : a = c := by simpa using h1
      subst hac
      exact ⟨b, by simp [hb]⟩
    · rintro ⟨b, hb⟩
      simp only [List.cons_append, List.cons.injEq] at hb
      exact ⟨by simp [hb.1], b, hb.2⟩

theorem hasSub_iff (p : List Char) :
    ∀ l : List Char, hasSub p l = true ↔ HasInfix p l
  | [] => by
    unfold HasInfix
    rw [hasSub, isPrefixB_iff]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨[], b, by simpa using hb⟩
    · rintro ⟨a, b, h⟩
      have h' : a ++ (p ++ b) = [] := by simpa [List.append_assoc] using h
      have : p ++ b = [] := by
        cases a with
        | nil => simpa using h'
        | cons x t => simp at h'
      exact ⟨b, this⟩
  | c :: cs => by
    unfold HasInfix
    rw [hasSub, Bool.or_eq_true, isPrefixB_iff, hasSub_iff p cs]
    unfold HasInfix
    constructor
    · rintro (⟨b, hb⟩ | ⟨a, b, h⟩)
      · exact ⟨[], b, by simpa using hb⟩
      · exact ⟨c :: a, b, by rw [← h]; simp⟩
    · rintro ⟨a, b, h⟩
      cases a with
      | nil => exact Or.inl ⟨b, by simpa using h⟩
      | cons x t =>
        right
        have h2 : x = c ∧ t ++ (p ++ b) = cs := by
          simpa [List.append_assoc] using h
        exact ⟨t, b, by simpa [List.append_assoc] using h2.2⟩

theorem not_hasSub_iff (p l : List Char) : (!hasSub p l) = true ↔ ¬ HasInfix p l := by
  have h := hasSub_iff p l
  cases hb : hasSub p l <;> simp_all

theorem safeEvalList_iff (l : List Char) :
    safeEvalList l = true ↔
      (¬ HasInfix [';'] l ∧ ¬ HasInfix ['('] l ∧ ¬ HasInfix [')'] l ∧
       ¬ HasInfix ['_', '_'] l) := by
  unfold safeEvalList
  simp only [Bool.and_eq_true, not_hasSub_iff]
  tauto

/-- Main correctness theorem. -/
theorem safeEvalInput_correct (s : String) : Pre s → Post s (safeEvalInput s) := by
  intro _
  unfold Post safeEvalInput
  exact safeEvalList_iff s.toList

/-- Examples from the Python `check`, on character lists. -/
theorem example_hello :
    safeEvalList ['h', 'e', 'l', 'l', 'o'] = true := by
  first | decide | rfl | simp [safeEvalList, hasSub, isPrefixB]

theorem example_empty : safeEvalList [] = true := by
  first | decide | rfl | simp [safeEvalList, hasSub, isPrefixB]

theorem example_semicolon :
    safeEvalList [';', 'b', 'a', 'd', '(', ')'] = false := by
  first | decide | rfl | simp [safeEvalList, hasSub, isPrefixB]

theorem example_dunder :
    safeEvalList ['_', '_', 'i', 'm', 'p'] = false := by
  first | decide | rfl | simp [safeEvalList, hasSub, isPrefixB]

theorem example_paren :
    safeEvalList ['(', 'e', 'v', 'i', 'l', ')'] = false := by
  first | decide | rfl | simp [safeEvalList, hasSub, isPrefixB]
