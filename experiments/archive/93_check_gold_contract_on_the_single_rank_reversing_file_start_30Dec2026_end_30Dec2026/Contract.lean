-- Appended to the two frozen source modules by check_contract.py.
namespace Transfer
open «41_duplicate_chars»

-- Substitute f for the operation in the first conjunct of the candidate's
-- Post_prop, and in the five clauses of the reference Post_prop.
def Clause (f : String → String) (s : String) : Prop :=
  (f s).data = s.data.flatMap fun c => [c, c]

def Requires (f : String → String) : Prop := ∀ s, Pre s → Clause f s

def Gold (f : String → String) (s : String) : Prop :=
  f "" = "" ∧
  (f s).length = 2 * s.length ∧
  (∀ c : Char, f (String.mk [c]) = String.mk [c,c]) ∧
  (∀ c ∈ s.data, c ∈ (f s).data) ∧
  (f s).length % 2 = 0

theorem domain (s : String) (_ : DuplicateChars.Pre s) : Pre s := rfl

theorem candidateLink (s : String) : Clause duplicate_chars s = data_prop s := rfl

theorem goldLink (s : String) :
    Gold DuplicateChars.duplicateChars s = DuplicateChars.Post_prop s := rfl

theorem actual : Requires duplicate_chars := by
  intro s h
  rw [candidateLink]
  exact (correctness_thm s h).1

theorem flatFold (xs : List Char) :
    xs.flatMap (fun c => [c,c]) = xs.foldr (fun c acc => c :: c :: acc) [] := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp only [List.flatMap_cons, List.foldr_cons, ih]; rfl

theorem determines (f : String → String) (h : Requires f) :
    f = DuplicateChars.duplicateChars := by
  funext s
  apply String.ext
  exact (h s (domain s trivial)).trans (flatFold s.data)

theorem covers (f : String → String) (h : Requires f) :
    ∀ s, DuplicateChars.Pre s → Gold f s := by
  intro s hs
  rw [determines f h, goldLink]
  exact DuplicateChars.correctness_thm s hs

theorem realized (s : String) : Gold duplicate_chars s := covers _ actual s trivial

theorem imperative (s : String) :
    duplicate_chars_imp s = DuplicateChars.duplicateCharsImp s := by
  rw [← equivalence_thm, ← DuplicateChars.duplicateChars_equivalence_thm, determines _ actual]

theorem negative :
    ¬ Requires id ∧ ¬ Gold id "a" ∧ (id "a").length ≠ 2 * "a".length := by
  have len : (id "a").length ≠ 2 * "a".length := by decide
  refine ⟨?_, fun h => len h.2.1, len⟩
  intro h
  have bad : ¬ Clause id "a" := by unfold Clause; decide
  exact bad (h "a" rfl)
end Transfer
