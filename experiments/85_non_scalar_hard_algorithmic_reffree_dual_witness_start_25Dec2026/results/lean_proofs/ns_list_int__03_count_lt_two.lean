-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_int__03_count_lt_two
def count_lt_two : List Int → Nat
  | [] => 0
  | x :: t => (if x - 2 < 0 then 1 else 0) + count_lt_two t

def Pre (xs : List Int) : Prop := True
def Post_gold (f : List Int → Nat) (xs : List Int) : Prop := f xs = count_lt_two xs
def Post_equiv (f : List Int → Nat) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => (x ≤ 1 → f (x :: t) = count_lt_two t + 1) ∧ (x ≥ 2 → f (x :: t) = count_lt_two t)
def Post_unsound (f : List Int → Nat) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => (x ≤ 2 → f (x :: t) = count_lt_two t + 1) ∧ (x ≥ 3 → f (x :: t) = count_lt_two t)
def Post_incomplete (f : List Int → Nat) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => (x ≤ 0 → f (x :: t) = count_lt_two t + 1) ∧ (x ≥ 2 → f (x :: t) = count_lt_two t)

theorem exp85_gold_sound : ∀ (xs : List Int), Pre xs → Post_gold count_lt_two xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Int → Nat), (∀ (xs : List Int), Pre xs → Post_gold f xs) → (∀ (xs : List Int), Pre xs → f xs = count_lt_two xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Int → Nat), (∀ (xs : List Int), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Int), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [count_lt_two] using h []
    | cons x t =>
      have h1 := h (x :: t)
      constructor <;> intro hc <;> simp [count_lt_two] at h1 ⊢ <;> split at h1 <;> omega
  · intro h xs
    cases xs with
    | nil => simpa [count_lt_two] using h []
    | cons x t =>
      have h1 := h (x :: t)
      by_cases hc : x ≤ 1
      · have := h1.1 hc; simp [count_lt_two]; split <;> omega
      · have := h1.2 (by omega); simp [count_lt_two]; split <;> omega

theorem exp85_unsound_witness : ∃ (xs : List Int), Pre xs ∧ ¬ Post_unsound count_lt_two xs := by
  refine ⟨([(2 : Int)] : List Int), trivial, ?_⟩
  simp only [Post_unsound, count_lt_two]
  decide

def f_bug_oracle (xs : List Int) : Nat := match xs with | [] => 0 | x :: t => if x == 1 then 9 else count_lt_two (x :: t)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Int), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, count_lt_two]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [count_lt_two])
  all_goals (try (constructor <;> simp_all [count_lt_two] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Int), Pre xs ∧ f_bug_oracle xs ≠ count_lt_two xs := by
  refine ⟨([(1 : Int)] : List Int), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Int), Pre xs → Post_equiv count_lt_two xs := by
  exact (exp85_equiv_iff count_lt_two).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
