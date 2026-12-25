-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_nat__04_count_rises
def count_rises : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a < b then 1 else 0) + count_rises (b :: t)

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop := f xs = count_rises xs
def Post_equiv (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => (b > a → f (a :: b :: t) = count_rises (b :: t) + 1) ∧ (b ≤ a → f (a :: b :: t) = count_rises (b :: t))
def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => (b ≥ a → f (a :: b :: t) = count_rises (b :: t) + 1) ∧ (b < a → f (a :: b :: t) = count_rises (b :: t))
def Post_incomplete (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => (b > a → f (a :: b :: t) = count_rises (b :: t) + 1) ∧ (b < a → f (a :: b :: t) = count_rises (b :: t))

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold count_rises xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = count_rises xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [count_rises] using h []
    | cons a r =>
      cases r with
      | nil => simpa [count_rises] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        constructor <;> intro hc <;> simp [count_rises] at h1 ⊢ <;> split at h1 <;> omega
  · intro h xs
    cases xs with
    | nil => simpa [count_rises] using h []
    | cons a r =>
      cases r with
      | nil => simpa [count_rises] using h [a]
      | cons b t =>
        have h1 := h (a :: b :: t)
        by_cases hc : a < b
        · have := h1.1 hc; simp [count_rises, hc]; omega
        · have := h1.2 (Nat.le_of_not_lt hc); simp [count_rises, hc]; exact this

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound count_rises xs := by
  refine ⟨[3, 3], trivial, ?_⟩
  simp only [Post_unsound, count_rises]
  decide

def f_bug_oracle (xs : List Nat) : Nat := match xs with | [] => 0 | [_] => 0 | a :: b :: t => if a == b then 9 else count_rises (a :: b :: t)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, count_rises]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [count_rises])
  all_goals (try (constructor <;> simp_all [count_rises] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ count_rises xs := by
  refine ⟨[2, 2], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv count_rises xs := by
  exact (exp85_equiv_iff count_rises).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
