-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_pair__04_count_valid_iv
def count_valid_iv : List (Nat × Nat) → Nat
  | [] => 0
  | (lo, hi) :: t => (if lo ≤ hi then 1 else 0) + count_valid_iv t

def Pre (ps : List (Nat × Nat)) : Prop := True
def Post_gold (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := f ps = count_valid_iv ps
def Post_equiv (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (lo, hi) :: t => (hi ≥ lo → f ((lo, hi) :: t) = count_valid_iv t + 1) ∧ (hi < lo → f ((lo, hi) :: t) = count_valid_iv t)
def Post_unsound (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (lo, hi) :: t => (hi > lo → f ((lo, hi) :: t) = count_valid_iv t + 1) ∧ (hi ≤ lo → f ((lo, hi) :: t) = count_valid_iv t)
def Post_incomplete (f : List (Nat × Nat) → Nat) (ps : List (Nat × Nat)) : Prop := match ps with | [] => f [] = 0 | (lo, hi) :: t => (hi > lo → f ((lo, hi) :: t) = count_valid_iv t + 1) ∧ (hi < lo → f ((lo, hi) :: t) = count_valid_iv t)

theorem exp85_gold_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_gold count_valid_iv ps := by
  intro ps _
  rfl

theorem exp85_gold_unique : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) → (∀ (ps : List (Nat × Nat)), Pre ps → f ps = count_valid_iv ps) := by
  intro f h ps hp
  exact h ps hp

theorem exp85_equiv_iff : ∀ (f : List (Nat × Nat) → Nat), (∀ (ps : List (Nat × Nat)), Pre ps → Post_gold f ps) ↔ (∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv f ps) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h ps
    cases ps with
    | nil => simpa [count_valid_iv] using h []
    | cons lh t =>
      rcases lh with ⟨lo, hi⟩
      have h1 := h ((lo, hi) :: t)
      constructor <;> intro hc <;> simp [count_valid_iv] at h1 ⊢ <;> split at h1 <;> omega
  · intro h ps
    cases ps with
    | nil => simpa [count_valid_iv] using h []
    | cons lh t =>
      rcases lh with ⟨lo, hi⟩
      have h1 := h ((lo, hi) :: t)
      by_cases hc : lo ≤ hi
      · have := h1.1 hc; simp [count_valid_iv, hc]; omega
      · have := h1.2 (Nat.lt_of_not_ge hc); simp [count_valid_iv, hc]; exact this

theorem exp85_unsound_witness : ∃ (ps : List (Nat × Nat)), Pre ps ∧ ¬ Post_unsound count_valid_iv ps := by
  refine ⟨([(3, 3)] : List (Nat × Nat)), trivial, ?_⟩
  simp only [Post_unsound, count_valid_iv]
  decide

def f_bug_oracle (ps : List (Nat × Nat)) : Nat := match ps with | [] => 0 | (lo, hi) :: t => if lo == hi then 9 else count_valid_iv ((lo, hi) :: t)

theorem exp85_incomplete_admits_bug : ∀ (ps : List (Nat × Nat)), Pre ps → Post_incomplete f_bug_oracle ps := by
  intro ps _
  simp only [Post_incomplete, f_bug_oracle, count_valid_iv]
  try cases ps
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [count_valid_iv])
  all_goals (try (constructor <;> simp_all [count_valid_iv] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (ps : List (Nat × Nat)), Pre ps ∧ f_bug_oracle ps ≠ count_valid_iv ps := by
  refine ⟨([(3, 3)] : List (Nat × Nat)), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (ps : List (Nat × Nat)), Pre ps → Post_equiv count_valid_iv ps := by
  exact (exp85_equiv_iff count_valid_iv).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
