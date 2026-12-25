-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_option_nat__02_find_first_gt
def find_first_gt : List Nat → Nat → Option Nat
  | [], _ => none
  | h :: t, k => if h > k then some h else find_first_gt t k

def Pre (xs : List Nat) (k : Nat) : Prop := True
def Post_gold (f : List Nat → Nat → Option Nat) (xs : List Nat) (k : Nat) : Prop := f xs k = find_first_gt xs k
def Post_equiv (f : List Nat → Nat → Option Nat) (xs : List Nat) (k : Nat) : Prop := match xs with | [] => f [] k = none | h :: t => (k < h → f (h :: t) k = some h) ∧ (h ≤ k → f (h :: t) k = find_first_gt t k)
def Post_unsound (f : List Nat → Nat → Option Nat) (xs : List Nat) (k : Nat) : Prop := match xs with | [] => f [] k = none | h :: t => (k ≤ h → f (h :: t) k = some h) ∧ (h < k → f (h :: t) k = find_first_gt t k)
def Post_incomplete (f : List Nat → Nat → Option Nat) (xs : List Nat) (k : Nat) : Prop := match xs with | [] => f [] k = none | h :: t => (k < h → f (h :: t) k = some h) ∧ (h < k → f (h :: t) k = find_first_gt t k)

theorem exp85_gold_sound : ∀ (xs : List Nat) (k : Nat), Pre xs k → Post_gold find_first_gt xs k := by
  intro xs k _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat → Option Nat), (∀ (xs : List Nat) (k : Nat), Pre xs k → Post_gold f xs k) → (∀ (xs : List Nat) (k : Nat), Pre xs k → f xs k = find_first_gt xs k) := by
  intro f h xs k hp
  exact h xs k hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat → Option Nat), (∀ (xs : List Nat) (k : Nat), Pre xs k → Post_gold f xs k) ↔ (∀ (xs : List Nat) (k : Nat), Pre xs k → Post_equiv f xs k) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs k
    cases xs with
    | nil => simpa [find_first_gt] using h [] k
    | cons a t =>
      have h1 := h (a :: t) k
      constructor <;> intro hc <;> simp [find_first_gt] at h1 ⊢
      · rw [if_pos hc] at h1; exact h1
      · rw [if_neg (Nat.not_lt.mpr hc)] at h1; exact h1
  · intro h xs k
    cases xs with
    | nil => simpa [find_first_gt] using h [] k
    | cons a t =>
      have h1 := h (a :: t) k
      by_cases hc : k < a
      · simpa [find_first_gt, hc] using h1.1 hc
      · simpa [find_first_gt, hc] using h1.2 (Nat.le_of_not_lt hc)

theorem exp85_unsound_witness : ∃ (xs : List Nat) (k : Nat), Pre xs k ∧ ¬ Post_unsound find_first_gt xs k := by
  refine ⟨[3], 3, trivial, ?_⟩
  simp only [Post_unsound, find_first_gt]
  decide

def f_bug_oracle (xs : List Nat) (k : Nat) : Option Nat := match xs with | [] => none | h :: t => if h == k then some 9 else find_first_gt (h :: t) k

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat) (k : Nat), Pre xs k → Post_incomplete f_bug_oracle xs k := by
  intro xs k _
  simp only [Post_incomplete, f_bug_oracle, find_first_gt]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [find_first_gt])
  all_goals (try (constructor <;> simp_all [find_first_gt] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat) (k : Nat), Pre xs k ∧ f_bug_oracle xs k ≠ find_first_gt xs k := by
  refine ⟨[2], 2, trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat) (k : Nat), Pre xs k → Post_equiv find_first_gt xs k := by
  exact (exp85_equiv_iff find_first_gt).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
