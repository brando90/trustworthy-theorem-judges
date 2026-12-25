-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_int__05_pos_only_sum
def pos_only_sum : List Int → Int
  | [] => 0
  | x :: t => (if x > 0 then x else 0) + pos_only_sum t

def Pre (xs : List Int) : Prop := True
def Post_gold (f : List Int → Int) (xs : List Int) : Prop := f xs = pos_only_sum xs
def Post_equiv (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => f (x :: t) = pos_only_sum t + max (0 : Int) x
def Post_unsound (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => f (x :: t) = pos_only_sum t + max (1 : Int) x
def Post_incomplete (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => x ≤ 0 → f (x :: t) = pos_only_sum t + max (0 : Int) x

theorem exp85_gold_sound : ∀ (xs : List Int), Pre xs → Post_gold pos_only_sum xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Int → Int), (∀ (xs : List Int), Pre xs → Post_gold f xs) → (∀ (xs : List Int), Pre xs → f xs = pos_only_sum xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Int → Int), (∀ (xs : List Int), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Int), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [pos_only_sum] using h []
  | cons x t => have h1 := h (x :: t); simp [pos_only_sum] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (xs : List Int), Pre xs ∧ ¬ Post_unsound pos_only_sum xs := by
  refine ⟨([(-2 : Int)] : List Int), trivial, ?_⟩
  simp only [Post_unsound, pos_only_sum]
  decide

def f_bug_oracle (xs : List Int) : Int := match xs with | [] => 0 | x :: t => if x ≤ 0 then pos_only_sum t + max (0 : Int) x else 0

theorem exp85_incomplete_admits_bug : ∀ (xs : List Int), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, pos_only_sum]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [pos_only_sum])
  all_goals (try (constructor <;> simp_all [pos_only_sum] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Int), Pre xs ∧ f_bug_oracle xs ≠ pos_only_sum xs := by
  refine ⟨([(4 : Int)] : List Int), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Int), Pre xs → Post_equiv pos_only_sum xs := by
  exact (exp85_equiv_iff pos_only_sum).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
