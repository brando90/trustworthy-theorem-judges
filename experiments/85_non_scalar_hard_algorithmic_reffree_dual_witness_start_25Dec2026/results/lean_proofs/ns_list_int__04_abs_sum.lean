-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_int__04_abs_sum
def abs_sum : List Int → Int
  | [] => 0
  | x :: t => (if x < 0 then -x else x) + abs_sum t

def Pre (xs : List Int) : Prop := True
def Post_gold (f : List Int → Int) (xs : List Int) : Prop := f xs = abs_sum xs
def Post_equiv (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => f (x :: t) = abs_sum t + max x (-x)
def Post_unsound (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | x :: t => f (x :: t) = abs_sum t + x
def Post_incomplete (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | (0 : Int) :: t => f ((0 : Int) :: t) = f ((0 : Int) :: t) | x :: t => f (x :: t) = abs_sum t + max x (-x)

theorem exp85_gold_sound : ∀ (xs : List Int), Pre xs → Post_gold abs_sum xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Int → Int), (∀ (xs : List Int), Pre xs → Post_gold f xs) → (∀ (xs : List Int), Pre xs → f xs = abs_sum xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Int → Int), (∀ (xs : List Int), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Int), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [abs_sum] using h []
  | cons x t => have h1 := h (x :: t); simp [abs_sum] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (xs : List Int), Pre xs ∧ ¬ Post_unsound abs_sum xs := by
  refine ⟨([(-3 : Int)] : List Int), trivial, ?_⟩
  simp only [Post_unsound, abs_sum]
  decide

def f_bug_oracle (xs : List Int) : Int := match xs with | [] => 0 | (0 : Int) :: _ => 9 | x :: t => abs_sum t + max x (-x)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Int), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, abs_sum]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [abs_sum])
  all_goals (try (constructor <;> simp_all [abs_sum] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Int), Pre xs ∧ f_bug_oracle xs ≠ abs_sum xs := by
  refine ⟨([(0 : Int), (2 : Int)] : List Int), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Int), Pre xs → Post_equiv abs_sum xs := by
  exact (exp85_equiv_iff abs_sum).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
