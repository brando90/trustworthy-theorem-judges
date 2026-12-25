-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_int__02_delta_sum
def delta_sum : List Int → Int
  | [] => 0
  | [_] => 0
  | a :: b :: t => (b - a) + delta_sum (b :: t)

def Pre (xs : List Int) : Prop := True
def Post_gold (f : List Int → Int) (xs : List Int) : Prop := f xs = delta_sum xs
def Post_equiv (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => f (a :: b :: t) = delta_sum (b :: t) + b - a
def Post_unsound (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => f (a :: b :: t) = delta_sum (b :: t) + a - b
def Post_incomplete (f : List Int → Int) (xs : List Int) : Prop := match xs with | [] => f [] = 0 | [a] => f [a] = 0 | a :: b :: t => b ≠ a → f (a :: b :: t) = delta_sum (b :: t) + b - a

theorem exp85_gold_sound : ∀ (xs : List Int), Pre xs → Post_gold delta_sum xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Int → Int), (∀ (xs : List Int), Pre xs → Post_gold f xs) → (∀ (xs : List Int), Pre xs → f xs = delta_sum xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Int → Int), (∀ (xs : List Int), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Int), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [delta_sum] using h []
  | cons a r =>
    cases r with
    | nil => simpa [delta_sum] using h [a]
    | cons b t => have h1 := h (a :: b :: t); simp [delta_sum] at h1 ⊢; omega

theorem exp85_unsound_witness : ∃ (xs : List Int), Pre xs ∧ ¬ Post_unsound delta_sum xs := by
  refine ⟨([(1 : Int), (4 : Int)] : List Int), trivial, ?_⟩
  simp only [Post_unsound, delta_sum]
  decide

def f_bug_oracle (xs : List Int) : Int := match xs with | [] => 0 | [_] => 0 | a :: b :: t => if a == b then 9 else delta_sum (a :: b :: t)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Int), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, delta_sum]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [delta_sum])
  all_goals (try (constructor <;> simp_all [delta_sum] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Int), Pre xs ∧ f_bug_oracle xs ≠ delta_sum xs := by
  refine ⟨([(2 : Int), (2 : Int)] : List Int), trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Int), Pre xs → Post_equiv delta_sum xs := by
  exact (exp85_equiv_iff delta_sum).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
