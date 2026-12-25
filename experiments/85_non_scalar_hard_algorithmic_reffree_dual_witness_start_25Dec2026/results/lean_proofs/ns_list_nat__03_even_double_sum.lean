-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_list_nat__03_even_double_sum
def even_double_sum : List Nat → Nat
  | [] => 0
  | x :: t => (if x % 2 == 0 then 2 * x else 0) + even_double_sum t

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Nat) (xs : List Nat) : Prop := f xs = even_double_sum xs
def Post_equiv (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | x :: t => (x % 2 = 0 → f (x :: t) = x + x + even_double_sum t) ∧ (x % 2 ≠ 0 → f (x :: t) = even_double_sum t)
def Post_unsound (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | x :: t => (x % 2 = 0 → f (x :: t) = x + even_double_sum t) ∧ (x % 2 ≠ 0 → f (x :: t) = even_double_sum t)
def Post_incomplete (f : List Nat → Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = 0 | x :: t => (x % 2 = 0 → f (x :: t) = x + x + even_double_sum t) ∧ (x % 2 ≠ 0 → x > 1 → f (x :: t) = even_double_sum t)

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold even_double_sum xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = even_double_sum xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [even_double_sum] using h []
    | cons x t =>
      have h1 := h (x :: t)
      constructor <;> intro hp <;> simp [even_double_sum, hp] at h1 ⊢ <;> omega
  · intro h xs
    cases xs with
    | nil => simpa [even_double_sum] using h []
    | cons x t =>
      have h1 := h (x :: t)
      by_cases hp : x % 2 = 0
      · have := h1.1 hp; simp [even_double_sum, hp]; omega
      · have := h1.2 hp; simp [even_double_sum, hp]; exact this

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound even_double_sum xs := by
  refine ⟨[2], trivial, ?_⟩
  simp only [Post_unsound, even_double_sum]
  decide

def f_bug_oracle (xs : List Nat) : Nat := match xs with | [] => 0 | x :: t => if x == 1 then 9 else even_double_sum (x :: t)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, even_double_sum]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [even_double_sum])
  all_goals (try (constructor <;> simp_all [even_double_sum] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ even_double_sum xs := by
  refine ⟨[1], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv even_double_sum xs := by
  exact (exp85_equiv_iff even_double_sum).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
