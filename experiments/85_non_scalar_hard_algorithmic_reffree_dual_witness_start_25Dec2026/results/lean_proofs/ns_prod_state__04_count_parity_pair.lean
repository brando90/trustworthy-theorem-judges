-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_prod_state__04_count_parity_pair
def count_parity_pair : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: t =>
    let r := count_parity_pair t
    if x % 2 == 0 then (r.1 + 1, r.2) else (r.1, r.2 + 1)

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Nat × Nat) (xs : List Nat) : Prop := f xs = count_parity_pair xs
def Post_equiv (f : List Nat → Nat × Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = (0, 0) | x :: t => (x % 2 = 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2)) ∧ (x % 2 ≠ 0 → f (x :: t) = ((count_parity_pair t).1, (count_parity_pair t).2 + 1))
def Post_unsound (f : List Nat → Nat × Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = (0, 0) | x :: t => (x % 2 = 0 → f (x :: t) = ((count_parity_pair t).1, (count_parity_pair t).2 + 1)) ∧ (x % 2 ≠ 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2))
def Post_incomplete (f : List Nat → Nat × Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = (0, 0) | x :: t => (x % 2 = 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2)) ∧ (x = 0 → f (x :: t) = ((count_parity_pair t).1 + 1, (count_parity_pair t).2))

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold count_parity_pair xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Nat × Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = count_parity_pair xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Nat × Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor
  · intro h xs
    cases xs with
    | nil => simpa [count_parity_pair] using h []
    | cons x t =>
      have h1 := h (x :: t)
      constructor <;> intro hp <;> simpa [count_parity_pair, hp] using h1
  · intro h xs
    cases xs with
    | nil => simpa [count_parity_pair] using h []
    | cons x t =>
      have h1 := h (x :: t)
      by_cases hp : x % 2 = 0
      · simpa [count_parity_pair, hp] using h1.1 hp
      · simpa [count_parity_pair, hp] using h1.2 hp

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound count_parity_pair xs := by
  refine ⟨[2], trivial, ?_⟩
  simp only [Post_unsound, count_parity_pair]
  decide

def f_bug_oracle (xs : List Nat) : Nat × Nat := match xs with | [] => (0, 0) | x :: t => if x % 2 == 0 then ((count_parity_pair t).1 + 1, (count_parity_pair t).2) else (0, 0)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, count_parity_pair]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [count_parity_pair])
  all_goals (try (constructor <;> simp_all [count_parity_pair] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ count_parity_pair xs := by
  refine ⟨[1], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv count_parity_pair xs := by
  exact (exp85_equiv_iff count_parity_pair).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
