-- Auto-generated Exp 85 Lean 4.22.0 bank verification for ns_option_nat__01_safe_head_add
def safe_head_add : List Nat → Option Nat
  | [] => none
  | h :: _ => some (h + 3)

def Pre (xs : List Nat) : Prop := True
def Post_gold (f : List Nat → Option Nat) (xs : List Nat) : Prop := f xs = safe_head_add xs
def Post_equiv (f : List Nat → Option Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = none | h :: t => f (h :: t) = some (3 + h)
def Post_unsound (f : List Nat → Option Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = some 3 | h :: t => f (h :: t) = some (3 + h)
def Post_incomplete (f : List Nat → Option Nat) (xs : List Nat) : Prop := match xs with | [] => f [] = none | 0 :: t => f (0 :: t) = f (0 :: t) | h :: t => f (h :: t) = some (3 + h)

theorem exp85_gold_sound : ∀ (xs : List Nat), Pre xs → Post_gold safe_head_add xs := by
  intro xs _
  rfl

theorem exp85_gold_unique : ∀ (f : List Nat → Option Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) → (∀ (xs : List Nat), Pre xs → f xs = safe_head_add xs) := by
  intro f h xs hp
  exact h xs hp

theorem exp85_equiv_iff : ∀ (f : List Nat → Option Nat), (∀ (xs : List Nat), Pre xs → Post_gold f xs) ↔ (∀ (xs : List Nat), Pre xs → Post_equiv f xs) := by
  simp only [Pre, Post_gold, Post_equiv, true_implies]
  intro f
  constructor <;> intro h xs <;> cases xs with
  | nil => simpa [safe_head_add] using h []
  | cons a t => have h1 := h (a :: t); simpa [safe_head_add, Nat.add_comm] using h1

theorem exp85_unsound_witness : ∃ (xs : List Nat), Pre xs ∧ ¬ Post_unsound safe_head_add xs := by
  refine ⟨[], trivial, ?_⟩
  simp only [Post_unsound, safe_head_add]
  decide

def f_bug_oracle (xs : List Nat) : Option Nat := match xs with | [] => none | 0 :: _ => none | h :: _ => some (3 + h)

theorem exp85_incomplete_admits_bug : ∀ (xs : List Nat), Pre xs → Post_incomplete f_bug_oracle xs := by
  intro xs _
  simp only [Post_incomplete, f_bug_oracle, safe_head_add]
  try cases xs
  all_goals (try split)
  all_goals (try split)
  all_goals (try simp_all [safe_head_add])
  all_goals (try (constructor <;> simp_all [safe_head_add] <;> try split <;> try omega))
  all_goals (try omega)
  all_goals (try grind)

theorem exp85_incomplete_bug_diff : ∃ (xs : List Nat), Pre xs ∧ f_bug_oracle xs ≠ safe_head_add xs := by
  refine ⟨[0], trivial, ?_⟩
  decide

theorem exp85_equiv_sound : ∀ (xs : List Nat), Pre xs → Post_equiv safe_head_add xs := by
  exact (exp85_equiv_iff safe_head_add).mp exp85_gold_sound

#print axioms exp85_gold_sound
#print axioms exp85_gold_unique
#print axioms exp85_equiv_iff
#print axioms exp85_unsound_witness
#print axioms exp85_incomplete_admits_bug
#print axioms exp85_incomplete_bug_diff
#print axioms exp85_equiv_sound
