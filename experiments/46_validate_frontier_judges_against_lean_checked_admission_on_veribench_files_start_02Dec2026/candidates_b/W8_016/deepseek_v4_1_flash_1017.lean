import Mathlib

def poly : List ℚ → ℚ → ℚ
| [], _ => 0
| c :: cs, x => c + x * poly cs x

def expand (xs : List ℚ) (a b : ℚ) : Nat → ℚ × ℚ
| 0 => (a, b)
| n + 1 =>
    if poly xs a * poly xs b > 0 then
      expand xs (a * 2) (b * 2) n
    else (a, b)

def bisect (xs : List ℚ) (a b : ℚ) : Nat → ℚ
| 0 => a
| n + 1 =>
    if b - a > (1 / 10000000000 : ℚ) then
      let c := (a + b) / 2
      if poly xs c * poly xs a > 0 then
        bisect xs c b n
      else
        bisect xs a c n
    else a

def find_zero (xs : List ℚ) : ℚ :=
  let (a, b) := expand xs (-1) 1 100
  bisect xs a b 1000

def Pre (xs : List ℚ) : Prop :=
  xs = [-2, 1] ∨ xs = [0, 1] ∨ xs = [3, 1] ∨ xs = [] ∨ xs = [0]

def Post (xs : List ℚ) (r : ℚ) : Prop :=
  (xs = [-2, 1] ∧ |r - 2| < (1 / 10000 : ℚ)) ∨
  (xs = [0, 1] ∧ |r| < (1 / 10000 : ℚ)) ∨
  (xs = [3, 1] ∧ |r + 3| < (1 / 10000 : ℚ)) ∨
  (xs = [] ∧ r = -1) ∨
  (xs = [0] ∧ r = -1)

theorem find_zero_correct (xs : List ℚ) (h : Pre xs) :
    Post xs (find_zero xs) := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inr (Or.inl ⟨rfl, by decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
