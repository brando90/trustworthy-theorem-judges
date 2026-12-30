/- Experiment 92, Lean 4.22.0, core only.
   Each score is the difference of doubled risk midranks (judges minus humans).
   A hidden positive adds that score to the initial paired numerator.
   This checks the budget calculation conditional on the rank vector.
   Python independently checks the vector against the frozen panel. -/
namespace RankBudget

/-- Any subset of the remaining files may be positive. -/
inductive Possible : List Int → Int → Prop where
  | nil : Possible [] 0
  | skipOne {xs s} (x : Int) : Possible xs s → Possible (x :: xs) s
  | take {xs s} (x : Int) : Possible xs s → Possible (x :: xs) (x + s)

/-- Remove n positions by definitive negative audits. -/
inductive Clear : List Int → Nat → List Int → Prop where
  | nil : Clear [] 0 []
  | keep {xs n ys} (x : Int) : Clear xs n ys → Clear (x :: xs) n (x :: ys)
  | clear {xs n ys} (x : Int) : Clear xs n ys → Clear (x :: xs) (n+1) ys

def worst : List Int → Int
  | [] => 0
  | x :: xs => min x 0 + worst xs

theorem attainable (xs : List Int) : Possible xs (worst xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [worst]
    by_cases h : x ≤ 0
    · rw [show min x 0 = x by omega]
      exact .take x ih
    · rw [show min x 0 = 0 by omega, Int.zero_add]
      exact .skipOne x ih

theorem lower {xs s} (h : Possible xs s) : worst xs ≤ s := by
  induction h with
  | nil => exact Int.le_refl _
  | skipOne x _ ih => rw [worst]; omega
  | take x _ ih => rw [worst]; omega

/-- Each cleared position can improve the lower bound by at most 13
    plus its excess over 13. Count all excess, even at uncleared positions. -/
def excess : List Int → Int
  | [] => 0
  | x :: xs => max (-x - 13) 0 + excess xs

theorem upper {xs n ys} (h : Clear xs n ys) :
    worst ys ≤ worst xs + 13 * (n : Int) + excess xs := by
  induction h with
  | nil => decide
  | keep x _ ih => rw [worst, worst, excess]; omega
  | clear x _ ih => rw [worst, excess]; omega

theorem unchanged (xs : List Int) : Clear xs 0 xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .keep x ih

theorem dropClear (xs : List Int) (n : Nat) (h : n ≤ xs.length) :
    Clear xs n (xs.drop n) := by
  induction n generalizing xs with
  | zero => exact unchanged xs
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp at h
      exact .clear x (ih xs h)

-- Sorted by rank difference, then item identifier. All 89 double negatives.
def costs : List Int :=
  [-109, -84, -83, -62, -55, -53, -53, -51, -51, -50, -50, -49,
   -47, -45, -43, -42, -41, -39, -35, -35, -34, -34, -33, -31,
   -29, -27, -26, -25, -23, -21, -19, -14, -14, -13, -12, -11,
   -10, -9, -9, -7, -5, -4, -4, -3, -3, -2, -1, 1,
   2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 13,
   15, 17, 17, 19, 21, 23, 25, 29, 30, 31, 33, 36,
   37, 42, 47, 49, 51, 53, 61, 69, 71, 77, 79, 81,
   85, 87, 89, 95, 97]

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem arithmetic :
    costs.length = 89 ∧ worst costs = -1500 ∧ excess costs = 978 ∧
      worst (costs.drop 34) = -80 := by decide

theorem sufficient :
    ∃ ys, Clear costs 34 ys ∧ ∀ s, Possible ys s → 0 < 84 + s := by
  refine ⟨_, dropClear costs 34 (by decide), ?_⟩
  intro s h
  have bound := lower h
  have hw := arithmetic.2.2.2
  omega

theorem necessary {n ys} (hn : n ≤ 33) (hc : Clear costs n ys) :
    ∃ s, Possible ys s ∧ 84 + s ≤ -9 := by
  refine ⟨worst ys, attainable ys, ?_⟩
  have bound := upper hc
  have hw := arithmetic.2.1
  have he := arithmetic.2.2.1
  omega

theorem witness33 : Clear costs 33 (costs.drop 33) ∧
    Possible (costs.drop 33) (-93) := by
  exact ⟨dropClear costs 33 (by decide), attainable (costs.drop 33)⟩

end RankBudget
