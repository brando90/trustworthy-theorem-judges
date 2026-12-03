import Mathlib

/-- One step of the running maximum: `None` means no element seen yet. -/
def step : Option Int → Int → Int
  | none, n => n
  | some m, n => max m n

/-- The loop of the Python function: `running_max`, `result`, remaining input. -/
def go : Option Int → List Int → List Int → List Int
  | _, acc, [] => acc
  | r, acc, n :: l => go (some (step r n)) (acc ++ [step r n]) l

/-- Faithful translation of `rolling_max`. -/
def rollingMax (numbers : List Int) : List Int := go none [] numbers

/-- Helper: the rolling maximum once a running maximum `m` exists. -/
def aux : Int → List Int → List Int
  | _, [] => []
  | m, x :: l => max m x :: aux (max m x) l

/-- Precondition: none needed. -/
def Pre (_numbers : List Int) : Prop := True

/-- Postcondition: same length, and each output element is the maximum of the
corresponding nonempty prefix. -/
def Post (numbers result : List Int) : Prop :=
  result.length = numbers.length ∧
  ∀ i (_ : i < numbers.length), ∃ r, result[i]? = some r ∧
    r ∈ numbers.take (i + 1) ∧ ∀ x ∈ numbers.take (i + 1), x ≤ r

theorem go_some (m : Int) (acc l : List Int) :
    go (some m) acc l = acc ++ aux m l := by
  induction l generalizing m acc with
  | nil => simp [go, aux]
  | cons x l ih => simp [go, step, aux, ih]

theorem rolling_cons (x : Int) (l : List Int) :
    rollingMax (x :: l) = x :: aux x l := by
  simp [rollingMax, go, step, go_some]

theorem aux_length (m : Int) (l : List Int) : (aux m l).length = l.length := by
  induction l generalizing m with
  | nil => simp [aux]
  | cons y t ih => simp [aux, ih]

theorem aux_spec (l : List Int) : ∀ (m : Int) (i : Nat), i < l.length →
    ∃ r, (aux m l)[i]? = some r ∧ r ∈ m :: l.take (i + 1) ∧
      ∀ x ∈ m :: l.take (i + 1), x ≤ r := by
  induction l with
  | nil => intro m i h; simp at h
  | cons y t ih =>
    intro m i h
    cases i with
    | zero =>
      refine ⟨max m y, by simp [aux], ?_, ?_⟩
      · rcases max_choice m y with h2 | h2
        · rw [h2]; simp
        · rw [h2]; simp
      · intro x hx
        simp at hx
        rcases hx with h1 | h1
        · rw [h1]; exact le_max_left _ _
        · rw [h1]; exact le_max_right _ _
    | succ i =>
      obtain ⟨r, hr, hm, hall⟩ := ih (max m y) i (by simpa using h)
      have htake : (y :: t).take (i + 1 + 1) = y :: t.take (i + 1) := by simp
      have hmy : max m y ≤ r := hall _ (by simp)
      refine ⟨r, by simpa [aux] using hr, ?_, ?_⟩
      · rw [htake]
        simp only [List.mem_cons] at hm ⊢
        rcases hm with h1 | h1
        · rcases max_choice m y with h2 | h2
          · rw [h1, h2]; simp
          · rw [h1, h2]; simp
        · right; right; exact h1
      · intro x hx
        rw [htake] at hx
        simp only [List.mem_cons] at hx
        rcases hx with h1 | h1 | h1
        · rw [h1]; exact le_trans (le_max_left m y) hmy
        · rw [h1]; exact le_trans (le_max_right m y) hmy
        · exact hall x (List.mem_cons_of_mem _ h1)

/-- Main correctness theorem. -/
theorem rolling_max_correct (numbers : List Int) (_h : Pre numbers) :
    Post numbers (rollingMax numbers) := by
  cases numbers with
  | nil => simp [rollingMax, go, Post]
  | cons x l =>
    rw [rolling_cons]
    refine ⟨by simp [aux_length], ?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨x, by simp, by simp, ?_⟩
      intro y hy
      simp at hy
      rw [hy]
    | succ i =>
      obtain ⟨r, hr, hm, hall⟩ := aux_spec l x i (by simpa using hi)
      refine ⟨r, by simpa using hr, by simpa using hm, ?_⟩
      intro y hy
      exact hall y (by simpa using hy)

theorem rolling_max_length (numbers : List Int) :
    (rollingMax numbers).length = numbers.length :=
  (rolling_max_correct numbers trivial).1

-- Examples from the Python tests
example : rollingMax [] = [] := by decide
example : rollingMax [1, 2, 3, 4] = [1, 2, 3, 4] := by decide
example : rollingMax [4, 3, 2, 1] = [4, 4, 4, 4] := by decide
example : rollingMax [3, 2, 3, 100, 3] = [3, 3, 3, 100, 100] := by decide
example : rollingMax [0] = [0] := by decide
