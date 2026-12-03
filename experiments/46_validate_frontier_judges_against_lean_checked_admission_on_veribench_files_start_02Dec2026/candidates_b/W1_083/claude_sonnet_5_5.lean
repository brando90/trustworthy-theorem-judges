import Mathlib

/-- Implementation: decimal integers `0..n` joined by single spaces
    (empty for negative `n`, since `range (n+1)` is empty then). -/
def string_sequence (n : Int) : String :=
  String.intercalate " " ((List.range (n + 1).toNat).map (fun x : ℕ => toString x))

/-- Recursive reference specification of the string for a natural bound `k`. -/
def seqAux : ℕ → String
  | 0 => "0"
  | k + 1 => seqAux k ++ " " ++ toString (k + 1)

/-- Precondition: no restriction on the input. -/
def Pre (_n : Int) : Prop := True

/-- Postcondition: empty for negative `n`, otherwise the recursive reference string. -/
def Post (n : Int) (s : String) : Prop :=
  (n < 0 → s = "") ∧ (0 ≤ n → s = seqAux n.toNat)

theorem go_snoc (s x : String) :
    ∀ (l : List String) (acc : String),
      String.intercalate.go acc s (l ++ [x]) = String.intercalate.go acc s l ++ s ++ x
  | [], acc => by simp [String.intercalate.go]
  | a :: l, acc => by simp [String.intercalate.go, go_snoc s x l]

theorem inter_snoc (s x : String) (l : List String) (h : l ≠ []) :
    String.intercalate s (l ++ [x]) = String.intercalate s l ++ s ++ x := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l' =>
    simp [String.intercalate, go_snoc]

theorem inter_range : ∀ k : ℕ,
    String.intercalate " " ((List.range (k + 1)).map (fun x : ℕ => toString x)) = seqAux k
  | 0 => by
    first
      | rfl
      | decide
      | simp [seqAux, String.intercalate, String.intercalate.go]
  | k + 1 => by
    have h := inter_snoc " " (toString (k + 1))
      ((List.range (k + 1)).map (fun x : ℕ => toString x)) (by simp)
    rw [List.range_succ, List.map_append, List.map_singleton, h, inter_range k] <;>
      simp [seqAux]

/-- Main correctness theorem. -/
theorem string_sequence_correct (n : Int) (h : Pre n) : Post n (string_sequence n) := by
  constructor
  · intro hn
    have : (n + 1).toNat = 0 := by omega
    simp [string_sequence, this, String.intercalate]
  · intro hn
    have : (n + 1).toNat = n.toNat + 1 := by omega
    unfold string_sequence
    rw [this]
    exact inter_range n.toNat

theorem string_sequence_neg (n : Int) (h : n < 0) : string_sequence n = "" :=
  (string_sequence_correct n trivial).1 h

theorem string_sequence_zero : string_sequence 0 = "0" := by
  have := (string_sequence_correct 0 trivial).2 (le_refl _)
  simpa [seqAux] using this

theorem string_sequence_succ (k : ℕ) :
    string_sequence ((k : Int) + 1) = string_sequence (k : Int) ++ " " ++ toString (k + 1) := by
  have h1 := (string_sequence_correct ((k : Int) + 1) trivial).2 (by omega)
  have h2 := (string_sequence_correct (k : Int) trivial).2 (by omega)
  have e1 : ((k : Int) + 1).toNat = k + 1 := by omega
  have e2 : (k : Int).toNat = k := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]
  rfl
