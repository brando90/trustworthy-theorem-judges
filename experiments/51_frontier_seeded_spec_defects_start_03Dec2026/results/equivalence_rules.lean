import Mathlib
example (P : Prop) : P ↔ ¬ (¬ P) := by tauto
example (P : Prop) : P ↔ P ∧ True := by tauto
example (P : Prop) : P ↔ (True → P) := by tauto
example (P : Prop) : P ↔ ¬ (¬ P ∨ False) := by tauto
example (n : Nat) : n = 0 ↔ n ≤ 0 := by omega
