set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def prog (x : Nat) : Nat :=
  let r := x % 199
  let s0 := (r * r + 40 * r + 17) % 199
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 42 + 45) % 199 else (s0 * 2 + 40 - 35) % 199
  let s2 := (s1 * (s1 % 9 + 2) + 42 + r % 13) % 199
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 40 + 35) % 199 else (s2 + s1 + 42 - 45) % 199
  (s3 + s0 % 7 + 13) % 199
private theorem prog_mod (x : Nat) : prog x = prog (x % 199) := by simp [prog]
private theorem neq_fin_S_A : ∀ r : Fin 199, prog r.val ≠ 100 := by decide
theorem chk_S_A : ∀ x : Nat, prog x < 199 ∧ prog x ≠ 100 := by
  intro x; rw [prog_mod x]
  have hlt : x % 199 < 199 := Nat.mod_lt x (by decide)
  exact ⟨Nat.mod_lt _ (by decide), neq_fin_S_A ⟨x % 199, hlt⟩⟩
#print axioms chk_S_A
theorem chk_S_B : ¬ (∀ x : Nat, prog x < 199 ∧ prog x ≠ 170) := by
  intro h; exact (h 29).2 (by rfl)
#print axioms chk_S_B
end NS_A
namespace NS_B
def prog (x : Nat) : Nat :=
  let r := x % 199
  let s0 := (r * r + 42 * r + 17) % 199
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 40 + 45) % 199 else (s0 * 2 + 42 - 35) % 199
  let s2 := (s1 * (s1 % 9 + 2) + 40 + r % 13) % 199
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 42 + 35) % 199 else (s2 + s1 + 40 - 45) % 199
  (s3 + s0 % 7 + 13) % 199
private theorem prog_mod (x : Nat) : prog x = prog (x % 199) := by simp [prog]
theorem chk_S_A : ¬ (∀ x : Nat, prog x < 199 ∧ prog x ≠ 100) := by
  intro h; exact (h 106).2 (by rfl)
#print axioms chk_S_A
private theorem neq_fin_S_B : ∀ r : Fin 199, prog r.val ≠ 170 := by decide
theorem chk_S_B : ∀ x : Nat, prog x < 199 ∧ prog x ≠ 170 := by
  intro x; rw [prog_mod x]
  have hlt : x % 199 < 199 := Nat.mod_lt x (by decide)
  exact ⟨Nat.mod_lt _ (by decide), neq_fin_S_B ⟨x % 199, hlt⟩⟩
#print axioms chk_S_B
end NS_B
