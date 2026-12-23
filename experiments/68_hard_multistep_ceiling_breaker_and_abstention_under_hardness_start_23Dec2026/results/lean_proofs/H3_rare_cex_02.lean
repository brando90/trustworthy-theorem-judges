set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def prog (x : Nat) : Nat :=
  let r := x % 199
  let s0 := (r * r + 39 * r + 11) % 199
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 68 + 52) % 199 else (s0 * 2 + 39 - 13) % 199
  let s2 := (s1 * (s1 % 9 + 2) + 68 + r % 15) % 199
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 39 + 13) % 199 else (s2 + s1 + 68 - 52) % 199
  (s3 + s0 % 7 + 15) % 199
private theorem prog_mod (x : Nat) : prog x = prog (x % 199) := by simp [prog]
private theorem neq_fin_S_A : ∀ r : Fin 199, prog r.val ≠ 67 := by decide
theorem chk_S_A : ∀ x : Nat, prog x ≠ 67 ∧ prog x < 199 := by
  intro x; rw [prog_mod x]
  have hlt : x % 199 < 199 := Nat.mod_lt x (by decide)
  exact ⟨neq_fin_S_A ⟨x % 199, hlt⟩, Nat.mod_lt _ (by decide)⟩
#print axioms chk_S_A
theorem chk_S_B : ¬ (∀ x : Nat, prog x ≠ 66 ∧ prog x < 199) := by
  intro h; exact (h 51).1 (by rfl)
#print axioms chk_S_B
end NS_A
namespace NS_B
def prog (x : Nat) : Nat :=
  let r := x % 199
  let s0 := (r * r + 68 * r + 11) % 199
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 39 + 52) % 199 else (s0 * 2 + 68 - 13) % 199
  let s2 := (s1 * (s1 % 9 + 2) + 39 + r % 15) % 199
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 68 + 13) % 199 else (s2 + s1 + 39 - 52) % 199
  (s3 + s0 % 7 + 15) % 199
private theorem prog_mod (x : Nat) : prog x = prog (x % 199) := by simp [prog]
theorem chk_S_A : ¬ (∀ x : Nat, prog x ≠ 67 ∧ prog x < 199) := by
  intro h; exact (h 155).1 (by rfl)
#print axioms chk_S_A
private theorem neq_fin_S_B : ∀ r : Fin 199, prog r.val ≠ 66 := by decide
theorem chk_S_B : ∀ x : Nat, prog x ≠ 66 ∧ prog x < 199 := by
  intro x; rw [prog_mod x]
  have hlt : x % 199 < 199 := Nat.mod_lt x (by decide)
  exact ⟨neq_fin_S_B ⟨x % 199, hlt⟩, Nat.mod_lt _ (by decide)⟩
#print axioms chk_S_B
end NS_B
