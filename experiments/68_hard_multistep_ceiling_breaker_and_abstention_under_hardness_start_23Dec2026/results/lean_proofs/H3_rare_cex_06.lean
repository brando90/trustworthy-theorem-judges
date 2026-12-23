set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def prog (x : Nat) : Nat :=
  let r := x % 211
  let s0 := (r * r + 82 * r + 14) % 211
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 25 + 53) % 211 else (s0 * 2 + 82 - 37) % 211
  let s2 := (s1 * (s1 % 9 + 2) + 25 + r % 11) % 211
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 82 + 37) % 211 else (s2 + s1 + 25 - 53) % 211
  (s3 + s0 % 7 + 11) % 211
private theorem prog_mod (x : Nat) : prog x = prog (x % 211) := by simp [prog]
private theorem neq_fin_S_A : ∀ r : Fin 211, prog r.val ≠ 38 := by decide
theorem chk_S_A : ∀ x : Nat, prog x ≠ 38 ∧ prog x < 211 := by
  intro x; rw [prog_mod x]
  have hlt : x % 211 < 211 := Nat.mod_lt x (by decide)
  exact ⟨neq_fin_S_A ⟨x % 211, hlt⟩, Nat.mod_lt _ (by decide)⟩
#print axioms chk_S_A
theorem chk_S_B : ¬ (∀ x : Nat, prog x ≠ 50 ∧ prog x < 211) := by
  intro h; exact (h 72).1 (by rfl)
#print axioms chk_S_B
end NS_A
namespace NS_B
def prog (x : Nat) : Nat :=
  let r := x % 211
  let s0 := (r * r + 25 * r + 14) % 211
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 82 + 53) % 211 else (s0 * 2 + 25 - 37) % 211
  let s2 := (s1 * (s1 % 9 + 2) + 82 + r % 11) % 211
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 25 + 37) % 211 else (s2 + s1 + 82 - 53) % 211
  (s3 + s0 % 7 + 11) % 211
private theorem prog_mod (x : Nat) : prog x = prog (x % 211) := by simp [prog]
theorem chk_S_A : ¬ (∀ x : Nat, prog x ≠ 38 ∧ prog x < 211) := by
  intro h; exact (h 64).1 (by rfl)
#print axioms chk_S_A
private theorem neq_fin_S_B : ∀ r : Fin 211, prog r.val ≠ 50 := by decide
theorem chk_S_B : ∀ x : Nat, prog x ≠ 50 ∧ prog x < 211 := by
  intro x; rw [prog_mod x]
  have hlt : x % 211 < 211 := Nat.mod_lt x (by decide)
  exact ⟨neq_fin_S_B ⟨x % 211, hlt⟩, Nat.mod_lt _ (by decide)⟩
#print axioms chk_S_B
end NS_B
