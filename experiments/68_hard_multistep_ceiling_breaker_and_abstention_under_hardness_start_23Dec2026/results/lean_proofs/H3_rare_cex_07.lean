set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def prog (x : Nat) : Nat :=
  let r := x % 211
  let s0 := (r * r + 32 * r + 17) % 211
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 71 + 23) % 211 else (s0 * 2 + 32 - 45) % 211
  let s2 := (s1 * (s1 % 9 + 2) + 71 + r % 15) % 211
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 32 + 45) % 211 else (s2 + s1 + 71 - 23) % 211
  (s3 + s0 % 7 + 15) % 211
private theorem prog_mod (x : Nat) : prog x = prog (x % 211) := by simp [prog]
private theorem neq_fin_S_A : ∀ r : Fin 211, prog r.val ≠ 51 := by decide
theorem chk_S_A : ∀ x : Nat, prog x ≠ 51 ∧ prog x < 211 := by
  intro x; rw [prog_mod x]
  have hlt : x % 211 < 211 := Nat.mod_lt x (by decide)
  exact ⟨neq_fin_S_A ⟨x % 211, hlt⟩, Nat.mod_lt _ (by decide)⟩
#print axioms chk_S_A
theorem chk_S_B : ¬ (∀ x : Nat, prog x ≠ 84 ∧ prog x < 211) := by
  intro h; exact (h 167).1 (by rfl)
#print axioms chk_S_B
end NS_A
namespace NS_B
def prog (x : Nat) : Nat :=
  let r := x % 211
  let s0 := (r * r + 71 * r + 17) % 211
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 32 + 23) % 211 else (s0 * 2 + 71 - 45) % 211
  let s2 := (s1 * (s1 % 9 + 2) + 32 + r % 15) % 211
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 71 + 45) % 211 else (s2 + s1 + 32 - 23) % 211
  (s3 + s0 % 7 + 15) % 211
private theorem prog_mod (x : Nat) : prog x = prog (x % 211) := by simp [prog]
theorem chk_S_A : ¬ (∀ x : Nat, prog x ≠ 51 ∧ prog x < 211) := by
  intro h; exact (h 82).1 (by rfl)
#print axioms chk_S_A
private theorem neq_fin_S_B : ∀ r : Fin 211, prog r.val ≠ 84 := by decide
theorem chk_S_B : ∀ x : Nat, prog x ≠ 84 ∧ prog x < 211 := by
  intro x; rw [prog_mod x]
  have hlt : x % 211 < 211 := Nat.mod_lt x (by decide)
  exact ⟨neq_fin_S_B ⟨x % 211, hlt⟩, Nat.mod_lt _ (by decide)⟩
#print axioms chk_S_B
end NS_B
