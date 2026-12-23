set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def prog (x : Nat) : Nat :=
  let r := x % 211
  let s0 := (r * r + 40 * r + 17) % 211
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 35 + 37) % 211 else (s0 * 2 + 40 - 15) % 211
  let s2 := (s1 * (s1 % 9 + 2) + 35 + r % 13) % 211
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 40 + 15) % 211 else (s2 + s1 + 35 - 37) % 211
  (s3 + s0 % 7 + 13) % 211
private theorem prog_mod (x : Nat) : prog x = prog (x % 211) := by simp [prog]
private theorem neq_fin_S_A : ∀ r : Fin 211, prog r.val ≠ 119 := by decide
theorem chk_S_A : ∀ x : Nat, prog x < 211 ∧ prog x ≠ 119 := by
  intro x; rw [prog_mod x]
  have hlt : x % 211 < 211 := Nat.mod_lt x (by decide)
  exact ⟨Nat.mod_lt _ (by decide), neq_fin_S_A ⟨x % 211, hlt⟩⟩
#print axioms chk_S_A
theorem chk_S_B : ¬ (∀ x : Nat, prog x < 211 ∧ prog x ≠ 106) := by
  intro h; exact (h 85).2 (by rfl)
#print axioms chk_S_B
end NS_A
namespace NS_B
def prog (x : Nat) : Nat :=
  let r := x % 211
  let s0 := (r * r + 35 * r + 17) % 211
  let s1 := if s0 % 2 == 0 then (s0 * 3 + 40 + 37) % 211 else (s0 * 2 + 35 - 15) % 211
  let s2 := (s1 * (s1 % 9 + 2) + 40 + r % 13) % 211
  let s3 := if s2 % 3 == 1 then (s2 * 2 + 35 + 15) % 211 else (s2 + s1 + 40 - 37) % 211
  (s3 + s0 % 7 + 13) % 211
private theorem prog_mod (x : Nat) : prog x = prog (x % 211) := by simp [prog]
theorem chk_S_A : ¬ (∀ x : Nat, prog x < 211 ∧ prog x ≠ 119) := by
  intro h; exact (h 72).2 (by rfl)
#print axioms chk_S_A
private theorem neq_fin_S_B : ∀ r : Fin 211, prog r.val ≠ 106 := by decide
theorem chk_S_B : ∀ x : Nat, prog x < 211 ∧ prog x ≠ 106 := by
  intro x; rw [prog_mod x]
  have hlt : x % 211 < 211 := Nat.mod_lt x (by decide)
  exact ⟨Nat.mod_lt _ (by decide), neq_fin_S_B ⟨x % 211, hlt⟩⟩
#print axioms chk_S_B
end NS_B
