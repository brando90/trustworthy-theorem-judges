set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def mixStep (s i : Nat) : Nat :=
  if s % 2 == 0 then (s * 3 + 94 + 28 + i * 7) % 137
  else ((s * 2 + 65 - 57) + (s % 11) * (i + 2)) % 137

def mixLoop (s : Nat) : Nat → Nat → Nat
  | 0, _ => s
  | n + 1, i => mixLoop (mixStep s i) n (i + 1)

def prog (x : Nat) : Nat :=
  let r := x % 137
  let s0 := (r * r + 17 * r + 28) % 137
  let s4 := mixLoop s0 4 0
  (s4 + r % 13 + 13) % 137
private theorem prog_mod (x : Nat) : prog x = prog (x % 137) := by simp [prog]
theorem chk_S_A : (∀ x : Nat, prog x < 137) ∧ (∃ x : Nat, x < 137 ∧ prog x = 16) := by
  refine ⟨?_, 66, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 137, prog r.val ≠ 53 := by decide
theorem chk_S_B : ¬ ((∀ x : Nat, prog x < 137) ∧ (∃ x : Nat, x < 137 ∧ prog x = 53)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def mixStep (s i : Nat) : Nat :=
  if s % 2 == 0 then (s * 3 + 65 + 28 + i * 7) % 137
  else ((s * 2 + 94 - 57) + (s % 11) * (i + 2)) % 137

def mixLoop (s : Nat) : Nat → Nat → Nat
  | 0, _ => s
  | n + 1, i => mixLoop (mixStep s i) n (i + 1)

def prog (x : Nat) : Nat :=
  let r := x % 137
  let s0 := (r * r + 17 * r + 28) % 137
  let s4 := mixLoop s0 4 0
  (s4 + r % 13 + 13) % 137
private theorem prog_mod (x : Nat) : prog x = prog (x % 137) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 137, prog r.val ≠ 16 := by decide
theorem chk_S_A : ¬ ((∀ x : Nat, prog x < 137) ∧ (∃ x : Nat, x < 137 ∧ prog x = 16)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∀ x : Nat, prog x < 137) ∧ (∃ x : Nat, x < 137 ∧ prog x = 53) := by
  refine ⟨?_, 106, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
