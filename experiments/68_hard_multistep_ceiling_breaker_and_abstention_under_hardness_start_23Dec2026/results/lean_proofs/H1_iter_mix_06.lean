set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def mixStep (s i : Nat) : Nat :=
  if s % 2 == 0 then (s * 3 + 62 + 45 + i * 7) % 137
  else ((s * 2 + 72 - 25) + (s % 11) * (i + 2)) % 137

def mixLoop (s : Nat) : Nat → Nat → Nat
  | 0, _ => s
  | n + 1, i => mixLoop (mixStep s i) n (i + 1)

def prog (x : Nat) : Nat :=
  let r := x % 137
  let s0 := (r * r + 13 * r + 45) % 137
  let s4 := mixLoop s0 4 0
  (s4 + r % 15 + 15) % 137
private theorem prog_mod (x : Nat) : prog x = prog (x % 137) := by simp [prog]
theorem chk_S_A : (∃ x : Nat, x < 137 ∧ prog x = 85) ∧ (∀ x : Nat, prog x < 137) := by
  refine ⟨⟨52, by decide, by rfl⟩, ?_⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 137, prog r.val ≠ 36 := by decide
theorem chk_S_B : ¬ ((∃ x : Nat, x < 137 ∧ prog x = 36) ∧ (∀ x : Nat, prog x < 137)) := by
  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def mixStep (s i : Nat) : Nat :=
  if s % 2 == 0 then (s * 3 + 72 + 45 + i * 7) % 137
  else ((s * 2 + 62 - 25) + (s % 11) * (i + 2)) % 137

def mixLoop (s : Nat) : Nat → Nat → Nat
  | 0, _ => s
  | n + 1, i => mixLoop (mixStep s i) n (i + 1)

def prog (x : Nat) : Nat :=
  let r := x % 137
  let s0 := (r * r + 13 * r + 45) % 137
  let s4 := mixLoop s0 4 0
  (s4 + r % 15 + 15) % 137
private theorem prog_mod (x : Nat) : prog x = prog (x % 137) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 137, prog r.val ≠ 85 := by decide
theorem chk_S_A : ¬ ((∃ x : Nat, x < 137 ∧ prog x = 85) ∧ (∀ x : Nat, prog x < 137)) := by
  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∃ x : Nat, x < 137 ∧ prog x = 36) ∧ (∀ x : Nat, prog x < 137) := by
  refine ⟨⟨93, by decide, by rfl⟩, ?_⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
