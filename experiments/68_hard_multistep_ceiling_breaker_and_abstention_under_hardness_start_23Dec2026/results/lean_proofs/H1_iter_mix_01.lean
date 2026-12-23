set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def mixStep (s i : Nat) : Nat :=
  if s % 2 == 0 then (s * 3 + 77 + 14 + i * 7) % 131
  else ((s * 2 + 17 - 41) + (s % 11) * (i + 2)) % 131

def mixLoop (s : Nat) : Nat → Nat → Nat
  | 0, _ => s
  | n + 1, i => mixLoop (mixStep s i) n (i + 1)

def prog (x : Nat) : Nat :=
  let r := x % 131
  let s0 := (r * r + 11 * r + 14) % 131
  let s4 := mixLoop s0 4 0
  (s4 + r % 13 + 13) % 131
private theorem prog_mod (x : Nat) : prog x = prog (x % 131) := by simp [prog]
theorem chk_S_A : (∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 36) := by
  refine ⟨?_, 114, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 131, prog r.val ≠ 29 := by decide
theorem chk_S_B : ¬ ((∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 29)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def mixStep (s i : Nat) : Nat :=
  if s % 2 == 0 then (s * 3 + 17 + 14 + i * 7) % 131
  else ((s * 2 + 77 - 41) + (s % 11) * (i + 2)) % 131

def mixLoop (s : Nat) : Nat → Nat → Nat
  | 0, _ => s
  | n + 1, i => mixLoop (mixStep s i) n (i + 1)

def prog (x : Nat) : Nat :=
  let r := x % 131
  let s0 := (r * r + 11 * r + 14) % 131
  let s4 := mixLoop s0 4 0
  (s4 + r % 13 + 13) % 131
private theorem prog_mod (x : Nat) : prog x = prog (x % 131) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 131, prog r.val ≠ 36 := by decide
theorem chk_S_A : ¬ ((∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 36)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 29) := by
  refine ⟨?_, 27, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
