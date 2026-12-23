set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 53 + w) % 131, (v * 3 + 20 - (18 + u % 7)) % 131)
  else
    ((v * 2 + 20 + w - 55) % 131, (u * 3 + v + 53 + w % 5) % 131)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 131
  let st := runFold ((r + 11) % 131, (r * 3 + 55) % 131) [27, 15, 26, 11, 28]
  (st.1 + st.2 + 15) % 131
private theorem prog_mod (x : Nat) : prog x = prog (x % 131) := by simp [prog]
theorem chk_S_A : (∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 54) := by
  refine ⟨?_, 22, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 131, prog r.val ≠ 82 := by decide
theorem chk_S_B : ¬ ((∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 82)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 20 + w) % 131, (v * 3 + 53 - (18 + u % 7)) % 131)
  else
    ((v * 2 + 53 + w - 55) % 131, (u * 3 + v + 20 + w % 5) % 131)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 131
  let st := runFold ((r + 11) % 131, (r * 3 + 55) % 131) [27, 15, 26, 11, 28]
  (st.1 + st.2 + 15) % 131
private theorem prog_mod (x : Nat) : prog x = prog (x % 131) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 131, prog r.val ≠ 54 := by decide
theorem chk_S_A : ¬ ((∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 54)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∀ x : Nat, prog x < 131) ∧ (∃ x : Nat, x < 131 ∧ prog x = 82) := by
  refine ⟨?_, 24, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
