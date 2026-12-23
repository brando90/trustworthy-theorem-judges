set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 44 + w) % 127, (v * 3 + 67 - (13 + u % 7)) % 127)
  else
    ((v * 2 + 67 + w - 24) % 127, (u * 3 + v + 44 + w % 5) % 127)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 127
  let st := runFold ((r + 17) % 127, (r * 3 + 24) % 127) [38, 19, 14, 12, 19]
  (st.1 + st.2 + 11) % 127
private theorem prog_mod (x : Nat) : prog x = prog (x % 127) := by simp [prog]
theorem chk_S_A : (∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 96) := by
  refine ⟨?_, 72, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 127, prog r.val ≠ 65 := by decide
theorem chk_S_B : ¬ ((∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 65)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 67 + w) % 127, (v * 3 + 44 - (13 + u % 7)) % 127)
  else
    ((v * 2 + 44 + w - 24) % 127, (u * 3 + v + 67 + w % 5) % 127)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 127
  let st := runFold ((r + 17) % 127, (r * 3 + 24) % 127) [38, 19, 14, 12, 19]
  (st.1 + st.2 + 11) % 127
private theorem prog_mod (x : Nat) : prog x = prog (x % 127) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 127, prog r.val ≠ 96 := by decide
theorem chk_S_A : ¬ ((∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 96)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 65) := by
  refine ⟨?_, 16, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
