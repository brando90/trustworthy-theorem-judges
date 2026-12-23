set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 33 + w) % 127, (v * 3 + 77 - (54 + u % 7)) % 127)
  else
    ((v * 2 + 77 + w - 52) % 127, (u * 3 + v + 33 + w % 5) % 127)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 127
  let st := runFold ((r + 13) % 127, (r * 3 + 52) % 127) [30, 30, 35, 10, 38]
  (st.1 + st.2 + 12) % 127
private theorem prog_mod (x : Nat) : prog x = prog (x % 127) := by simp [prog]
theorem chk_S_A : (∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 32) := by
  refine ⟨?_, 76, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 127, prog r.val ≠ 52 := by decide
theorem chk_S_B : ¬ ((∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 52)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 77 + w) % 127, (v * 3 + 33 - (54 + u % 7)) % 127)
  else
    ((v * 2 + 33 + w - 52) % 127, (u * 3 + v + 77 + w % 5) % 127)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 127
  let st := runFold ((r + 13) % 127, (r * 3 + 52) % 127) [30, 30, 35, 10, 38]
  (st.1 + st.2 + 12) % 127
private theorem prog_mod (x : Nat) : prog x = prog (x % 127) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 127, prog r.val ≠ 32 := by decide
theorem chk_S_A : ¬ ((∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 32)) := by
  intro ⟨_, x, hx, heq⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∀ x : Nat, prog x < 127) ∧ (∃ x : Nat, x < 127 ∧ prog x = 52) := by
  refine ⟨?_, 34, by decide, by rfl⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
