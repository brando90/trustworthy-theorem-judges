set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 28 + w) % 131, (v * 3 + 41 - (21 + u % 7)) % 131)
  else
    ((v * 2 + 41 + w - 54) % 131, (u * 3 + v + 28 + w % 5) % 131)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 131
  let st := runFold ((r + 17) % 131, (r * 3 + 54) % 131) [20, 19, 22, 31, 31]
  (st.1 + st.2 + 13) % 131
private theorem prog_mod (x : Nat) : prog x = prog (x % 131) := by simp [prog]
theorem chk_S_A : (∃ x : Nat, x < 131 ∧ prog x = 67) ∧ (∀ x : Nat, prog x < 131) := by
  refine ⟨⟨101, by decide, by rfl⟩, ?_⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 131, prog r.val ≠ 16 := by decide
theorem chk_S_B : ¬ ((∃ x : Nat, x < 131 ∧ prog x = 16) ∧ (∀ x : Nat, prog x < 131)) := by
  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 41 + w) % 131, (v * 3 + 28 - (21 + u % 7)) % 131)
  else
    ((v * 2 + 28 + w - 54) % 131, (u * 3 + v + 41 + w % 5) % 131)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 131
  let st := runFold ((r + 17) % 131, (r * 3 + 54) % 131) [20, 19, 22, 31, 31]
  (st.1 + st.2 + 13) % 131
private theorem prog_mod (x : Nat) : prog x = prog (x % 131) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 131, prog r.val ≠ 67 := by decide
theorem chk_S_A : ¬ ((∃ x : Nat, x < 131 ∧ prog x = 67) ∧ (∀ x : Nat, prog x < 131)) := by
  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∃ x : Nat, x < 131 ∧ prog x = 16) ∧ (∀ x : Nat, prog x < 131) := by
  refine ⟨⟨65, by decide, by rfl⟩, ?_⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
