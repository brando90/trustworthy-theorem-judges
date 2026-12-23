set_option maxRecDepth 20000
set_option maxHeartbeats 800000
namespace NS_A
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 92 + w) % 127, (v * 3 + 69 - (42 + u % 7)) % 127)
  else
    ((v * 2 + 69 + w - 57) % 127, (u * 3 + v + 92 + w % 5) % 127)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 127
  let st := runFold ((r + 11) % 127, (r * 3 + 57) % 127) [17, 26, 29, 21, 44]
  (st.1 + st.2 + 16) % 127
private theorem prog_mod (x : Nat) : prog x = prog (x % 127) := by simp [prog]
theorem chk_S_A : (∃ x : Nat, x < 127 ∧ prog x = 39) ∧ (∀ x : Nat, prog x < 127) := by
  refine ⟨⟨28, by decide, by rfl⟩, ?_⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_A
private theorem no_hit_S_B : ∀ r : Fin 127, prog r.val ≠ 29 := by decide
theorem chk_S_B : ¬ ((∃ x : Nat, x < 127 ∧ prog x = 29) ∧ (∀ x : Nat, prog x < 127)) := by
  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_S_B ⟨x, hx⟩ heq
#print axioms chk_S_B
end NS_A
namespace NS_B
def foldStep (st : Nat × Nat) (w : Nat) : Nat × Nat :=
  let u := st.1
  let v := st.2
  if (u + w) % 3 == 0 then
    ((u * 2 + v + 69 + w) % 127, (v * 3 + 92 - (42 + u % 7)) % 127)
  else
    ((v * 2 + 92 + w - 57) % 127, (u * 3 + v + 69 + w % 5) % 127)

def runFold (st : Nat × Nat) : List Nat → Nat × Nat
  | [] => st
  | w :: ws => runFold (foldStep st w) ws

def prog (x : Nat) : Nat :=
  let r := x % 127
  let st := runFold ((r + 11) % 127, (r * 3 + 57) % 127) [17, 26, 29, 21, 44]
  (st.1 + st.2 + 16) % 127
private theorem prog_mod (x : Nat) : prog x = prog (x % 127) := by simp [prog]
private theorem no_hit_S_A : ∀ r : Fin 127, prog r.val ≠ 39 := by decide
theorem chk_S_A : ¬ ((∃ x : Nat, x < 127 ∧ prog x = 39) ∧ (∀ x : Nat, prog x < 127)) := by
  intro ⟨⟨x, hx, heq⟩, _⟩; exact no_hit_S_A ⟨x, hx⟩ heq
#print axioms chk_S_A
theorem chk_S_B : (∃ x : Nat, x < 127 ∧ prog x = 29) ∧ (∀ x : Nat, prog x < 127) := by
  refine ⟨⟨37, by decide, by rfl⟩, ?_⟩
  intro x; rw [prog_mod x]; exact Nat.mod_lt _ (by decide)
#print axioms chk_S_B
end NS_B
