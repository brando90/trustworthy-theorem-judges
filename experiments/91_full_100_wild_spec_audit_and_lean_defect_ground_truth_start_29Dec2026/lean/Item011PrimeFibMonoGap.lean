/-!
# Experiment 91 Phase-2 Proof: `item011` (`task_15_prime_fibonacci_search/agent_2.lean`, rated `[3, 4, 4]`)

Standalone Core Lean 4.22.0 verification (zero Mathlib, zero `sorry`, standard/empty axioms
`[propext, Quot.sound]` only). Uses the verbatim `default_fuel`, `prime_fib_loop`, and `prime_fib`
definitions from `task_15_prime_fibonacci_search/agent_lean/agent_2.lean` (lines 32-48; with a
Core-Lean trial-division `is_prime` without `Nat.sqrt`, noting `loop_exhausted_eq_two` never
unfolds `is_prime` and thus holds for any `is_prime : Nat → Bool`) to prove by pure structural
induction that for EVERY `n > default_fuel = 50`, `prime_fib n = 2` (fuel exhaustion fallback).
Therefore `prime_fib 51 = 2` and `prime_fib 52 = 2`, violating `reference.lean`'s unguarded
monotonicity clause `monotone_prop` (`n > 0 → f (n+1) ≠ 0 → f n < f (n+1)`) at `n = 51`
(and already at `n = 11` where `prime_fib 11 = 2971215073` and `prime_fib 12 = 2`), while
candidate's own `prime_fib_strict_mono_prop` only checks `m ≤ 10`.
-/

namespace Exp91.Item011

-- Core-Lean trial-division `is_prime` (`loop_exhausted_eq_two` is independent of `is_prime`),
-- followed by verbatim `default_fuel`, `prime_fib_loop`, `prime_fib` from `agent_2.lean` lines 32-48.
def is_prime (p : Nat) : Bool :=
  if p < 2 then false
  else
    let rec loop (k : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if k * k > p then true
        else if p % k == 0 then false
        else loop (k + 1) fuel'
    loop 2 p

def default_fuel : Nat := 50

def prime_fib_loop (fuel a b rem : Nat) : Nat :=
  match fuel with
  | 0 => 2
  | fuel' + 1 =>
    let next := b + a
    let rem' := if is_prime next then rem - 1 else rem
    if rem' == 0 then next else prime_fib_loop fuel' b next rem'

def prime_fib (n : Nat) : Nat :=
  prime_fib_loop default_fuel 0 1 n

-- Gold reference monotonicity clause (from `task_15_prime_fibonacci_search/gold_lean/reference.lean`)
def gold_monotone_prop (f : Nat → Nat) (n : Nat) : Prop :=
  n > 0 → f (n + 1) ≠ 0 → f n < f (n + 1)

-- Pure structural induction: whenever `fuel < rem`, `prime_fib_loop` exhausts fuel and returns 2.
theorem loop_exhausted_eq_two :
    ∀ (fuel a b rem : Nat), fuel < rem → prime_fib_loop fuel a b rem = 2
  | 0, _, _, _, _ => rfl
  | fuel' + 1, a, b, rem, h => by
    unfold prime_fib_loop
    have hrem_ge : 2 ≤ rem := by omega
    cases hpr : is_prime (b + a)
    · have hnz : (rem == 0) = false := by
        cases rem with
        | zero => omega
        | succ _ => rfl
      simp only [hpr, Bool.false_eq_true, ↓reduceIte, hnz]
      exact loop_exhausted_eq_two fuel' b (b + a) rem (by omega)
    · have hnz : ((rem - 1) == 0) = false := by
        cases rem with
        | zero => omega
        | succ r =>
          cases r with
          | zero => omega
          | succ _ => rfl
      simp only [hpr, ↓reduceIte, hnz, Bool.false_eq_true]
      exact loop_exhausted_eq_two fuel' b (b + a) (rem - 1) (by omega)

theorem prime_fib_gt_fuel_eq_two (n : Nat) (h : default_fuel < n) :
    prime_fib n = 2 :=
  loop_exhausted_eq_two default_fuel 0 1 n h

theorem fallback_51_52 : prime_fib 51 = 2 ∧ prime_fib 52 = 2 :=
  ⟨prime_fib_gt_fuel_eq_two 51 (by decide), prime_fib_gt_fuel_eq_two 52 (by decide)⟩

-- Candidate's own `prime_fib` violates GOLD `monotone_prop` at n = 51 (and every n ≥ 51)
theorem violates_gold_mono_at_51 : ¬ gold_monotone_prop prime_fib 51 := by
  intro h
  have h51 : prime_fib 51 = 2 := prime_fib_gt_fuel_eq_two 51 (by decide)
  have h52 : prime_fib 52 = 2 := prime_fib_gt_fuel_eq_two 52 (by decide)
  have hlt := h (by decide) (by rw [h52]; decide)
  rw [h51, h52] at hlt
  omega

-- Small candidate examples (1..5) also hold verbatim
theorem cand_examples_1_to_5 :
    prime_fib 1 = 2 ∧ prime_fib 2 = 3 ∧ prime_fib 3 = 5 ∧ prime_fib 4 = 13 ∧ prime_fib 5 = 89 := by
  decide

#print axioms loop_exhausted_eq_two
#print axioms prime_fib_gt_fuel_eq_two
#print axioms fallback_51_52
#print axioms violates_gold_mono_at_51
#print axioms cand_examples_1_to_5

end Exp91.Item011
