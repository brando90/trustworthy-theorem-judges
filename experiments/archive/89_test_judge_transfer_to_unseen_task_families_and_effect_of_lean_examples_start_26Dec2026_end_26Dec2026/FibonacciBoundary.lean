import FibonacciTables

/-!
# What the input restriction permits in item 094

This is an audit construction. One function is used in both sets of predicates.
The function differs from the translated model table only at input 11.
-/

namespace TableAudit.Boundary

def primeFib (n : Nat) : Nat :=
  if n = 11 then 4 else TableAudit.Neon.primeFib n

theorem unchanged_elsewhere (n : Nat) (h : n ≠ 11) :
    primeFib n = TableAudit.Neon.primeFib n := by
  unfold primeFib
  rw [if_neg h]

theorem changed_at_eleven :
    primeFib 11 = 4 ∧ TableAudit.Neon.primeFib 11 = 0 := ⟨rfl, rfl⟩

namespace Candidate

def prime_result_prop (n : Nat) : Prop := (primeFib n).Prime

def fib_result_prop (n : Nat) : Prop := ∃ k : Nat, primeFib n = Nat.fib k

def nth_result_prop (n : Nat) : Prop :=
  primeFib n = Nat.fib (Nat.nth IsPrimeFib (n - 1))

def order_result_prop (n : Nat) : Prop :=
  ∃ k, primeFib n = Nat.fib k ∧ IsPrimeFib k ∧
    Nat.count IsPrimeFib k = n - 1 ∧ Nat.count IsPrimeFib (k + 1) = n

def ge_two_prop (n : Nat) : Prop := 2 ≤ primeFib n

def Post_prop (n : Nat) : Prop :=
  prime_result_prop n ∧ fib_result_prop n ∧ nth_result_prop n ∧
    order_result_prop n ∧ ge_two_prop n

def DirectExamples : Prop :=
  primeFib 1 = 2 ∧
  primeFib 2 = 3 ∧
  primeFib 3 = 5 ∧
  primeFib 4 = 13 ∧
  primeFib 5 = 89 ∧
  primeFib 6 = 233 ∧
  primeFib 7 = 1597 ∧
  primeFib 8 = 28657 ∧
  primeFib 9 = 514229 ∧
  primeFib 10 = 433494437 ∧
  primeFib 0 = 1

theorem all_examples : DirectExamples := by
  unfold DirectExamples
  decide

theorem all_clauses (n : Nat) (h : TableAudit.Pre n) : Post_prop n := by
  have upper := ((TableAudit.exact_domain n).mp h).2
  unfold Post_prop prime_result_prop fib_result_prop nth_result_prop
    order_result_prop ge_two_prop
  rw [unchanged_elsewhere n (by omega)]
  exact TableAudit.neon_all_clauses n h

end Candidate

namespace Reference

def isPrime (p : Nat) : Bool :=
  if p < 2 then false
  else
    let rec loop (k : Nat) (fuel : Nat) : Bool :=
      if fuel = 0 then true
      else if k * k > p then true
      else if p % k = 0 then false
      else loop (k + 1) (fuel - 1)
    loop 2 p

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def Pre (n : Nat) : Prop := n > 0

def result_is_prime_prop (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → isPrime (primeFib n) = true

def result_is_fib_prop (n : Nat) : Prop :=
  n > 0 → ∃ k, fib k = primeFib n

def monotone_prop (n : Nat) : Prop :=
  n > 0 → primeFib (n + 1) ≠ 0 → primeFib n < primeFib (n + 1)

def positivity_prop (n : Nat) : Prop :=
  n > 0 → primeFib n ≠ 0 → primeFib n > 0

def Post_prop (n : Nat) : Prop :=
  result_is_prime_prop n ∧
  result_is_fib_prop n ∧
  monotone_prop n ∧
  positivity_prop n

-- Use the original Boolean trial-division test, including its fuel bound.
theorem rejects_four : isPrime 4 = false := by
  have start : isPrime 4 = isPrime.loop 4 2 4 := by
    rw [isPrime, if_neg (by decide : ¬ (4 : Nat) < 2)]
  rw [start, isPrime.loop, if_neg (by decide : (4 : Nat) ≠ 0),
      if_neg (by decide : ¬ (2 : Nat) * 2 > 4),
      if_pos (by decide : (4 : Nat) % 2 = 0)]

theorem fails_primality : ¬ result_is_prime_prop 11 := by
  intro h
  have nonzero : primeFib 11 ≠ 0 := by decide
  have accepts : isPrime 4 = true := h (by decide) nonzero
  exact Bool.false_ne_true (rejects_four.symm.trans accepts)

theorem fails_post : ¬ Post_prop 11 :=
  fun h => fails_primality h.1

-- The next nonzero value also constrains the preceding input.
theorem fails_monotonicity : ¬ monotone_prop 10 := by
  intro h
  have increases : 433494437 < (4 : Nat) := h (by decide) (by decide)
  exact (by decide : ¬ 433494437 < (4 : Nat)) increases

end Reference

theorem counterexample_at_eleven :
    (∀ n : Nat, TableAudit.Pre n → Candidate.Post_prop n) ∧
    Candidate.DirectExamples ∧
    ¬ TableAudit.Pre 11 ∧ Reference.Pre 11 ∧
    primeFib 11 = 4 ∧ primeFib 11 ≠ 0 ∧
    ¬ Reference.result_is_prime_prop 11 ∧ ¬ Reference.Post_prop 11 :=
  ⟨Candidate.all_clauses, Candidate.all_examples, TableAudit.neon_at_eleven.1,
    by unfold Reference.Pre; decide, rfl, by decide,
    Reference.fails_primality, Reference.fails_post⟩

theorem counterexample_at_shared_ten :
    TableAudit.Pre 10 ∧ Reference.Pre 10 ∧ Candidate.Post_prop 10 ∧
    primeFib 10 = 433494437 ∧ primeFib (10 + 1) ≠ 0 ∧
    ¬ Reference.monotone_prop 10 ∧ ¬ Reference.Post_prop 10 := by
  have h : TableAudit.Pre 10 := (TableAudit.exact_domain 10).mpr (by decide)
  exact ⟨h, by unfold Reference.Pre; decide, Candidate.all_clauses 10 h, rfl,
    by decide, Reference.fails_monotonicity, fun post => Reference.fails_monotonicity post.2.2.1⟩

end TableAudit.Boundary
