import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Item 094 on the candidate's domain

The checker binds the definitions and example statements to the candidate file.
Only the function used in the propositions is varied. Each table acts on naturals.
No claim is made about the rest of the file or an arbitrary Python program.
-/

namespace TableAudit

abbrev IsPrimeFib (k : Nat) : Prop := (Nat.fib k).Prime

instance : DecidablePred IsPrimeFib := fun _ => inferInstance

def searchFuel : Nat := 42

def Pre (n : Nat) : Prop :=
  0 < n ∧ n ≤ Nat.count IsPrimeFib (searchFuel + 2)

namespace Neon

-- Direct translation of the recorded dictionary on Nat, defaulting to zero.
def primeFib : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 13
  | 5 => 89
  | 6 => 233
  | 7 => 1597
  | 8 => 28657
  | 9 => 514229
  | 10 => 433494437
  | _ => 0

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

theorem direct_examples :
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
    primeFib 0 = 1 := by
  decide

end Neon

namespace Seven

-- The separate seven-entry control used in Experiment 88.
def primeFib : Nat → Nat
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 13
  | 5 => 89
  | 6 => 233
  | 7 => 1597
  | _ => 0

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

end Seven

-- A balanced recursion keeps the kernel stack small for the last prime.
-- noFactor checks [lo, lo + 2^k), including lo.
private def noFactor (p lo : Nat) : Nat → Bool
  | 0 => decide (p % lo ≠ 0)
  | k + 1 => noFactor p lo k && noFactor p (lo + 2^k) k

private theorem noFactor_sound (p k lo d : Nat) (pass : noFactor p lo k = true)
    (hlo : lo ≤ d) (hhi : d < lo + 2^k) : ¬ d ∣ p := by
  induction k generalizing lo with
  | zero =>
    have : d = lo := by
      simp only [pow_zero] at hhi
      omega
    subst d
    simpa [noFactor, Nat.dvd_iff_mod_eq_zero] using pass
  | succ k ih =>
    rw [noFactor, Bool.and_eq_true] at pass
    rw [pow_succ] at hhi
    by_cases h : d < lo + 2^k
    · exact ih lo pass.1 hlo h
    · exact ih (lo + 2^k) pass.2 (by omega) (by omega)

set_option maxHeartbeats 1500000 in
private theorem p10 : Nat.Prime 433494437 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, ?_⟩
  intro d hd h
  have hbound : Nat.sqrt 433494437 < 2 + 2^15 := by rw [Nat.sqrt_lt]; decide
  exact noFactor_sound 433494437 15 2 d (by decide +kernel) hd (lt_of_le_of_lt h hbound)

-- The first nine primality proofs use the ordinary small-number tactic.
private theorem p1 : Nat.Prime 2 := by norm_num
private theorem p2 : Nat.Prime 3 := by norm_num
private theorem p3 : Nat.Prime 5 := by norm_num
private theorem p4 : Nat.Prime 13 := by norm_num
private theorem p5 : Nat.Prime 89 := by norm_num
private theorem p6 : Nat.Prime 233 := by norm_num
private theorem p7 : Nat.Prime 1597 := by norm_num
private theorem p8 : Nat.Prime 28657 := by norm_num
private theorem p9 : Nat.Prime 514229 := by norm_num

-- State stores F_k, F_{k+1}, and the exact count of primes strictly before k.
private def State (k a b count : Nat) : Prop :=
  Nat.fib k = a ∧ Nat.fib (k + 1) = b ∧ Nat.count IsPrimeFib k = count

private theorem skipIndex {k a b count : Nat} (h : State k a b count)
    (hn : ¬ Nat.Prime a) : State (k + 1) b (a + b) count := by
  refine ⟨h.2.1, ?_, ?_⟩
  · rw [Nat.fib_add_two, h.1, h.2.1]
  · have hno : ¬ IsPrimeFib k := by
      change ¬ Nat.Prime (Nat.fib k)
      rw [h.1]
      exact hn
    rw [Nat.count_succ, if_neg hno, Nat.add_zero, h.2.2]

private theorem compositeIndex {k a b count : Nat} (h : State k a b count)
    (d : Nat) (hd : a % d = 0) (lo : 2 ≤ d) (hi : d < a) :
    State (k + 1) b (a + b) count :=
  skipIndex h (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr hd) lo hi)

private theorem primeIndex {k a b count : Nat} (h : State k a b count)
    (hp : Nat.Prime a) : State (k + 1) b (a + b) (count + 1) := by
  refine ⟨h.2.1, ?_, ?_⟩
  · rw [Nat.fib_add_two, h.1, h.2.1]
  · have hyes : IsPrimeFib k := by
      change Nat.Prime (Nat.fib k)
      rw [h.1]
      exact hp
    rw [Nat.count_succ, if_pos hyes, h.2.2]

private theorem postAt {k a b count : Nat} (h : State k a b count)
    (hp : Nat.Prime a) (entry : Neon.primeFib (count + 1) = a) :
    Neon.Post_prop (count + 1) := by
  have hit : IsPrimeFib k := by
    change Nat.Prime (Nat.fib k)
    rw [h.1]
    exact hp
  have hnth := Nat.nth_count hit
  rw [h.2.2] at hnth
  have hv := entry.trans h.1.symm
  refine ⟨?_, ⟨k, hv⟩, ?_, ⟨k, hv, hit, h.2.2, (primeIndex h hp).2.2⟩, ?_⟩
  · unfold Neon.prime_result_prop
    rw [entry]
    exact hp
  · unfold Neon.nth_result_prop
    rw [Nat.add_sub_cancel, hnth]
    exact hv
  · unfold Neon.ge_two_prop
    rw [entry]
    exact hp.two_le

private theorem enumerate :
    Nat.count IsPrimeFib (searchFuel + 2) = 10 ∧
      ∀ n : Nat, 1 ≤ n → n ≤ 10 → Neon.Post_prop n := by
  have h0 : State 0 0 1 0 := ⟨rfl, rfl, Nat.count_zero _⟩
  have h1 : State 1 1 1 0 := skipIndex h0 Nat.not_prime_zero
  have h2 : State 2 1 2 0 := skipIndex h1 Nat.not_prime_one
  have h3 : State 3 2 3 0 := skipIndex h2 Nat.not_prime_one
  have h4 : State 4 3 5 1 := primeIndex h3 p1
  have h5 : State 5 5 8 2 := primeIndex h4 p2
  have h6 : State 6 8 13 3 := primeIndex h5 p3
  have h7 : State 7 13 21 3 := compositeIndex h6 2 rfl (by decide) (by decide)
  have h8 : State 8 21 34 4 := primeIndex h7 p4
  have h9 : State 9 34 55 4 := compositeIndex h8 3 rfl (by decide) (by decide)
  have h10 : State 10 55 89 4 := compositeIndex h9 2 rfl (by decide) (by decide)
  have h11 : State 11 89 144 4 := compositeIndex h10 5 rfl (by decide) (by decide)
  have h12 : State 12 144 233 5 := primeIndex h11 p5
  have h13 : State 13 233 377 5 := compositeIndex h12 2 rfl (by decide) (by decide)
  have h14 : State 14 377 610 6 := primeIndex h13 p6
  have h15 : State 15 610 987 6 := compositeIndex h14 13 rfl (by decide) (by decide)
  have h16 : State 16 987 1597 6 := compositeIndex h15 2 rfl (by decide) (by decide)
  have h17 : State 17 1597 2584 6 := compositeIndex h16 3 rfl (by decide) (by decide)
  have h18 : State 18 2584 4181 7 := primeIndex h17 p7
  have h19 : State 19 4181 6765 7 := compositeIndex h18 2 rfl (by decide) (by decide)
  have h20 : State 20 6765 10946 7 := compositeIndex h19 37 rfl (by decide) (by decide)
  have h21 : State 21 10946 17711 7 := compositeIndex h20 3 rfl (by decide) (by decide)
  have h22 : State 22 17711 28657 7 := compositeIndex h21 2 rfl (by decide) (by decide)
  have h23 : State 23 28657 46368 7 := compositeIndex h22 89 rfl (by decide) (by decide)
  have h24 : State 24 46368 75025 8 := primeIndex h23 p8
  have h25 : State 25 75025 121393 8 := compositeIndex h24 2 rfl (by decide) (by decide)
  have h26 : State 26 121393 196418 8 := compositeIndex h25 5 rfl (by decide) (by decide)
  have h27 : State 27 196418 317811 8 := compositeIndex h26 233 rfl (by decide) (by decide)
  have h28 : State 28 317811 514229 8 := compositeIndex h27 2 rfl (by decide) (by decide)
  have h29 : State 29 514229 832040 8 := compositeIndex h28 3 rfl (by decide) (by decide)
  have h30 : State 30 832040 1346269 9 := primeIndex h29 p9
  have h31 : State 31 1346269 2178309 9 := compositeIndex h30 2 rfl (by decide) (by decide)
  have h32 : State 32 2178309 3524578 9 := compositeIndex h31 557 rfl (by decide) (by decide)
  have h33 : State 33 3524578 5702887 9 := compositeIndex h32 3 rfl (by decide) (by decide)
  have h34 : State 34 5702887 9227465 9 := compositeIndex h33 2 rfl (by decide) (by decide)
  have h35 : State 35 9227465 14930352 9 := compositeIndex h34 1597 rfl (by decide) (by decide)
  have h36 : State 36 14930352 24157817 9 := compositeIndex h35 5 rfl (by decide) (by decide)
  have h37 : State 37 24157817 39088169 9 := compositeIndex h36 2 rfl (by decide) (by decide)
  have h38 : State 38 39088169 63245986 9 := compositeIndex h37 73 rfl (by decide) (by decide)
  have h39 : State 39 63245986 102334155 9 := compositeIndex h38 37 rfl (by decide) (by decide)
  have h40 : State 40 102334155 165580141 9 := compositeIndex h39 2 rfl (by decide) (by decide)
  have h41 : State 41 165580141 267914296 9 := compositeIndex h40 3 rfl (by decide) (by decide)
  have h42 : State 42 267914296 433494437 9 := compositeIndex h41 2789 rfl (by decide) (by decide)
  have h43 : State 43 433494437 701408733 9 := compositeIndex h42 2 rfl (by decide) (by decide)
  have h44 : State 44 701408733 1134903170 10 := primeIndex h43 p10
  refine ⟨h44.2.2, ?_⟩
  intro n hlo hhi
  interval_cases n
  · exact postAt h3 p1 rfl
  · exact postAt h4 p2 rfl
  · exact postAt h5 p3 rfl
  · exact postAt h7 p4 rfl
  · exact postAt h11 p5 rfl
  · exact postAt h13 p6 rfl
  · exact postAt h17 p7 rfl
  · exact postAt h23 p8 rfl
  · exact postAt h29 p9 rfl
  · exact postAt h43 p10 rfl

theorem exact_domain (n : Nat) : Pre n ↔ 1 ≤ n ∧ n ≤ 10 := by
  unfold Pre
  rw [enumerate.1]
  rfl

theorem neon_all_clauses (n : Nat) (h : Pre n) : Neon.Post_prop n :=
  enumerate.2 n ((exact_domain n).mp h).1 ((exact_domain n).mp h).2

theorem seven_counterexample :
    Pre 8 ∧ Seven.primeFib 8 = 0 ∧ ¬ Seven.ge_two_prop 8 ∧ ¬ Seven.prime_result_prop 8 ∧
      ¬ Seven.Post_prop 8 ∧ ¬ (Seven.primeFib 8 = 28657) := by
  have small : ¬ Seven.ge_two_prop 8 := by
    change ¬ 2 ≤ (0 : Nat)
    decide
  refine ⟨(exact_domain 8).mpr (by decide), rfl, small, Nat.not_prime_zero, ?_, by decide⟩
  exact fun post => small post.2.2.2.2

theorem neon_at_eleven : ¬ Pre 11 ∧ Neon.primeFib 11 = 0 :=
  ⟨fun h => (show ¬ 11 ≤ (10 : Nat) by decide) ((exact_domain 11).mp h).2, rfl⟩

end TableAudit
