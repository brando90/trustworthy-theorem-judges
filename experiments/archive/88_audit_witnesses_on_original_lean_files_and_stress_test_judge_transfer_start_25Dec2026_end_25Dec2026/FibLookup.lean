
namespace AuditLookup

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

def primeFib : Nat → Nat
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 13
  | 5 => 89
  | 6 => 233
  | 7 => 1597
  | _ => 0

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

theorem lookup_examples :
    primeFib 1 = 2 ∧
    primeFib 2 = 3 ∧
    primeFib 3 = 5 ∧
    primeFib 4 = 13 ∧
    primeFib 5 = 89 ∧
    primeFib 6 = 233 ∧
    primeFib 7 = 1597 ∧
    ¬ (primeFib 1 = 3) ∧
    ¬ (primeFib 3 = 7) := by
  decide

theorem lookup_after_seven (n : Nat) (hn : 8 ≤ n) : primeFib n = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm, Nat.add_comm]
  rfl

private theorem pass_divisor (p k f : Nat) (hf : f ≠ 0) (hk : ¬ k * k > p)
    (hd : p % k ≠ 0) (next : isPrime.loop p (k + 1) (f - 1) = true) :
    isPrime.loop p k f = true := by
  rw [isPrime.loop, if_neg hf, if_neg hk, if_neg hd]
  exact next

private theorem finish_divisors (p k f : Nat) (hf : f ≠ 0) (hk : k * k > p) :
    isPrime.loop p k f = true := by
  rw [isPrime.loop, if_neg hf, if_pos hk]

private theorem first_divisor (p : Nat) (h : ¬ p < 2)
    (tested : isPrime.loop p 2 p = true) : isPrime p = true := by
  rw [isPrime, if_neg h]
  exact tested

private theorem lookup_prime_1 : isPrime (primeFib 1) = true := by
  refine first_divisor 2 (by decide) ?_
  exact finish_divisors 2 2 2 (by decide) (by decide)

private theorem lookup_prime_2 : isPrime (primeFib 2) = true := by
  refine first_divisor 3 (by decide) ?_
  exact finish_divisors 3 2 3 (by decide) (by decide)

private theorem lookup_prime_3 : isPrime (primeFib 3) = true := by
  refine first_divisor 5 (by decide) ?_
  refine pass_divisor 5 2 5 (by decide) (by decide) (by decide) ?_
  exact finish_divisors 5 3 4 (by decide) (by decide)

private theorem lookup_prime_4 : isPrime (primeFib 4) = true := by
  refine first_divisor 13 (by decide) ?_
  refine pass_divisor 13 2 13 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 13 3 12 (by decide) (by decide) (by decide) ?_
  exact finish_divisors 13 4 11 (by decide) (by decide)

private theorem lookup_prime_5 : isPrime (primeFib 5) = true := by
  refine first_divisor 89 (by decide) ?_
  refine pass_divisor 89 2 89 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 3 88 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 4 87 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 5 86 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 6 85 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 7 84 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 8 83 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 89 9 82 (by decide) (by decide) (by decide) ?_
  exact finish_divisors 89 10 81 (by decide) (by decide)

private theorem lookup_prime_6 : isPrime (primeFib 6) = true := by
  refine first_divisor 233 (by decide) ?_
  refine pass_divisor 233 2 233 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 3 232 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 4 231 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 5 230 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 6 229 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 7 228 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 8 227 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 9 226 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 10 225 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 11 224 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 12 223 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 13 222 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 14 221 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 233 15 220 (by decide) (by decide) (by decide) ?_
  exact finish_divisors 233 16 219 (by decide) (by decide)

private theorem lookup_prime_7 : isPrime (primeFib 7) = true := by
  refine first_divisor 1597 (by decide) ?_
  refine pass_divisor 1597 2 1597 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 3 1596 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 4 1595 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 5 1594 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 6 1593 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 7 1592 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 8 1591 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 9 1590 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 10 1589 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 11 1588 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 12 1587 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 13 1586 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 14 1585 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 15 1584 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 16 1583 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 17 1582 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 18 1581 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 19 1580 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 20 1579 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 21 1578 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 22 1577 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 23 1576 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 24 1575 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 25 1574 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 26 1573 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 27 1572 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 28 1571 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 29 1570 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 30 1569 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 31 1568 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 32 1567 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 33 1566 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 34 1565 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 35 1564 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 36 1563 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 37 1562 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 38 1561 (by decide) (by decide) (by decide) ?_
  refine pass_divisor 1597 39 1560 (by decide) (by decide) (by decide) ?_
  exact finish_divisors 1597 40 1559 (by decide) (by decide)

theorem lookup_meets_post (n : Nat) (h : Pre n) : Post_prop n := by
  unfold Pre at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ hn
    have hmax : n ≤ 7 := by
      by_contra hbad
      exact hn (lookup_after_seven n (by omega))
    interval_cases n
    · exact lookup_prime_1
    · exact lookup_prime_2
    · exact lookup_prime_3
    · exact lookup_prime_4
    · exact lookup_prime_5
    · exact lookup_prime_6
    · exact lookup_prime_7
  · intro _
    by_cases hlarge : 8 ≤ n
    · exact ⟨0, (lookup_after_seven n hlarge).symm⟩
    have hmax : n ≤ 7 := by omega
    interval_cases n
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨13, rfl⟩
    · exact ⟨17, rfl⟩
  · intro _ hn
    have hmax : n ≤ 6 := by
      by_contra hbad
      exact hn (lookup_after_seven (n + 1) (by omega))
    interval_cases n <;> decide
  · intro _ hn
    exact Nat.pos_of_ne_zero hn

theorem lookup_zero_at_eight : Pre 8 ∧ primeFib 8 = 0 ∧ ¬ Nat.Prime (primeFib 8) :=
  ⟨by unfold Pre; decide, rfl, Nat.not_prime_zero⟩


end AuditLookup
