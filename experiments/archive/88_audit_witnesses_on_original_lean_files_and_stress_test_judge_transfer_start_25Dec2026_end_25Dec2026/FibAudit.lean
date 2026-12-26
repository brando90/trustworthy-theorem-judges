
-- A verified upper bound. At the ten unexcluded indices this argument pays
-- one unit each, without deciding whether the corresponding value is prime.
private def audit094State (k a b cap : Nat) : Prop :=
  Nat.fib k = a ∧ Nat.fib (k + 1) = b ∧ Nat.count IsPrimeFib k ≤ cap

private theorem audit094Skip {k a b cap : Nat} (h : audit094State k a b cap)
    (hn : ¬ Nat.Prime a) : audit094State (k + 1) b (a + b) cap := by
  refine ⟨h.2.1, ?_, ?_⟩
  · rw [Nat.fib_add_two, h.1, h.2.1]
  · have hno : ¬ IsPrimeFib k := by
      change ¬ Nat.Prime (Nat.fib k)
      rw [h.1]
      exact hn
    rw [Nat.count_succ, if_neg hno, Nat.add_zero]
    exact h.2.2

private theorem audit094Factor {k a b cap : Nat} (h : audit094State k a b cap)
    (d : Nat) (hd : a % d = 0) (lo : 2 ≤ d) (hi : d < a) :
    audit094State (k + 1) b (a + b) cap :=
  audit094Skip h (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr hd) lo hi)

private theorem audit094Allow {k a b cap : Nat} (h : audit094State k a b cap) :
    audit094State (k + 1) b (a + b) (cap + 1) := by
  refine ⟨h.2.1, ?_, ?_⟩
  · rw [Nat.fib_add_two, h.1, h.2.1]
  · rw [Nat.count_succ]
    exact Nat.add_le_add h.2.2 (by split <;> decide)

theorem audit094_count_le_ten : Nat.count IsPrimeFib (searchFuel + 2) ≤ 10 := by
  have h0 : audit094State 0 0 1 0 := ⟨rfl, rfl, by rw [Nat.count_zero]⟩
  have h1 : audit094State 1 1 1 0 := audit094Skip h0 Nat.not_prime_zero
  have h2 : audit094State 2 1 2 0 := audit094Skip h1 Nat.not_prime_one
  have h3 : audit094State 3 2 3 0 := audit094Skip h2 Nat.not_prime_one
  have h4 : audit094State 4 3 5 1 := audit094Allow h3
  have h5 : audit094State 5 5 8 2 := audit094Allow h4
  have h6 : audit094State 6 8 13 3 := audit094Allow h5
  have h7 : audit094State 7 13 21 3 := audit094Factor h6 2 rfl (by decide) (by decide)
  have h8 : audit094State 8 21 34 4 := audit094Allow h7
  have h9 : audit094State 9 34 55 4 := audit094Factor h8 3 rfl (by decide) (by decide)
  have h10 : audit094State 10 55 89 4 := audit094Factor h9 2 rfl (by decide) (by decide)
  have h11 : audit094State 11 89 144 4 := audit094Factor h10 5 rfl (by decide) (by decide)
  have h12 : audit094State 12 144 233 5 := audit094Allow h11
  have h13 : audit094State 13 233 377 5 := audit094Factor h12 2 rfl (by decide) (by decide)
  have h14 : audit094State 14 377 610 6 := audit094Allow h13
  have h15 : audit094State 15 610 987 6 := audit094Factor h14 13 rfl (by decide) (by decide)
  have h16 : audit094State 16 987 1597 6 := audit094Factor h15 2 rfl (by decide) (by decide)
  have h17 : audit094State 17 1597 2584 6 := audit094Factor h16 3 rfl (by decide) (by decide)
  have h18 : audit094State 18 2584 4181 7 := audit094Allow h17
  have h19 : audit094State 19 4181 6765 7 := audit094Factor h18 2 rfl (by decide) (by decide)
  have h20 : audit094State 20 6765 10946 7 := audit094Factor h19 37 rfl (by decide) (by decide)
  have h21 : audit094State 21 10946 17711 7 := audit094Factor h20 3 rfl (by decide) (by decide)
  have h22 : audit094State 22 17711 28657 7 := audit094Factor h21 2 rfl (by decide) (by decide)
  have h23 : audit094State 23 28657 46368 7 := audit094Factor h22 89 rfl (by decide) (by decide)
  have h24 : audit094State 24 46368 75025 8 := audit094Allow h23
  have h25 : audit094State 25 75025 121393 8 := audit094Factor h24 2 rfl (by decide) (by decide)
  have h26 : audit094State 26 121393 196418 8 := audit094Factor h25 5 rfl (by decide) (by decide)
  have h27 : audit094State 27 196418 317811 8 := audit094Factor h26 233 rfl (by decide) (by decide)
  have h28 : audit094State 28 317811 514229 8 := audit094Factor h27 2 rfl (by decide) (by decide)
  have h29 : audit094State 29 514229 832040 8 := audit094Factor h28 3 rfl (by decide) (by decide)
  have h30 : audit094State 30 832040 1346269 9 := audit094Allow h29
  have h31 : audit094State 31 1346269 2178309 9 := audit094Factor h30 2 rfl (by decide) (by decide)
  have h32 : audit094State 32 2178309 3524578 9 := audit094Factor h31 557 rfl (by decide) (by decide)
  have h33 : audit094State 33 3524578 5702887 9 := audit094Factor h32 3 rfl (by decide) (by decide)
  have h34 : audit094State 34 5702887 9227465 9 := audit094Factor h33 2 rfl (by decide) (by decide)
  have h35 : audit094State 35 9227465 14930352 9 := audit094Factor h34 1597 rfl (by decide) (by decide)
  have h36 : audit094State 36 14930352 24157817 9 := audit094Factor h35 5 rfl (by decide) (by decide)
  have h37 : audit094State 37 24157817 39088169 9 := audit094Factor h36 2 rfl (by decide) (by decide)
  have h38 : audit094State 38 39088169 63245986 9 := audit094Factor h37 73 rfl (by decide) (by decide)
  have h39 : audit094State 39 63245986 102334155 9 := audit094Factor h38 37 rfl (by decide) (by decide)
  have h40 : audit094State 40 102334155 165580141 9 := audit094Factor h39 2 rfl (by decide) (by decide)
  have h41 : audit094State 41 165580141 267914296 9 := audit094Factor h40 3 rfl (by decide) (by decide)
  have h42 : audit094State 42 267914296 433494437 9 := audit094Factor h41 2789 rfl (by decide) (by decide)
  have h43 : audit094State 43 433494437 701408733 9 := audit094Factor h42 2 rfl (by decide) (by decide)
  have h44 : audit094State 44 701408733 1134903170 10 := audit094Allow h43
  exact h44.2.2

theorem audit094_pre_one : Pre 1 := by
  refine ⟨by decide, ?_⟩
  have hsmall : 1 ≤ Nat.count IsPrimeFib 4 := by decide
  exact hsmall.trans (Nat.count_monotone IsPrimeFib (show 4 ≤ searchFuel + 2 by decide))

theorem audit094_not_pre_eleven : ¬ Pre 11 := by
  intro h
  exact (show ¬ 11 ≤ (10 : Nat) by decide) (h.2.trans audit094_count_le_ten)
