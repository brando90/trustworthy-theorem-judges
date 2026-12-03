import Mathlib

/-- Faithful model of the Python `while` loop.  The fuel only models termination:
for `2 ≤ base` the loop never needs more than `x.toNat` iterations. -/
def loop : ℕ → String → ℤ → ℤ → String
  | 0, ret, _, _ => ret
  | fuel + 1, ret, x, base =>
    if x > 0 then loop fuel (toString (x % base) ++ ret) (x / base) base else ret

/-- Python `change_base`. -/
def change_base (x base : ℤ) : String :=
  loop (x.toNat + 1) "" x base

/-- Precondition: base from 2 through 9 (x arbitrary). -/
def Pre (_x base : ℤ) : Prop := 2 ≤ base ∧ base ≤ 9

/-- Postcondition. -/
def Post (x base : ℤ) (s : String) : Prop :=
  (x ≤ 0 → s = "") ∧
  (0 < x → ∃ ds : List ℕ,
      s.toList = ds.map Nat.digitChar ∧
      (∀ d ∈ ds, (d : ℤ) < base) ∧
      ds.head? ≠ some 0 ∧
      (Nat.ofDigits base ds.reverse : ℤ) = x)

theorem digit_toList (k : ℕ) (hk : k < 10) :
    (toString (k : ℤ)).toList = [Nat.digitChar k] := by
  interval_cases k <;> first | rfl | decide | simp [Nat.digitChar]

theorem loop_spec (b : ℕ) (hb2 : 2 ≤ b) (hb9 : b ≤ 9) :
    ∀ (fuel n : ℕ) (ret : String), n ≤ fuel →
      (loop fuel ret (n : ℤ) (b : ℤ)).toList
        = ((Nat.digits b n).reverse.map Nat.digitChar) ++ ret.toList := by
  intro fuel
  induction fuel with
  | zero =>
    intro n ret h
    have : n = 0 := by omega
    subst this
    simp [loop]
  | succ fuel ih =>
    intro n ret h
    by_cases hn : n = 0
    · subst hn
      simp [loop]
    · have hpos : (n : ℤ) > 0 := by
        have : 0 < n := Nat.pos_of_ne_zero hn
        exact_mod_cast this
      have h1 : ((n : ℤ) % (b : ℤ)) = ((n % b : ℕ) : ℤ) := by norm_cast
      have h2 : ((n : ℤ) / (b : ℤ)) = ((n / b : ℕ) : ℤ) := by norm_cast
      have hle : n / b ≤ fuel := by
        have := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega : 1 < b)
        omega
      have hlt : n % b < 10 := by
        have := Nat.mod_lt n (by omega : b > 0)
        omega
      first
        | rw [loop, if_pos hpos]
        | simp only [loop, if_pos hpos]
      rw [h1, h2]
      rw [ih (n / b) _ hle]
      rw [String.toList_append, digit_toList (n % b) hlt,
        Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)]
      simp

theorem change_base_nonpos (x base : ℤ) (hx : x ≤ 0) : change_base x base = "" := by
  have : ¬ (0 < x) := not_lt.mpr hx
  simp [change_base, loop, this]

theorem change_base_correct (x base : ℤ) (h : Pre x base) :
    Post x base (change_base x base) := by
  obtain ⟨h2, h9⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, base = b :=
    ⟨base.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  unfold Post
  constructor
  · intro hx
    exact change_base_nonpos x _ hx
  · intro hx
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n := ⟨x.toNat, (Int.toNat_of_nonneg hx.le).symm⟩
    have hb2 : 2 ≤ b := by omega
    have hb9 : b ≤ 9 := by omega
    have hn0 : n ≠ 0 := by omega
    have key := loop_spec b hb2 hb9 (n + 1) n "" (by omega)
    have hcs : change_base (n : ℤ) (b : ℤ) = loop (n + 1) "" (n : ℤ) (b : ℤ) := by
      simp [change_base]
    have he : "".toList = [] := rfl
    have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
    have hl := Nat.getLast_digit_ne_zero b hn0
    refine ⟨(Nat.digits b n).reverse, ?_, ?_, ?_, ?_⟩
    · rw [hcs, key]
      simp [he]
    · intro d hd
      rw [List.mem_reverse] at hd
      have := Nat.digits_lt_base (by omega : 1 < b) hd
      exact_mod_cast this
    · intro hh
      first
        | (rw [List.head?_reverse, List.getLast?_eq_getLast _ hne] at hh
           exact hl (Option.some.inj hh))
        | (simp [List.getLast?_eq_getLast_of_ne_nil hne] at hh
           exact hl hh)
    · rw [List.reverse_reverse]
      have := Nat.coe_ofDigits ℤ b (Nat.digits b n)
      rw [Nat.ofDigits_digits] at this
      exact this.symm
