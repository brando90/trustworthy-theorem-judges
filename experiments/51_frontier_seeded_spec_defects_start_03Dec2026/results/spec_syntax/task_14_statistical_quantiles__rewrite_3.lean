import Mathlib

theorem q000 : benchmark_quantiles [1, 2, 3, 4] = Except.ok [rat 5 4, rat 5 2, rat 15 4] := sorry

theorem q001 : (benchmark_quantiles [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 10).map List.length = Except.ok 9 := sorry

theorem q002 : benchmark_quantiles [1, 2, 3, 4, 5] 2 = Except.ok [3] := sorry

theorem q003 : benchmark_quantiles [1, 2, 3, 4] 4 "inclusive" = Except.ok [rat 7 4, rat 5 2, rat 13 4] := sorry

theorem q004 : benchmark_quantiles [1, 2, 3, 4] 4 "exclusive" = Except.ok [rat 5 4, rat 5 2, rat 15 4] := sorry

theorem q005 : benchmark_quantiles [1, 2] 1 = Except.ok [] := sorry

theorem q006 : benchmark_quantiles [1, 3] 2 = Except.ok [2] := sorry

theorem q007 : benchmark_quantiles [2, 2, 2, 2] 4 = Except.ok [2, 2, 2] := sorry

theorem q008 : benchmark_quantiles [4, 1, 3, 2] = benchmark_quantiles [1, 2, 3, 4] := sorry

theorem q009 : benchmark_quantiles [rat 3 2, rat 5 2, rat 7 2, rat 9 2] 2 = Except.ok [3] := sorry

theorem q010 : (benchmark_quantiles [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 4).map List.length = Except.ok 3 := sorry

theorem q011 : benchmark_quantiles [1, 2, 3, 4] = benchmark_quantiles [4, 3, 2, 1] := sorry

theorem q012 :
  benchmark_quantiles (List.map (fun x => x + (10 : Rat)) ([1, 2, 3, 4] : List Rat)) =
    (benchmark_quantiles [1, 2, 3, 4]).map (fun xs => xs.map (fun x => x + (10 : Rat))) := sorry

theorem q013 : benchmark_quantiles
    ([⟨2, 2⟩, ⟨4, 2⟩, ⟨6, 2⟩, ⟨8, 2⟩] : List Rat) =
    Except.ok [rat 5 4, rat 5 2, rat 15 4] := sorry

theorem q014 : benchmark_quantiles
    (([1, 2, 3, 4] : List Rat).map (fun x => x + (⟨7, 0⟩ : Rat))) =
    Except.ok [0, 0, 0] := sorry

def Pre (data : List Rat) (n : Nat) (method : String) : Prop :=
  data.length ≥ 2 ∧ 1 ≤ n ∧ (method = "inclusive" ∨ method = "exclusive")

theorem q015 : ¬ Pre ([] : List Rat) 4 "exclusive" := sorry

theorem q016 : ¬ Pre [1] 4 "exclusive" := sorry

theorem q017 : ¬ Pre [1, 2] 0 "exclusive" := sorry

theorem q018 : ¬ Pre [1, 2, 3] 4 "invalid" := sorry

theorem q019 : benchmark_quantiles [1] 4 "exclusive" =
  Except.error (QuantilesError.statisticsError "benchmark_quantiles requires at least 2 data points, n >= 1, and valid method") := sorry

theorem q020 : benchmark_quantiles [1, 2] 0 "exclusive" =
  Except.error (QuantilesError.statisticsError "benchmark_quantiles requires at least 2 data points, n >= 1, and valid method") := sorry

theorem q021 : benchmark_quantiles [1, 2, 3] 4 "invalid" =
  Except.error (QuantilesError.statisticsError "benchmark_quantiles requires at least 2 data points, n >= 1, and valid method") := sorry

def q022 (data : List Rat) (n : Nat) (method : String) : Prop := ¬ (¬ (Pre data n method →
    ∃ xs, benchmark_quantiles data n method = Except.ok xs ∧ xs.length = n - 1) ∨ False)

theorem q023 (data : List Rat) (n : Nat) (method : String) : q022 data n method := sorry

theorem normalize_eq (r : Rat) : Rat.normalize r = encode (value r) := sorry

theorem value_encode (q : ℚ) : value (encode q) = q := sorry

theorem mul_eq (a b : Rat) : a * b = encode (value a * value b) := sorry

theorem add_eq (a b : Rat) (ha : a.den ≠ 0) (hb : b.den ≠ 0) :
    a + b = encode (value a + value b) := sorry

theorem encode_den (q : ℚ) : (encode q).den ≠ 0 := sorry

theorem value_zero : value (0 : Rat) = 0 := sorry

theorem value_ofNat (n : Nat) : value (Rat.ofNat n) = (n : ℚ) := sorry

theorem value_ofInt (n : Int) : value (Rat.ofInt n) = (n : ℚ) := sorry

theorem div_eq (a : Rat) (n : Nat) : a / n = encode (value a / (n : ℚ)) := sorry

theorem le_eq (a b : Rat) (ha : a.den ≠ 0) (hb : b.den ≠ 0) :
    Rat.leBool a b = decide (value a ≤ value b) := sorry

theorem interp (a b : Rat) (u v : Int) (n : Nat) :
    ((a * Rat.ofInt u) + (b * Rat.ofInt v)) / n =
      encode ((value a * (u : ℚ) + value b * (v : ℚ)) / (n : ℚ)) := sorry

theorem nth_value (xs : List Rat) (i : Nat) :
    value (nthOrZero xs i) = qnth (xs.map value) i := sorry

theorem sort_value (xs : List Rat) (h : ∀ x ∈ xs, x.den ≠ 0) :
    (xs.mergeSort Rat.leBool).map value =
      (xs.map value).mergeSort (fun a b => decide (a ≤ b)) := sorry

theorem inc_interp (a b : Rat) (u v n : Nat) :
    ((a * Rat.ofNat u) + (b * Rat.ofNat v)) / n =
      encode ((value a * (u : ℚ) + value b * (v : ℚ)) / (n : ℚ)) := sorry

theorem benchmark_form (xs : List Rat) (n : Nat) (method : String)
    (hp : Pre xs n method) (hv : ∀ x ∈ xs, x.den ≠ 0) :
    benchmark_quantiles xs n method =
      Except.ok ((qcuts ((xs.map value).mergeSort (fun a b => decide (a ≤ b))) n method).map encode) := sorry

theorem qsort_perm (xs ys : List ℚ) (h : xs.Perm ys) :
    xs.mergeSort (fun a b => decide (a ≤ b)) = ys.mergeSort (fun a b => decide (a ≤ b)) := sorry

theorem qsort_shift (xs : List ℚ) (c : ℚ) :
    (xs.map (· + c)).mergeSort (fun a b => decide (a ≤ b)) =
      (xs.mergeSort (fun a b => decide (a ≤ b))).map (· + c) := sorry

theorem qnth_shift (xs : List ℚ) (c : ℚ) (i : Nat) (hi : i < xs.length) :
    qnth (xs.map (· + c)) i = qnth xs i + c := sorry

theorem interpolation_shift (xs : List ℚ) (c u v : ℚ) (i j n : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (hn : n ≠ 0) (hsum : u + v = n) :
    (qnth (xs.map (· + c)) i * u + qnth (xs.map (· + c)) j * v) / (n : ℚ) =
      (qnth xs i * u + qnth xs j * v) / (n : ℚ) + c := sorry

theorem qcuts_shift (xs : List ℚ) (n : Nat) (method : String) (c : ℚ)
    (hl : 2 ≤ xs.length) (hn : 1 ≤ n) :
    qcuts (xs.map (· + c)) n method = (qcuts xs n method).map (· + c) := sorry

theorem permutation_repaired (data : List Rat) (n : Nat) (method : String)
    (hp : Pre data n method) (hv : ∀ x ∈ data, x.den ≠ 0)
    (perm : List Rat) (hperm : perm.Perm data) :
    benchmark_quantiles perm n method = benchmark_quantiles data n method := sorry

theorem shift_nonzero (data : List Rat) (n : Nat) (method : String) (c : Rat)
    (hp : Pre data n method) (hv : ∀ x ∈ data, x.den ≠ 0) (hc : c.den ≠ 0) :
    benchmark_quantiles (data.map (fun x => x + c)) n method =
      (benchmark_quantiles data n method).map (fun xs => xs.map (fun x => x + c)) := sorry

theorem add_zero_den (a c : Rat) (hc : c.den = 0) : a + c = 0 := sorry

theorem qnth_zeros (m i : Nat) : qnth (List.replicate m (0 : ℚ)) i = 0 := sorry

theorem qcuts_zeros (m n : Nat) (method : String) :
    qcuts (List.replicate m (0 : ℚ)) n method = List.replicate (n - 1) 0 := sorry

theorem qcuts_length (xs : List ℚ) (n : Nat) (method : String) :
    (qcuts xs n method).length = n - 1 := sorry

theorem shift_zero_den (data : List Rat) (n : Nat) (method : String) (c : Rat)
    (hp : Pre data n method) (hv : ∀ x ∈ data, x.den ≠ 0) (hc : c.den = 0) :
    benchmark_quantiles (data.map (fun x => x + c)) n method =
      (benchmark_quantiles data n method).map (fun xs => xs.map (fun x => x + c)) := sorry

theorem shift_repaired (data : List Rat) (n : Nat) (method : String) (c : Rat)
    (hp : Pre data n method) (hv : ∀ x ∈ data, x.den ≠ 0) :
    benchmark_quantiles (data.map (fun x => x + c)) n method =
      (benchmark_quantiles data n method).map (fun xs => xs.map (fun x => x + c)) := sorry

def q024 (data : List Rat) (n : Nat) (method : String) : Prop :=
  Pre data n method →
    (∀ x ∈ data, x.den ≠ 0) →
    ∀ perm, List.Perm perm data → benchmark_quantiles perm n method = benchmark_quantiles data n method

theorem q025 (data : List Rat) (n : Nat) (method : String) :
  q024 data n method := sorry

def q026 (data : List Rat) (n : Nat) (method : String) (c : Rat) : Prop :=
  Pre data n method →
    (∀ x ∈ data, x.den ≠ 0) →
    benchmark_quantiles (data.map (fun x => x + c)) n method =
      (benchmark_quantiles data n method).map (fun xs => xs.map (fun x => x + c))

theorem q027 (data : List Rat) (n : Nat) (method : String) (c : Rat) :
  q026 data n method c := sorry

def q028 (data : List Rat) (n : Nat) (method : String) : Prop :=
  (q022 data n method) ∧
  (q024 data n method) ∧
  (∀ c, q026 data n method c)

theorem q029 (data : List Rat) (n : Nat) (method : String) (hPre : Pre data n method) :
  q028 data n method := sorry

theorem q030 : benchmark_quantilesImp [1, 2, 3, 4] = Except.ok [rat 5 4, rat 5 2, rat 15 4] := sorry

theorem q031 : benchmark_quantilesImp [1, 2] 1 = Except.ok [] := sorry

theorem q032 : benchmark_quantilesImp [1, 3] 2 = Except.ok [2] := sorry

theorem q033 : benchmark_quantilesImp [1, 2, 3, 4] 4 "inclusive" = Except.ok [rat 7 4, rat 5 2, rat 13 4] := sorry

theorem q034 : ¬ (benchmark_quantilesImp [1, 2, 3, 4] = Except.ok [1, 2, 3]) := sorry

theorem q035 : benchmark_quantilesImp [3, 1, 2, 3] 4 "inclusive" = Except.ok [rat 7 4, rat 5 2, 3] := sorry

theorem q036 : benchmark_quantilesImp [] 4 "exclusive" = benchmark_quantiles [] 4 "exclusive" := sorry

theorem q037 (data : List Rat) (n : Nat) (method : String) :
  benchmark_quantiles data n method = benchmark_quantilesImp data n method := sorry
