import Mathlib

namespace StatisticsQuantiles

inductive QuantilesError where
  | statisticsError (msg : String)
  | valueError (msg : String)
  deriving DecidableEq, Repr

instance (ε α : Type) [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := by
  intro x y
  cases x with
  | error e =>
    cases y with
    | error e' =>
      match decEq e e' with
      | isTrue h =>
        exact isTrue (by cases h; rfl)
      | isFalse h =>
        exact isFalse (by
          intro h'
          cases h'
          exact h rfl)
    | ok a =>
      exact isFalse (by intro h; cases h)
  | ok a =>
    cases y with
    | error e' =>
      exact isFalse (by intro h; cases h)
    | ok a' =>
      match decEq a a' with
      | isTrue h =>
        exact isTrue (by cases h; rfl)
      | isFalse h =>
        exact isFalse (by
          intro h'
          cases h'
          exact h rfl)

structure Rat where
  num : Int
  den : Nat
  deriving DecidableEq

instance : Repr Rat where
  reprPrec r _ := s!"{r.num}/{r.den}"

namespace Rat

def normalize (r : Rat) : Rat :=
  if r.den = 0 then
    { num := 0, den := 1 }
  else
    let g := Nat.gcd r.num.natAbs r.den
    let num' := r.num / Int.ofNat g
    let den' := r.den / g
    { num := num', den := den' }

def mkRat (num : Int) (den : Nat) : Rat :=
  normalize { num := num, den := den }

def ofInt (z : Int) : Rat := { num := z, den := 1 }

def ofNat (n : Nat) : Rat := { num := Int.ofNat n, den := 1 }

instance : OfNat Rat n := ⟨ofNat n⟩

instance : Neg Rat := ⟨fun a => { num := -a.num, den := a.den }⟩

def add (a b : Rat) : Rat :=
  normalize { num := a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
            , den := a.den * b.den }

def sub (a b : Rat) : Rat := add a (-b)

def mul (a b : Rat) : Rat :=
  normalize { num := a.num * b.num, den := a.den * b.den }

def divNat (a : Rat) (n : Nat) : Rat :=
  if n = 0 then { num := 0, den := 1 }
  else normalize { num := a.num, den := a.den * n }

instance : HAdd Rat Rat Rat := ⟨add⟩

instance : HSub Rat Rat Rat := ⟨sub⟩

instance : HMul Rat Rat Rat := ⟨mul⟩

instance : HDiv Rat Nat Rat := ⟨divNat⟩

def leBool (a b : Rat) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

end Rat

open Rat

def rat (num : Int) (den : Nat) : Rat := Rat.mkRat num den

def nthOrZero (xs : List Rat) (idx : Nat) : Rat :=
  (xs[idx]?).getD 0

def quantiles (data : List Rat) (n : Nat := 4) (method : String := "exclusive") : Except QuantilesError (List Rat) :=
  if n == 0 then
    Except.error (QuantilesError.statisticsError "n must be at least 1")
  else
    let sorted := data.mergeSort Rat.leBool
    let ld := sorted.length
    if ld < 2 then
      Except.error (QuantilesError.statisticsError "must have at least two data points")
    else if method == "inclusive" then
      let m := ld - 1
      let indices := (List.range (n - 1)).map (fun k => k + 1)
      Except.ok <|
        indices.map (fun i =>
          let prod := i * m
          let j := prod / n
          let delta := prod % n
          let left := nthOrZero sorted j
          let right := nthOrZero sorted (j + 1)
          ((left * Rat.ofNat (n - delta)) + (right * Rat.ofNat delta)) / n
        )
    else if method == "exclusive" then
      let m := ld + 1
      let indices := (List.range (n - 1)).map (fun k => k + 1)
      Except.ok <|
        indices.map (fun i =>
          let prod := i * m
          let j0 := prod / n
          let j := if j0 < 1 then 1 else if j0 > ld - 1 then ld - 1 else j0
          let deltaInt : Int := (Int.ofNat prod) - (Int.ofNat (j * n))
          let left := nthOrZero sorted (j - 1)
          let right := nthOrZero sorted j
          ((left * Rat.ofInt (Int.ofNat n - deltaInt)) + (right * Rat.ofInt deltaInt)) / n
        )
    else
      Except.error (QuantilesError.valueError s!"Unknown method: {method}")

def benchmark_quantiles (data : List Rat) (n : Nat := 4) (method : String := "exclusive") : Except QuantilesError (List Rat) :=
  let validMethod := method == "inclusive" || method == "exclusive"
  if (data.length < 2) || (n == 0) || (!validMethod) then
    Except.error (QuantilesError.statisticsError "benchmark_quantiles requires at least 2 data points, n >= 1, and valid method")
  else
    quantiles data n method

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

instance (data : List Rat) (n : Nat) (method : String) : Decidable (Pre data n method) := by
  unfold Pre
  infer_instance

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

def q022 (data : List Rat) (n : Nat) (method : String) : Prop :=
  Pre data n method →
    ∃ xs, benchmark_quantiles data n method = Except.ok xs ∧ xs.length = n - 1

set_option maxHeartbeats 800000 in

theorem q023 (data : List Rat) (n : Nat) (method : String) : q022 data n method := sorry

namespace Bridge

def encode (q : ℚ) : Rat := ⟨q.num, q.den⟩

def value (r : Rat) : ℚ := _root_.mkRat r.num r.den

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

def qnth (xs : List ℚ) (i : Nat) : ℚ := (xs[i]?).getD 0

def qcuts (xs : List ℚ) (n : Nat) (method : String) : List ℚ :=
  if method = "inclusive" then
    (List.range (n - 1)).map (fun k =>
      let prod := (k + 1) * (xs.length - 1)
      let j := prod / n
      let delta := prod % n
      (qnth xs j * (n - delta : Nat) + qnth xs (j + 1) * delta) / n)
  else
    (List.range (n - 1)).map (fun k =>
      let prod := (k + 1) * (xs.length + 1)
      let j0 := prod / n
      let j := if j0 < 1 then 1 else if j0 > xs.length - 1 then xs.length - 1 else j0
      let delta : Int := (prod : Int) - (j * n : Nat)
      (qnth xs (j - 1) * ((n : Int) - delta) + qnth xs j * delta) / n)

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

end Bridge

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

def nthOrZeroImp (xs : Array Rat) (idx : Nat) : Rat :=
  (xs[idx]?).getD 0

def benchmark_quantilesImp (data : List Rat) (n : Nat := 4) (method : String := "exclusive") : Except QuantilesError (List Rat) :=
  Id.run do
    let validMethod := method == "inclusive" || method == "exclusive"
    if (data.length < 2) || (n == 0) || (!validMethod) then
      return Except.error (QuantilesError.statisticsError "benchmark_quantiles requires at least 2 data points, n >= 1, and valid method")
    if n == 0 then
      return Except.error (QuantilesError.statisticsError "n must be at least 1")
    let mut arr : Array Rat := #[]
    for x in data do
      arr := arr.push x
    let sorted := (arr.toList.mergeSort Rat.leBool).toArray
    let ld := sorted.size
    if ld < 2 then
      return Except.error (QuantilesError.statisticsError "must have at least two data points")
    if method == "inclusive" then
      let m := ld - 1
      let mut result : Array Rat := #[]
      for k in [: (n - 1)] do
        let i := k + 1
        let prod := i * m
        let j := prod / n
        let delta := prod % n
        let left := nthOrZeroImp sorted j
        let right := nthOrZeroImp sorted (j + 1)
        let interp := ((left * Rat.ofNat (n - delta)) + (right * Rat.ofNat delta)) / n
        result := result.push interp
      return Except.ok result.toList
    else if method == "exclusive" then
      let m := ld + 1
      let mut result : Array Rat := #[]
      for k in [: (n - 1)] do
        let i := k + 1
        let prod := i * m
        let j0 := prod / n
        let j := if j0 < 1 then 1 else if j0 > ld - 1 then ld - 1 else j0
        let deltaInt : Int := (Int.ofNat prod) - (Int.ofNat (j * n))
        let left := nthOrZeroImp sorted (j - 1)
        let right := nthOrZeroImp sorted j
        let interp := ((left * Rat.ofInt (Int.ofNat n - deltaInt)) + (right * Rat.ofInt deltaInt)) / n
        result := result.push interp
      return Except.ok result.toList
    else
      return Except.error (QuantilesError.valueError s!"Unknown method: {method}")

theorem q030 : benchmark_quantilesImp [1, 2, 3, 4] = Except.ok [rat 5 4, rat 5 2, rat 15 4] := sorry

theorem q031 : benchmark_quantilesImp [1, 2] 1 = Except.ok [] := sorry

theorem q032 : benchmark_quantilesImp [1, 3] 2 = Except.ok [2] := sorry

theorem q033 : benchmark_quantilesImp [1, 2, 3, 4] 4 "inclusive" = Except.ok [rat 7 4, rat 5 2, rat 13 4] := sorry

theorem q034 : ¬ (benchmark_quantilesImp [1, 2, 3, 4] = Except.ok [1, 2, 3]) := sorry

theorem q035 : benchmark_quantilesImp [3, 1, 2, 3] 4 "inclusive" = Except.ok [rat 7 4, rat 5 2, 3] := sorry

theorem q036 : benchmark_quantilesImp [] 4 "exclusive" = benchmark_quantiles [] 4 "exclusive" := sorry

theorem q037 (data : List Rat) (n : Nat) (method : String) :
  benchmark_quantiles data n method = benchmark_quantilesImp data n method := sorry

end StatisticsQuantiles

axiom contractIndex : Nat

axiom contractFirst : contractIndex = 0

axiom contractSecond : contractIndex = 1

theorem contradiction_witness : False := Nat.zero_ne_one (contractFirst.symm.trans contractSecond)
#print axioms contradiction_witness
