#!/usr/bin/env python3
"""Compare the literal Neon table to both extracted Lean implementations on Nat.

Run beside check_fibonacci.py. Its original inputs and checker are reused.
Pass --emit FILE to save the exact generated Lean module for inspection.
The original benchmark file remains untouched.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True

# Inclusive, one-based lines in the original candidate. We keep all the
# definitions needed by both programs, their equivalence proof, the trial
# division proof and the loop invariant. No evaluation commands or tests.
RANGES = ((30, 87), (116, 224), (233, 317), (385, 394), (472, 508), (528, 612))
SOURCE_HASH = "fda66e93bf9a98b188a868c7dd928fdcc9f3f4e8486fe47b8a87624040057694"
TABLE_HASH = "4f435c5a438d0a8f9c485d18b67706af50332b5f19dbe1c463452548172e844a"
GENERATOR_HASH = "961bee7d096972c02246e121d1fcdc8a42ed6836ada7fe45f72ef0ae792ae97e"
GENERATED = "FibonacciEquivalence.lean"
NS = "humaneval_39_prime_fib."
CHECK = [NS + name for name in (
    "isPrime_iff", "primeFib_eq_nth", "primeFib_zero_thm", "equivalence_thm",
    "candidate_after_ten", "neon_after_ten", "neon_eq_candidate", "neon_eq_imperative",
)]
OLD = """      simp only [hbool, Bool.cond_false]
      have hne : remaining ≠ 0 := by omega
      simp only [hne, ite_false]"""
NEW = """      have hne : remaining ≠ 0 := by omega
      simp [hbool, hne]"""
EXTENSION = r"""/-!
When too few hits remain, the loop returns its exhaustion value zero.
The invariant compares the total count at the stopping index with the count
already seen plus the number of hits still requested.
-/
private theorem loop_exhausted (fuel i remaining : Nat)
    (h : Nat.count IsPrimeFib (i + 2 + fuel) <
         Nat.count IsPrimeFib (i + 2) + remaining) :
    primeFibLoop (Nat.fib i) (Nat.fib (i + 1)) remaining fuel = 0 := by
  induction fuel generalizing i remaining with
  | zero => rfl
  | succ fuel ih =>
    have hitCount := Nat.count_succ IsPrimeFib (i + 2)
    have mono := Nat.count_monotone IsPrimeFib
      (show i + 2 + 1 ≤ i + 2 + (fuel + 1) by omega)
    have hend : i + 1 + 2 + fuel = i + 2 + (fuel + 1) := by omega
    have hnext : i + 1 + 2 = i + 2 + 1 := by omega
    rw [primeFibLoop]
    simp only [← Nat.fib_add_two]
    by_cases hp : IsPrimeFib (i + 2)
    · rw [if_pos hp] at hitCount
      have hb : isPrime (Nat.fib (i + 2)) = true := (isPrime_iff _).mpr hp
      have hn : remaining - 1 ≠ 0 := by omega
      simp [hb, hn]
      apply ih (i + 1) (remaining - 1)
      rw [hend, hnext]
      omega
    · rw [if_neg hp] at hitCount
      have hb : ¬ isPrime (Nat.fib (i + 2)) = true :=
        fun hx => hp ((isPrime_iff _).mp hx)
      have hn : remaining ≠ 0 := by omega
      simp [hb, hn]
      apply ih (i + 1) remaining
      rw [hend, hnext]
      omega

theorem candidate_after_ten (n : Nat) (hn : 10 < n) : primeFib n = 0 := by
  have excluded : ¬ Pre n := by
    intro h
    exact Nat.not_lt_of_ge ((TableAudit.exact_domain n).mp h).2 hn
  have hcount : Nat.count IsPrimeFib (searchFuel + 2) < n :=
    Nat.lt_of_not_ge (fun h => excluded ⟨by omega, h⟩)
  have hstop : Nat.count IsPrimeFib (0 + 2 + searchFuel) <
      Nat.count IsPrimeFib (0 + 2) + n := by
    rw [count_two_eq_zero, Nat.zero_add, Nat.add_comm 2 searchFuel]
    simpa only [Nat.zero_add] using hcount
  exact loop_exhausted searchFuel 0 n hstop

theorem neon_after_ten (n : Nat) (hn : 10 < n) : TableAudit.Neon.primeFib n = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 11 ≤ n by omega)
  rw [hm, Nat.add_comm]
  rfl

theorem neon_eq_candidate (n : Nat) : TableAudit.Neon.primeFib n = primeFib n := by
  by_cases hzero : n = 0
  · subst n
    exact primeFib_zero_thm.symm
  by_cases hlarge : 10 < n
  · exact (neon_after_ten n hlarge).trans (candidate_after_ten n hlarge).symm
  have hpre : TableAudit.Pre n := (TableAudit.exact_domain n).mpr ⟨by omega, by omega⟩
  have htable : TableAudit.Neon.primeFib n =
      Nat.fib (Nat.nth IsPrimeFib (n - 1)) :=
    (TableAudit.neon_all_clauses n hpre).2.2.1
  exact htable.trans (primeFib_eq_nth hpre).symm

theorem neon_eq_imperative (n : Nat) : TableAudit.Neon.primeFib n = primeFibImp n :=
  (neon_eq_candidate n).trans (equivalence_thm n)

end humaneval_39_prime_fib
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def assemble(candidate, table):
    """Keep the table module as an intact substring and repair one proof block."""
    require(sha(candidate) == SOURCE_HASH, "Candidate changed")
    require(sha(table) == TABLE_HASH, "Table proof changed")
    lines = candidate.decode().splitlines()
    require("\n".join(lines[293:296]) == OLD, "Expected original proof at lines 294–296")
    parts = ["\n".join(lines[lo - 1:hi]) for lo, hi in RANGES]
    excerpt = "\n\n".join(parts)
    require(excerpt.count(OLD) == 1, "Unexpected proof repair count")
    repaired = excerpt.replace(OLD, NEW)
    require(repaired.replace(NEW, OLD) == excerpt, "Only the specified tactics may change")
    definitions = re.findall(r"(?m)^(?:private )?(?:def|abbrev|structure) (\w+)", repaired)
    require(definitions == [
        "noDivisorFrom", "isPrime", "IsPrimeFib", "searchFuel", "primeFibLoop", "primeFib",
        "Pre", "isPrime_correct_prop", "LoopState", "impStep", "runSteps", "primeFibImp",
        "startState", "foundState",
    ], "Unexpected definition list")
    module = ("import Mathlib.Tactic.Linarith\n" + table.decode() + "\n" +
              repaired + "\n\n" + EXTENSION)
    require(not re.search(r"\bnative_decide\b|#eval|\baxiom\b|\bsorry\b", module),
            "Unexpected evaluation or proof escape")
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experiment", type=Path, default=HERE)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--packet", type=Path)
    parser.add_argument("--checker", type=Path)
    parser.add_argument("--output", type=Path, default=HERE)
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    experiment = args.experiment.resolve()
    # Reuse the original source checks and isolated Lean launcher. It is
    # imported only after pinning its exact bytes.
    checker_source = experiment / "check_fibonacci.py"
    require(sha(checker_source.read_bytes()) == GENERATOR_HASH, "Companion checker changed")
    sys.path.insert(0, str(experiment))
    import check_fibonacci as base
    require(Path(base.__file__).resolve() == checker_source, "Unexpected checker path")
    root = args.root or next(p for p in experiment.parents if (p / base.CANDIDATE).is_file())
    table = (experiment / "FibonacciTables.lean").read_bytes()
    base.check_sources(root, table.decode())
    module = assemble((root / base.CANDIDATE).read_bytes(), table)
    if args.emit:
        with args.emit.open("x") as out:
            out.write(module)
    args.output.mkdir(parents=True, exist_ok=True)
    # The companion launcher runs in this process only. Give it the generated
    # file's name and the extra declarations. Use a separate output directory
    # so this check cannot replace the earlier receipts.
    base.PROOF = GENERATED
    base.CLAIMS = base.CLAIMS + CHECK
    with tempfile.TemporaryDirectory(dir=args.output) as tmp:
        stage = Path(tmp)
        try:
            revision = base.run_checker(args.packet or root / base.PACKET,
                                        args.checker or base.CHECKER, stage, module)
        finally:
            log = stage / "fibonacci_checker.json"
            if log.exists():
                log.replace(args.output / "fibonacci_equivalence_checker.json")
    record = {
        "item": base.ITEM,
        "scope": "Equality of the translated table and both extracted implementations "
                 "on all natural numbers. No Python runtime or complete file claim.",
        "candidate_source_lines_inclusive": RANGES,
        "derived_proof_repair": {
            "lines": [294, 296], "before": OLD, "after": NEW,
            "reason": "The second simplification at line 296 made no progress. "
                      "Simplify the Boolean branch and positive remainder together.",
        },
        "inputs_sha256": {**base.HASHES, "check_fibonacci.py": GENERATOR_HASH},
        "generated_module_sha256": sha(module.encode()),
        "toolchain": base.PIN,
        "mathlib_revision_in_manifest": revision,
        "proofs_passed": base.CLAIMS,
        "results": [
            "At zero the two programs and the translated table return one.",
            "On inputs 1 through 10 the formulas for the nth prime Fibonacci value coincide.",
            "On every input above 10 the search exhausts its fuel and all three return zero.",
        ],
    }
    (args.output / "fibonacci_equivalence.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{base.ITEM}: {len(base.CLAIMS)} declarations passed")


if __name__ == "__main__":
    main()
