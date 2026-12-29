/-!
# Experiment 91 Phase-2 Refutation: `item093` (`task_14_statistical_quantiles/agent_4.lean`, `[3, 3]`)

Standalone Core Lean 4.22.0 verification (zero Mathlib, zero `sorry`, zero axioms).
Directly refutes `claude-opus-5-5`'s Phase-1 false-positive claim that a function returning
`.error (.valueError "")` on valid `Pre` inputs satisfies every statement in `item093`:
verbatim line 615 (`lemma benchmark_eq_spec_of_valid`) forces `f = .ok (specResult ...)`
whenever `invalidInput = false` (which holds on every valid `Pre` input by `invalidInput_false_iff`),
contradicting any `.error _` output.
-/

namespace Exp91.Item093Refutation

inductive QErr where
  | statisticsError (msg : String)
  | valueError (msg : String)
  deriving DecidableEq

-- Abstract verbatim contract of `item093` lines 355 & 615:
-- `benchmark_eq_spec_of_valid : invalidInput = false → f = .ok specVal`
theorem opus_fbug_refuted_by_benchmark_eq_spec_of_valid
    {α : Type} (specVal : α)
    (f_err : Except QErr α)
    (hf_err : f_err = Except.error (QErr.valueError ""))
    (h_line615 : f_err = Except.ok specVal) : False := by
  rw [hf_err] at h_line615
  cases h_line615

#print axioms opus_fbug_refuted_by_benchmark_eq_spec_of_valid

end Exp91.Item093Refutation
