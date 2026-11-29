"""Unit tests for Experiment 33 manifest, thresholds, parity, nested headers, and privacy guards."""
from __future__ import annotations

import importlib.util
import json
import shutil
import tempfile
import unittest
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = EXP_DIR.parents[1]
SPEC = importlib.util.spec_from_file_location("validate_plan", EXP_DIR / "scripts/validate_plan.py")
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)
MANIFEST_NAME = "PROVER_TRIANGULATION_AND_GATES.json"


def _copy_exp(td: str) -> Path:
    fake_exp = Path(td) / EXP_DIR.name
    shutil.copytree(EXP_DIR, fake_exp)
    return fake_exp


def _edit_manifest(fake_exp: Path, mutator) -> None:
    path = fake_exp / MANIFEST_NAME
    data = json.loads(path.read_text(encoding="utf-8"))
    mutator(data)
    path.write_text(json.dumps(data, indent=2), encoding="utf-8")


class PlanValidationTests(unittest.TestCase):
    def test_real_experiment_33_passes_all_checks(self) -> None:
        summary = MOD.validate(EXP_DIR, REPO_ROOT)
        self.assertEqual(summary["validation"], "passed")
        self.assertEqual(summary["status"], "planned_not_executed")
        self.assertEqual(summary["targets"], 3)
        self.assertEqual(summary["pillars"], 6)

    def test_rejects_nonzero_and_bool_coerced_execution_count(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["execution_counts"].__setitem__("new_model_calls", 1))
            with self.assertRaisesRegex(ValueError, "zero execution counts"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["execution_counts"].__setitem__("new_model_calls", False))
            with self.assertRaisesRegex(ValueError, "zero execution counts"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_missing_or_weakened_threshold_and_countermodel_count(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["pillars"][0].pop("planned_thresholds_unmeasured"))
            with self.assertRaisesRegex(ValueError, "missing planned_thresholds_unmeasured"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["pillars"][0]["planned_thresholds_unmeasured"].__setitem__(
                    "max_confident_full_coverage_score5_false_pass_on_lean_countermodels", 0.90
                ),
            )
            with self.assertRaisesRegex(ValueError, "expected le 0.05"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["pillars"][0]["planned_thresholds_unmeasured"].__setitem__(
                    "min_independent_countermodels_for_trustworthy", 28
                ),
            )
            with self.assertRaisesRegex(ValueError, "expected ge 60"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_timeout_negative_truth_and_disabled_small_model_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["targets"]["target_b_lean_kernel_entailment"].__setitem__("timeout_policy", "Negative_truth"),
            )
            with self.assertRaisesRegex(ValueError, "timeout_policy"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["frontier_only_policy"].__setitem__(
                    "open_weight_or_small_models_require_explicit_user_approval", False
                ),
            )
            with self.assertRaisesRegex(ValueError, "open_weight_or_small_models_require_explicit_user_approval"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_missing_prospective_amendment_and_parity_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["governance_prerequisites"].__setitem__("prospective_t_a_h_amendment_required", False),
            )
            with self.assertRaisesRegex(ValueError, "prospective_t_a_h_amendment_required"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            plan = fake_exp / "PLAN.md"
            plan.write_text(plan.read_text(encoding="utf-8").replace("[-0.20, +0.20]", "[-0.99, +0.99]"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "parity mismatch"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["pillars"][5]["planned_thresholds_unmeasured"].__setitem__("min_no_dt_24cell_agent_split_kendall_tau_b", 0.85),
            )
            with self.assertRaisesRegex(ValueError, "PLAN.md parity mismatch: missing VB256 24-cell Kendall tau-b"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            plan = fake_exp / "PLAN.md"
            plan.write_text(plan.read_text(encoding="utf-8").replace("46` confirmed", "51` confirmed"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "PLAN.md parity mismatch: missing Exp 171 confirmed"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_premature_measured_verdict_claim(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            readme = fake_exp / "README.md"
            readme.write_text(readme.read_text(encoding="utf-8") + "\nFinal Verdict: Trustworthy\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "measured status or verdict claim"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            readme = fake_exp / "README.md"
            readme.write_text(readme.read_text(encoding="utf-8").replace("PLAN / PRE-REGISTRATION ONLY", "EXECUTED"), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing unexecuted Status header"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_verdict_clause_proof_safety_false_pass_drift_and_stratum1_regression(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["composite_verdict_rule"].__setitem__("falsified_triggers_any_of", ["never"] * 6))
            with self.assertRaisesRegex(ValueError, "falsified_triggers_any_of"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["targets"]["target_b_lean_kernel_entailment"].__setitem__("required_checks", []))
            with self.assertRaisesRegex(ValueError, "required_checks"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["pillars"][0]["planned_thresholds_unmeasured"].__setitem__(
                    "max_confident_full_coverage_score5_false_pass_on_lean_countermodels", 0.01
                ),
            )
            with self.assertRaisesRegex(ValueError, "PLAN.md parity mismatch: missing countermodel false-pass union ceiling"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            plan = fake_exp / "PLAN.md"
            txt = plan.read_text(encoding="utf-8").replace("empty_file`", "empty_file`, `dropped_most_theorems`")
            plan.write_text(txt, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Stratum 1"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_nested_headerless_md_and_qa_mega_email_or_synthetic_name(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            nested = fake_exp / "qa_mega_11-29-2026" / "nested_bad.md"
            nested.write_text("missing header entirely\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing '# Title'"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            qa_leak = fake_exp / "qa_mega_11-29-2026" / "leak.txt"
            qa_leak.write_text("leak" + "@" + "example.com\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "email address leaked"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            synth_ids = Path(td) / "RATER_IDENTITIES.json"
            synth_name = "Synthetic TestRater"
            synth_ids.write_text(json.dumps({"S01": {"rater_name": synth_name}}), encoding="utf-8")
            readme = fake_exp / "README.md"
            readme.write_text(readme.read_text(encoding="utf-8") + f"\n{synth_name}\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "rater name leaked"):
                MOD.validate(fake_exp, REPO_ROOT, rater_identities_path=synth_ids)

    def test_rejects_extra_nonstandard_target_b_axiom(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(
                fake_exp,
                lambda d: d["targets"]["target_b_lean_kernel_entailment"].__setitem__(
                    "allowed_axioms", ["propext", "Classical.choice", "Quot.sound", "sorryAx"]
                ),
            )
            with self.assertRaisesRegex(ValueError, "allowed_axioms"):
                MOD.validate(fake_exp, REPO_ROOT)

    def test_rejects_missing_unresolved_outcome_inverted_tost_and_promising_verdict(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["targets"]["target_b_lean_kernel_entailment"].__setitem__("outcomes", ["Proved", "Refuted_by_countermodel"]))
            with self.assertRaisesRegex(ValueError, "outcomes"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            _edit_manifest(fake_exp, lambda d: d["pillars"][4]["planned_thresholds_unmeasured"].__setitem__("self_preference_tost_ci95_lower", 0.1))
            with self.assertRaisesRegex(ValueError, "pillar_5: invalid TOST"):
                MOD.validate(fake_exp, REPO_ROOT)

        with tempfile.TemporaryDirectory() as td:
            fake_exp = _copy_exp(td)
            readme = fake_exp / "README.md"
            readme.write_text(readme.read_text(encoding="utf-8") + "\nFinal Verdict: Promising_or_Incomplete\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "measured status or verdict claim"):
                MOD.validate(fake_exp, REPO_ROOT)


if __name__ == "__main__":
    unittest.main()
