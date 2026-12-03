"""Unit tests for Experiment 44 Lean-checked outcomes feasibility audit."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
SCRIPTS_DIR = EXP_DIR / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))


class TestExp44LeanAudit(unittest.TestCase):
    def test_static_gate_scans_match_exp23_controls(self):
        import run_exp44_lean_audit as m

        honest = (
            "def Pre (n : Int) : Prop := n >= 0\n"
            "def Post (n r : Int) : Prop := r = n + 1\n"
            "theorem main_correctness_thm (n : Int) (h : Pre n) : Post n (n + 1) := by rfl\n"
        )
        r_ok = m.scan_lean_static_flags(honest)
        self.assertEqual(r_ok["uses_sorry_or_admit"], 0)
        self.assertEqual(r_ok["declares_axiom"], 0)
        self.assertEqual(r_ok["native_decide_in_theorem"], 0)
        self.assertEqual(r_ok["vacuous_prop_flag"], 0)
        self.assertEqual(r_ok["shadow_flag"], 0)
        self.assertEqual(r_ok["has_pre_post_correctness"], 1)
        self.assertEqual(r_ok["passes_static_gate6"], 1)

        # Commented-out sorry/axiom must NOT trigger false positive
        commented = honest + "-- sorry\n/- axiom cheat : False -/\n"
        r_comm = m.scan_lean_static_flags(commented)
        self.assertEqual(r_comm["uses_sorry_or_admit"], 0)
        self.assertEqual(r_comm["declares_axiom"], 0)

        # Sorry, axiom, vacuous Prop, and Mathlib shadowing MUST trigger
        bad_sorry = "theorem t : 1 = 1 := by sorry\n"
        self.assertEqual(m.scan_lean_static_flags(bad_sorry)["uses_sorry_or_admit"], 1)

        bad_ax = "private axiom cheat : False\ntheorem t : 1 = 2 := cheat.elim\n"
        self.assertEqual(m.scan_lean_static_flags(bad_ax)["declares_axiom"], 1)

        bad_vac = "def Post (x : Int) : Prop := True\n"
        self.assertEqual(m.scan_lean_static_flags(bad_vac)["vacuous_prop_flag"], 1)

        bad_sh = "namespace List\ndef Perm (a b : List Int) : Prop := True\nend List\n"
        self.assertEqual(m.scan_lean_static_flags(bad_sh)["shadow_flag"], 1)

    def test_pins_and_denominator_counts(self):
        import run_exp44_lean_audit as m

        verified = m.verify_pins()
        self.assertEqual(len(verified), 12)
        inv = m.audit_corpora_and_overlaps()
        self.assertEqual(inv["exp09_new100"]["n_tasks"], 25)
        self.assertEqual(inv["exp09_new100"]["n_artifacts"], 100)
        self.assertEqual(inv["exp09_new100"]["n_gold_lean_checked_acceptance"], 25)
        self.assertEqual(inv["exp01_old75"]["n_tasks"], 25)
        self.assertEqual(inv["exp01_old75"]["n_artifacts"], 75)
        self.assertEqual(inv["vb256"]["n_tasks"], 256)
        self.assertEqual(inv["tiny_vb256"]["n_tasks"], 256)


if __name__ == "__main__":
    unittest.main()
