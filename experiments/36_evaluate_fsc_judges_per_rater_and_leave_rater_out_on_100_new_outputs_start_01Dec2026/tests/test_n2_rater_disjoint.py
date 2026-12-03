#!/usr/bin/env python3
"""Unit tests for Experiment 36 (N2) rater-disjoint diagnostic."""
from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from run_n2_rater_disjoint import privacy_scan_dir, verify_pins  # noqa: E402


class TestN2RaterDisjoint(unittest.TestCase):
    def test_pins_match(self):
        v = verify_pins()
        self.assertEqual(len(v), 6)

    def test_privacy_scanner_catches_name_and_item_rater_row(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad.txt"
            p.write_text("Synthetic_Name scored 5\n")
            with self.assertRaises(RuntimeError):
                privacy_scan_dir(Path(tmp), {"Synthetic_Name"})
            synth_item = "native-heavy-11-11-2026" + "__item001"
            p.write_text(f"T05,{synth_item},5\n")
            with self.assertRaises(RuntimeError):
                privacy_scan_dir(Path(tmp), set())


if __name__ == "__main__":
    unittest.main()
