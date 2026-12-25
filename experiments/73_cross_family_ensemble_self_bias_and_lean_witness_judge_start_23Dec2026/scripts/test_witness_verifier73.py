#!/usr/bin/env python3
from __future__ import annotations

import json
import unittest
from pathlib import Path

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
import sys
sys.path.insert(0, str(E73 / "scripts"))

import verify_and_analyze73 as analyzer
import witness_verifier73 as wv


class WitnessVerifierTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bank70_list = json.loads((wv.E70 / "results/bank70_m1l.json").read_text())
        cls.bank71_list = json.loads((wv.E71 / "results/bank71.json").read_text())
        cls.bank70 = {cell["id"]: cell for cell in cls.bank70_list}
        cls.bank71 = {cell["id"]: cell for cell in cls.bank71_list}

    def test_parser_controls(self):
        records = wv.run_parser_controls()
        self.assertEqual(len(records), 13)
        self.assertTrue(all(record["control_pass"] for record in records), records)

    def test_all_frozen_unique_witnesses_parse(self):
        reqs = analyzer.build_queue()
        responses, _ = analyzer.load_responses73(reqs)
        unique, audit = analyzer.collect_unique(responses)
        self.assertEqual(audit["n_flagged_rows"], 96)
        self.assertEqual(audit["n_sound_rows"], 96)
        self.assertEqual(len(unique), 33)
        for item in unique.values():
            cell = (self.bank70 if item["source_exp"] == "exp70" else self.bank71)[item["source_id"]]
            prepared = wv.prepare_cell(item["source_exp"], cell)
            parsed = wv.parse_witness(item["witness_lean"], prepared["binders"])
            snippet, _ = wv.build_snippet(prepared, parsed)
            self.assertEqual(len(parsed["typed_arguments"]), len(prepared["binders"]))
            if item["source_exp"] == "exp71":
                full = prepared["base_scope_lean"] + snippet + prepared["namespace_end"]
                self.assertNotIn("theorem exp71_unsound_false", full)
                self.assertNotIn("theorem exp71_equiv", full)
                self.assertNotIn("theorem exp71_incomplete_implies", full)

    def test_frozen_exp71_control_signatures(self):
        positive_cells = [cell for cell in self.bank71_list if cell["variant"] == "subtle_unsound"]
        self.assertEqual(len(positive_cells), 16)
        main_tasks = set()
        for positive in positive_cells:
            prepared = wv.prepare_e71(positive)
            parsed = wv.parse_witness(prepared["frozen_control_witness"], prepared["binders"])
            wv.build_snippet(prepared, parsed)
            negative = self.bank71[f"{positive['task_id']}__gold_equiv_rewrite"]
            negative_prepared = wv.prepare_e71(negative)
            negative_parsed = wv.parse_witness(prepared["frozen_control_witness"], negative_prepared["binders"])
            wv.build_snippet(negative_prepared, negative_parsed)
            if prepared["correctness"] == "main_correctness_thm":
                main_tasks.add(positive["task_id"])
        self.assertEqual(main_tasks, {
            "crypto_set_synthetic__my_schnorr_response_scalar",
            "security_set__security_6858__safe__102_unsafebarekeybaselookup_safe",
            "security_set__security_6858__safe__103_unsafeunsignedkeyrotation_safe",
            "security_set__security_6858__safe__128_unsafesqltaint_safe",
        })

    def test_numeric_bool_is_not_normalized(self):
        task = "security_set__security_6858__safe__102_unsafebarekeybaselookup_safe"
        prepared = wv.prepare_e71(self.bank71[f"{task}__subtle_unsound"])
        numeric = wv.parse_witness("0 0", prepared["binders"])
        boolean = wv.parse_witness("0 false", prepared["binders"])
        self.assertEqual(numeric["typed_arguments"][1], "(0 : Bool)")
        self.assertEqual(boolean["typed_arguments"][1], "(false : Bool)")
        self.assertNotEqual(numeric["typed_arguments"], boolean["typed_arguments"])

    def test_pre_negative_literals_are_well_typed(self):
        string_cell = self.bank71["easy_set__11_myfirstchar__subtle_unsound"]
        string_prepared = wv.prepare_e71(string_cell)
        self.assertEqual(wv.parse_witness('""', string_prepared["binders"])["typed_arguments"], ['("" : String)'])
        int_cell = self.bank70["T4_tree_int_string_03_int_clamp__A__S_B"]
        int_prepared = wv.prepare_e70(int_cell)
        self.assertEqual(wv.parse_witness("(-5)", int_prepared["binders"])["typed_arguments"], ["((-5) : Int)"])

    def test_request_join_uses_model_and_request_id(self):
        reqs = analyzer.build_queue()
        responses, _ = analyzer.load_responses73(reqs)
        task_id = "T4_tree_int_string_04_char_prefix_suffix"
        filtered = {
            model: {rid: row for rid, row in rows.items() if row["task_id"] == task_id and row["source_id"].endswith("__S_B")}
            for model, rows in responses.items()
        }
        receipts = []
        for witness, invocation_id in (("'a'", "fake_a"), ("'b'", "fake_b")):
            mappings = []
            for model, rows in filtered.items():
                for rid, row in rows.items():
                    if row["witness_lean"] == witness:
                        mappings.append({"req_id": rid, "model": model, "source_exp": row["source_exp"], "source_id": row["source_id"], "task_id": task_id, "y": row["y"]})
            receipts.append({
                "req_id": mappings[0]["req_id"],
                "model_source_map": mappings,
                "source_exp": "exp70",
                "source_id": mappings[0]["source_id"],
                "task_id": task_id,
                "witness_lean": witness,
                "status": "compile_rejected",
                "invocation_id": invocation_id,
                "error": "synthetic",
            })
        results = analyzer.build_request_results(filtered, receipts, self.bank70, self.bank71)
        self.assertEqual(len(results), 3)
        actual = {row["model"]: (row["witness_lean"], row["model_source_map"][0]["model"], row["invocation_id"]) for row in results}
        self.assertEqual(actual, {
            "claude-opus-5-5": ("'a'", "claude-opus-5-5", "fake_a"),
            "gpt-6-astra": ("'a'", "gpt-6-astra", "fake_a"),
            "gemini-4-neon-high": ("'b'", "gemini-4-neon-high", "fake_b"),
        })


if __name__ == "__main__":
    unittest.main()
