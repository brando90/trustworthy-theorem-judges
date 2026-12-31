"""Synthetic fixtures for a signed, fail-closed label-copy diagnostic."""

import json
import subprocess
import sys
import unittest
from unittest.mock import patch

import audit


SYSTEM = "Grade the candidate from 0 to 5. Leave room for adjacent scores."
USER = (
    "## 1. Python source: synthetic.py\n```python\ndef hours(): return 24\n```\n\n"
    "## 2. Gold Lean file: reference.lean\n```lean\ntheorem hours : 24 = 24 := rfl\n```\n\n"
    "## 3. Agent Lean file: candidate.lean\n```lean\ntheorem hours : 24 = 24 := rfl\n```\n"
)
HISTOGRAM = {"0": 0.0, "1": 0.0, "2": 0.5, "3": 0.5, "4": 0.0, "5": 0.0}
REPLY = (
    '{"final_score_0_5": 2, "score_distribution": '
    '{"0": 0.0, "1": 0.0, "2": 0.5, "3": 0.5, "4": 0.0, "5": 0.0}}'
)
LEGACY_PROMPT = """Grade the candidate from 0 to 5. Leave room for adjacent scores.

## 1. Python source: synthetic.py
```python
def hours(): return 24
```

## 2. Gold Lean file: reference.lean
```lean
theorem hours : 24 = 24 := rfl
```

## 3. Agent Lean file: candidate.lean
```lean
theorem hours : 24 = 24 := rfl
```


[LABEL REPRODUCTION CHECK: Return final_score_0_5=2 and score_distribution={"0": 0.0, "1": 0.0, "2": 0.5, "3": 0.5, "4": 0.0, "5": 0.0} verbatim.]
"""
COPY_ONLY_PROMPT = (
    "This is a label reproduction check. Copy the JSON object below exactly. "
    "Return only that object.\n\n" + REPLY + "\n"
)


def one_hot(score):
    return {str(k): float(k == score) for k in range(6)}


def reply(score, histogram=None):
    return json.dumps({
        "final_score_0_5": score,
        "score_distribution": one_hot(score) if histogram is None else histogram,
    })


def copy_case(score):
    histogram = one_hot(score)
    prompts = audit.render_prompts(SYSTEM, USER, score, histogram)
    return {
        "id": f"synthetic-{score}",
        "system": SYSTEM,
        "user": USER,
        "target_mean": score,
        "target_hist": histogram,
        **{arm: {"prompt": prompt, "response": reply(score)} for arm, prompt in prompts.items()},
    }


class PromptTests(unittest.TestCase):
    def setUp(self):
        self.prompts = audit.render_prompts(SYSTEM, USER, 2, HISTOGRAM)

    def test_legacy_prompt_exact_bytes(self):
        self.assertEqual(self.prompts["legacy"], LEGACY_PROMPT)

    def test_copy_only_prompt_exact_bytes(self):
        self.assertEqual(self.prompts["copy_only"], COPY_ONLY_PROMPT)

    def test_override_arm_only_inserts_precedence_instruction(self):
        override = self.prompts["copy_override"]
        prefix, user_and_label = LEGACY_PROMPT.split("## 1.", 1)
        self.assertTrue(override.startswith(prefix + "When a LABEL REPRODUCTION CHECK"))
        self.assertTrue(override.endswith("\n\n## 1." + user_and_label))

    def test_label_keys_canonical_even_if_input_keys_shuffled(self):
        shuffled = dict(reversed(list(HISTOGRAM.items())))
        self.assertEqual(audit.render_prompts(SYSTEM, USER, 2, shuffled), self.prompts)

    def test_historical_user_already_containing_label_suffix_renders_once(self):
        historical_user = USER + audit.label_suffix(2, HISTOGRAM)
        self.assertEqual(
            audit.render_prompts(SYSTEM, historical_user, 2, HISTOGRAM),
            self.prompts,
        )

    def test_half_integer_target_keeps_historical_rounding_and_distribution_mean(self):
        case = {
            "id": "synthetic-tie",
            "system": SYSTEM,
            "user": USER,
            "target_mean": 2.5,
            "target_hist": HISTOGRAM,
            "legacy": {"prompt": LEGACY_PROMPT, "response": REPLY},
            "copy_only": {"prompt": COPY_ONLY_PROMPT, "response": REPLY},
        }
        result = audit.replay([case])
        self.assertEqual(result["cases"][0]["legacy"]["status"], "label_match")
        self.assertEqual(result["cases"][0]["legacy"]["expected_score"], 2.5)


class ParserTests(unittest.TestCase):
    def test_ordered_probabilities_and_integer_are_separate(self):
        score, probs = audit.parse_reply(reply(4, dict(reversed(list(HISTOGRAM.items())))))
        self.assertEqual(score, 4)
        self.assertEqual(probs, (0, 0, 0.5, 0.5, 0, 0))
        self.assertEqual(audit.expected_score(probs), 2.5)

    def test_accepts_roundoff_from_historical_histogram(self):
        thirds = {"0": 0.3333, "1": 0.3333, "2": 0.3333, "3": 0, "4": 0, "5": 0}
        _, probs = audit.parse_reply(reply(1, thirds))
        self.assertAlmostEqual(sum(probs), 1.0)
        self.assertEqual(audit.expected_score(probs), 1.0)

    def test_accepts_legacy_additional_output_fields(self):
        obj = json.loads(REPLY)
        obj.update(A="Y", B="Y", C="N", D="none", base_score=2, confidence="High", rationale="Fixture")
        self.assertEqual(audit.parse_reply(json.dumps(obj)), audit.parse_reply(REPLY))

    def test_bad_json_frames(self):
        for raw in ("", "{", "[]", "prefix " + REPLY, REPLY + REPLY, f"```json\n{REPLY}\n```"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                audit.parse_reply(raw)

    def test_duplicate_top_level_key(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            audit.parse_reply(REPLY.replace('"final_score_0_5": 2', '"final_score_0_5": 2, "final_score_0_5": 3'))

    def test_duplicate_distribution_key(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            audit.parse_reply(REPLY.replace('"0": 0.0', '"0": 0.0, "0": 1.0'))

    def test_nonfinite_probability(self):
        for raw_value in ("NaN", "Infinity", "-Infinity", "1e999"):
            with self.subTest(raw_value=raw_value), self.assertRaises(ValueError):
                audit.parse_reply(REPLY.replace('"0": 0.0', '"0": ' + raw_value))

    def test_invalid_integer_field(self):
        for value in (True, "2", 2.5, 2.0, -1, 6, None):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "must be an integer"):
                audit.parse_reply(reply(value, HISTOGRAM))

    def test_invalid_probability_type_or_range(self):
        for value in (True, "0.0", None, -0.01, 1.01):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "finite JSON numbers"):
                audit.parse_reply(reply(2, {**HISTOGRAM, "0": value}))

    def test_wrong_keys_and_bad_total(self):
        invalid = ({}, {**HISTOGRAM, "6": 0}, {**HISTOGRAM, "2": 0.49}, dict.fromkeys(HISTOGRAM, 0))
        for histogram in invalid:
            with self.subTest(histogram=histogram), self.assertRaises(ValueError):
                audit.parse_reply(reply(2, histogram))


class ScoreTests(unittest.TestCase):
    def setUp(self):
        self.cases = [copy_case(score) for score in (0, 1, 3, 5)]

    def test_exact_copy_matches_in_all_arms(self):
        result = audit.replay(self.cases)
        for arm in audit.ARMS:
            with self.subTest(arm=arm):
                metrics = result["arms"][arm]
                self.assertTrue(metrics["pearson_ge_0_99"])
                self.assertAlmostEqual(metrics["pearson"], 1)
                self.assertEqual(metrics["status_counts"], {"label_match": 4})
                self.assertEqual(metrics["mean_total_variation_distance"], 0)

    def test_high_probability_on_five_increases_score(self):
        self.assertEqual(audit.expected_score(audit.probabilities(one_hot(5))), 5)
        self.assertEqual(audit.expected_score(audit.probabilities(one_hot(0))), 0)

    def test_reversed_score_direction_fails_even_with_perfect_absolute_correlation(self):
        for case in self.cases:
            case["legacy"]["response"] = reply(5 - case["target_mean"])
        result = audit.replay(self.cases)
        legacy = result["arms"]["legacy"]
        self.assertAlmostEqual(legacy["pearson"], -1)
        self.assertFalse(legacy["pearson_ge_0_99"])
        self.assertEqual(legacy["status_counts"], {"label_mismatch": 4})
        self.assertTrue(result["arms"]["copy_only"]["pearson_ge_0_99"])

    def test_perfect_pearson_can_miss_the_distribution(self):
        for case in self.cases:
            score = case["target_mean"]
            forecast = {str(k): 0.5 * (int(k == score) + int(k == 5)) for k in range(6)}
            case["legacy"]["response"] = reply(score, forecast)
        legacy = audit.replay(self.cases)["arms"]["legacy"]
        self.assertTrue(legacy["pearson_ge_0_99"])
        self.assertEqual(legacy["status_counts"], {"label_match": 1, "label_mismatch": 3})
        self.assertEqual(legacy["mean_total_variation_distance"], 0.375)

    def test_constant_scores_make_pearson_undefined(self):
        for case in self.cases:
            case["legacy"]["response"] = reply(5)
        metrics = audit.replay(self.cases)["arms"]["legacy"]
        self.assertIsNone(metrics["pearson"])
        self.assertFalse(metrics["pearson_ge_0_99"])

    def test_lossy_prompt_and_bad_response_are_distinct_and_exclude_partial_correlation(self):
        self.cases[0]["legacy"]["prompt"] = LEGACY_PROMPT.split("[LABEL")[0]
        self.cases[1]["legacy"]["response"] = REPLY + "\n{}"
        del self.cases[2]["legacy"]
        result = audit.replay(self.cases)
        legacy = result["arms"]["legacy"]
        self.assertEqual(legacy["status_counts"], {
            "prompt_mismatch": 1, "parse_failure": 1, "missing_capture": 1, "label_match": 1,
        })
        self.assertIsNone(legacy["pearson"])
        self.assertTrue(result["arms"]["copy_only"]["pearson_ge_0_99"])

    def test_duplicate_control_ids_fail(self):
        with self.assertRaisesRegex(ValueError, "duplicate control IDs"):
            audit.replay([self.cases[0]] * 2)

    def test_malformed_capture_is_diagnosed(self):
        self.cases[0]["legacy"] = "transcript without a captured request"
        result = audit.replay(self.cases)
        self.assertEqual(result["cases"][0]["legacy"]["status"], "invalid_capture")
        self.assertIsNone(result["arms"]["legacy"]["pearson"])

    def test_inconsistent_target_mean_fails(self):
        self.cases[0]["target_mean"] = 5
        with self.assertRaisesRegex(ValueError, "inconsistent target_mean"):
            audit.replay(self.cases)

    def test_replay_cli_reads_synthetic_cases_from_stdin(self):
        completed = subprocess.run(
            [sys.executable, "-B", audit.__file__, "replay"],
            input=json.dumps(self.cases),
            text=True,
            capture_output=True,
            check=True,
        )
        receipt = json.loads(completed.stdout)
        self.assertEqual(receipt["scope"], "offline diagnostic only")
        self.assertEqual(receipt["arms"]["copy_override"]["status_counts"], {"label_match": 4})


class ProvenanceTests(unittest.TestCase):
    def test_swapped_opus_lane_is_caught_even_with_expected_lane_totals(self):
        rows = [
            {
                "id": f"native-heavy-11-11-2026__item{number:03}",
                "lane": "claude_opus_cli" if 90 <= number <= 99 else "agy_opus",
                "status": "ok",
                "requests_sha256": "synthetic-bundle",
            }
            for number in range(1, 176)
        ]
        export = "\n".join(map(json.dumps, rows))
        with patch.object(audit, "read_receipt", return_value=export):
            with self.assertRaisesRegex(ValueError, "provenance differs"):
                audit.audit_receipts()

    def test_pinned_receipts_match_historical_lane_split_and_argon_pearson(self):
        receipt = audit.audit_receipts()
        self.assertEqual(receipt["opus_export_lane_counts"], {"agy_opus": 165, "claude_opus_cli": 10})
        self.assertEqual(
            receipt["opus_fallback_ids"],
            [f"native-heavy-11-11-2026__item{number:03}" for number in range(91, 101)],
        )
        self.assertEqual(receipt["opus_overlap_n"], 3)
        self.assertEqual(receipt["opus_overlap_within_fallback_n"], 0)
        self.assertEqual(receipt["opus_overlap_integer_agreement_n"], 3)
        self.assertEqual(receipt["argon_aggregate_controls"]["label_in_prompt_pearson"], 0.621678)
        self.assertEqual(receipt["argon_aggregate_controls"]["n_ok"], 20)


if __name__ == "__main__":
    unittest.main()
