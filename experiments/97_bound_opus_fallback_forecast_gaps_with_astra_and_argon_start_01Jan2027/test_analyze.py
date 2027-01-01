import itertools
import json
import unittest

import analyze


def point_mass(score):
    return tuple(int(index == score) for index in range(6))


def half_step_grid():
    for left, right in itertools.combinations_with_replacement(range(6), 2):
        yield tuple((a + b) / 2 for a, b in zip(point_mass(left), point_mass(right)))


def synthetic_exports():
    common_ids = [f"fixture-{number}" for number in range(165)]
    ids = sorted(analyze.FALLBACK_IDS) + common_ids
    return {
        model: [
            {
                "id": item,
                "lane": analyze.FALLBACK_LANE if model == "opus" and item in analyze.FALLBACK_IDS else lane,
                "status": "ok",
                "requests_sha256": analyze.REQUEST_BUNDLE,
                "parsed": {"probs": point_mass(index % 6), "expected_score": "ignored"},
            }
            for index, item in enumerate(ids)
        ]
        for model, lane in analyze.EXPORT_LANES.items()
    }


def load(rows):
    return analyze.load_panel({model: "\n".join(map(json.dumps, lane)) for model, lane in rows.items()})


class InputValidationTests(unittest.TestCase):
    def test_join_uses_ids_with_shuffled_order(self):
        rows = synthetic_exports()
        rows["astra"].reverse()
        rows["argon"] = rows["argon"][25:] + rows["argon"][:25]
        panel = load(rows)
        self.assertEqual(len(panel), 175)
        self.assertTrue(all(row["opus"] == row["astra"] == row["argon"] for row in panel.values()))

    def test_duplicate_id_is_rejected_even_at_correct_row_count(self):
        rows = synthetic_exports()
        rows["astra"][1]["id"] = rows["astra"][0]["id"]
        with self.assertRaisesRegex(ValueError, "line 2"):
            load(rows)

    def test_distinct_but_misaligned_id_is_rejected(self):
        rows = synthetic_exports()
        rows["argon"][0]["id"] = "other-id"
        with self.assertRaisesRegex(ValueError, "ID sets"):
            load(rows)

    def test_missing_rows_are_rejected(self):
        rows = synthetic_exports()
        rows["opus"].pop()
        with self.assertRaisesRegex(ValueError, "panel size"):
            load(rows)

    def test_bundle_mismatch_is_rejected(self):
        rows = synthetic_exports()
        rows["astra"][0]["requests_sha256"] = "other-bundle"
        with self.assertRaisesRegex(ValueError, "request bundle"):
            load(rows)

    def test_wrong_fallback_id_is_rejected_even_at_correct_lane_counts(self):
        rows = synthetic_exports()
        rows["opus"][0]["lane"], rows["opus"][-1]["lane"] = (
            rows["opus"][-1]["lane"], rows["opus"][0]["lane"],
        )
        with self.assertRaisesRegex(ValueError, "fallback IDs"):
            load(rows)

    def test_bad_status_or_lane_is_rejected(self):
        for field, value in (("status", "failed"), ("lane", analyze.FALLBACK_LANE)):
            with self.subTest(field=field):
                rows = synthetic_exports()
                rows["argon"][0][field] = value
                with self.assertRaisesRegex(ValueError, "line 1"):
                    load(rows)

    def test_missing_probability_field_is_rejected(self):
        rows = synthetic_exports()
        del rows["opus"][0]["parsed"]["probs"]
        with self.assertRaisesRegex(ValueError, "line 1"):
            load(rows)

    def test_probability_shape_and_mass_are_checked(self):
        invalid = (
            [0] * 5, [0] * 6, [0.9, 0, 0, 0, 0, 0], [1, -0.1, 0.1, 0, 0, 0],
            [1, float("nan"), 0, 0, 0, 0], [1, float("inf"), 0, 0, 0, 0],
            [0, True, 0, 0, 0, 0], [0, "1", 0, 0, 0, 0],
        )
        for values in invalid:
            with self.subTest(values=values), self.assertRaises(ValueError):
                analyze.distribution(values)

    def test_small_normalization_drift_is_removed(self):
        p = analyze.distribution([0.5 + 1e-12, 0, 0, 0, 0, 0.5])
        self.assertAlmostEqual(sum(p), 1.0, places=15)


class SensitivityTests(unittest.TestCase):
    def test_metrics_distinguish_same_mean_from_same_distribution(self):
        spread = (0.5, 0, 0, 0, 0.5, 0)
        self.assertEqual(analyze.gaps(spread, point_mass(2)), (0, 1))
        self.assertEqual(analyze.gaps(spread, point_mass(4)), (2, 0.5))

    def test_single_row_extrema_across_small_simplex_grid(self):
        grid = list(half_step_grid())
        self.assertEqual(len(set(grid)), 21)
        for peer in grid:
            observed = list(zip(*(analyze.gaps(p, peer) for p in grid)))
            self.assertEqual(tuple(map(min, observed)), (0, 0))
            self.assertEqual(tuple(map(max, observed)), analyze.maximum_gaps(peer))

    def test_total_variation_upper_witness_with_all_cells_positive(self):
        peer = (0.25, 0.15, 0.20, 0.10, 0.25, 0.05)
        self.assertAlmostEqual(analyze.maximum_gaps(peer)[1], 0.95)
        self.assertAlmostEqual(analyze.gaps(point_mass(5), peer)[1], 0.95)

    def test_panel_weighting_and_fixed_pair(self):
        panel = {
            "common1": {"opus": point_mass(1), "astra": point_mass(0), "argon": point_mass(1)},
            "common2": {"opus": point_mass(1), "astra": point_mass(0), "argon": point_mass(1)},
            "fallback": {"opus": point_mass(5), "astra": point_mass(0), "argon": point_mass(5)},
        }
        report = analyze.analyze(panel, {"fallback"})
        self.assertEqual(report["counts"], {"full": 3, "common_opus_harness": 2, "fallback": 1})
        pairs = report["pairs"]
        gap = pairs["opus_astra"]["absolute_expected_score_gap"]
        self.assertAlmostEqual(gap["full"], 7 / 3)
        self.assertEqual(gap["common_opus_harness"], 1)
        self.assertEqual(gap["fallback"], 5)
        self.assertAlmostEqual(gap["full_minus_common"], 4 / 3)
        self.assertEqual(gap["replacement_bounds"], [2 / 3, 7 / 3])
        self.assertEqual(gap["replacement_change_from_full"], [2 / 3 - 7 / 3, 0])
        for metric in analyze.METRICS:
            fixed = pairs["astra_argon"][metric]
            self.assertEqual(fixed["replacement_bounds"], [fixed["full"], fixed["full"]])

    def test_two_fallback_rows_match_exhaustive_shared_replacements(self):
        panel = {
            "common": {"opus": point_mass(1), "astra": point_mass(0), "argon": point_mass(1)},
            "first": {"opus": point_mass(0), "astra": point_mass(5), "argon": point_mass(1)},
            "second": {"opus": point_mass(5), "astra": (0.5, 0, 0, 0, 0.5, 0), "argon": point_mass(3)},
        }
        replacements = itertools.product(half_step_grid(), repeat=2)
        candidates = []
        for first, second in replacements:
            rows = [panel["common"], dict(panel["first"], opus=first), dict(panel["second"], opus=second)]
            astra = [analyze.gaps(row["opus"], row["astra"]) for row in rows]
            argon = [analyze.gaps(row["opus"], row["argon"]) for row in rows]
            astra_means = [sum(metric) / 3 for metric in zip(*astra)]
            argon_means = [sum(metric) / 3 for metric in zip(*argon)]
            candidates.append((*astra_means, *argon_means, *(a - b for a, b in zip(astra_means, argon_means))))
        self.assertEqual(len(candidates), 441)

        bounds = analyze.analyze(panel, {"first", "second"})
        comparisons = (bounds["pairs"]["opus_astra"], bounds["pairs"]["opus_argon"],
                       bounds["opus_astra_minus_opus_argon"])
        predicted = [comparison[metric]["replacement_bounds"] for comparison in comparisons for metric in analyze.METRICS]
        for candidate_values, (lower, upper) in zip(zip(*candidates), predicted):
            self.assertAlmostEqual(min(candidate_values), lower)
            self.assertAlmostEqual(max(candidate_values), upper)


if __name__ == "__main__":
    unittest.main()
