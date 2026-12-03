"""Unit tests for Experiment 38 (dated 12-02-2026). Run: python3 -m pytest -q tests/ (CPU only, no model calls)."""
import json
import sys
from pathlib import Path

import numpy as np
import pytest

EXP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(EXP / "scripts"))
import analyze as A  # noqa: E402
import run_h2_cli as R  # noqa: E402


@pytest.mark.parametrize("raw,score,method", [
    ('{"A":"Y","final_score_0_5":4,"rationale":"x"}', 4, "json"),
    ('noise {"final_score_0_5": 0} trailing', 0, "json"),
    ('{"final_score_0_5": "5"}', 5, "json"),
    ('{"final_score_0_5": 6}', None, "json_out_of_range"),
    ('{"final_score_0_5": 3.5}', None, "json_non_integer_score"),
    ('{"final_score_0_5": true}', None, "json_bool_score"),
    ('```json\n{"final_score_0_5": 2,\n', 2, "regex"),
    ('"final_score_0_5": 2 ... "final_score_0_5": 3', None, "unparsable"),
    ("no json here", None, "unparsable"),
])
def test_parse_h2(raw, score, method):
    assert R.parse_h2(raw) == (score, method)


def test_clean_env_drops_paid_keys(monkeypatch):
    for k in ("OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GEMINI_API_KEY", "XAI_API_KEY"):
        monkeypatch.setenv(k, "x")
    env = R.clean_env()
    assert not {"OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GEMINI_API_KEY", "XAI_API_KEY"} & set(env)


def test_claude_gate_blocks_weekly_and_overage():
    g = R.ClaudeGate()
    g.update({"rate_limit_info": {"rateLimitType": "five_hour", "status": "allowed", "utilization": 0.9}})
    assert g.blocked == ""
    g.update({"rate_limit_info": {"rateLimitType": "seven_day", "status": "allowed", "utilization": 0.81}})
    assert "seven_day" in g.blocked
    g2 = R.ClaudeGate(); g2.update({"rate_limit_info": {"rateLimitType": "five_hour", "status": "allowed", "isUsingOverage": True}})
    assert "overage" in g2.blocked
    g3 = R.ClaudeGate(); g3.update({"rate_limit_info": {"rateLimitType": "five_hour", "status": "rejected"}})
    assert "rejected" in g3.blocked


def test_rps_ce_tvd_perfect_and_known():
    P = np.array([[0, 0, 0, 0, 0, 1.0]])
    assert A.rps_art(P, P)[0] == 0 and A.tvd_art(P, P)[0] == 0
    Q = np.array([[0, 0, 0, 0, 1.0, 0]])
    assert A.rps_art(P, Q)[0] == pytest.approx(1 / 5)  # one threshold of five flips
    assert A.tvd_art(P, Q)[0] == pytest.approx(1.0)
    assert A.ce_art(P, A.smooth(Q))[0] == pytest.approx(-np.log(A.smooth(Q)[0, 5]))


def test_loto_constant_is_set_aware():
    C = np.array([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0]], float)
    tasks = np.array(["a", "b", "c", "d"]); setid = np.array([0, 0, 1, 1])
    Q = A.loto_constant(C, tasks, setid)
    assert Q[0].argmax() == 1 and Q[1].argmax() == 0  # old set uses only other old tasks
    assert Q[2].argmax() == 4 and Q[3].argmax() == 5


def test_icc_perfect_agreement_and_offset():
    x = np.array([1., 2, 3, 4, 5])
    assert A.icc_a1(x, x) == pytest.approx(1.0)
    assert A.icc_a1(x, x + 1) < 1.0  # absolute agreement penalises a constant offset


def test_verdict_rule_matches_prereg():
    assert A.verdict(True, True, True) == "PASS — BIAS_INTRINSIC (diagnostic)"
    assert A.verdict(False, True, True) == "FAIL — HARNESS_SHIFT_FOUND (diagnostic)"
    assert A.verdict(True, False, True) == "FAIL — HARNESS_SHIFT_FOUND (diagnostic)"
    assert A.verdict(True, True, False) == "INCOMPLETE_BLOCKED"
    assert A.MARGIN == 0.02 and A.COMPLETE_MIN == 214 and A.DRAWS == 10000 and A.SEED == 20261127


def test_pinned_inputs_match():
    for p, s in A.SHA.items():
        assert A.sha256(p) == s


def test_outputs_have_no_rater_level_columns():
    csvp = sorted((EXP / "results").glob("h2_old75_cli_scores_*.csv"))
    if not csvp:
        pytest.skip("analysis not run yet")
    header = csvp[-1].read_text().splitlines()[0].split(",")
    assert not {"rater_name", "rater_id", "ratings_all"} & set(header)
    js = json.loads(sorted((EXP / "results").glob("metrics_*.json"))[-1].read_text())
    assert "rater" not in json.dumps(js).lower()
