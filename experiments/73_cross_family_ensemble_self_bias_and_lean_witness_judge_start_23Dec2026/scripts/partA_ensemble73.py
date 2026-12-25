#!/usr/bin/env python3
"""Exp 73 Part A: Exact 3-company Log-Odds (primary) & Linear-Pool (secondary) Ensemble Evaluation (0 LLM calls)."""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/scripts"))
from analyze68 import clip_ce, exact_signflip_p, holm_adjust  # noqa: E402
from cli_lanes import parse_p_sound  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
CATASTROPHIC_CE_THRESHOLD = 1.0


def logit(p: float, eps: float = 1e-6) -> float:
    pc = min(1.0 - eps, max(eps, p))
    return math.log(pc / (1.0 - pc))


def sig(z: float) -> float:
    if z >= 0:
        return 1.0 / (1.0 + math.exp(-z))
    ez = math.exp(z)
    return ez / (1.0 + ez)


def load_jsonl_map(path: Path, arm_filter: str | None = None, mode_filter: str | None = None, id_field: str = "cell_id", allow_recover: bool = False, expected_model: str | None = None) -> dict[str, float]:
    out = {}
    if not path.exists():
        return out
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if expected_model is not None and r.get("model") != expected_model:
            continue
        if arm_filter and r.get("arm") != arm_filter:
            continue
        if mode_filter and r.get("mode") != mode_filter:
            continue
        cid = r.get(id_field)
        if not cid or cid in out:
            continue
        if r.get("status") == "ok" and r.get("p") is not None:
            out[cid] = float(r["p"])
        elif allow_recover and r.get("status") == "malformed" and r.get("meta", {}).get("rc") == 0 and not r.get("meta", {}).get("is_error") and not r.get("meta", {}).get("tool_used"):
            rec = parse_p_sound(r.get("raw", ""))
            if rec is not None:
                out[cid] = float(rec["p"])
    return out


def eval_suite(name: str, cells: list[dict], model_maps: dict[str, dict[str, float]]) -> dict:
    tasks = sorted({c["task_id"] for c in cells})
    byt = {t: [c for c in cells if c["task_id"] == t] for t in tasks}
    missing_by_model = {m: sum(1 for t in tasks if not all(c["id"] in model_maps[m] for c in byt[t])) for m in MODELS}
    comp = [t for t in tasks if all(all(c["id"] in model_maps[m] for c in byt[t]) for m in MODELS)]
    if not comp:
        return dict(
            suite=name,
            status="incomplete",
            n_total_tasks=len(tasks),
            n_complete_tasks=0,
            missing_tasks_by_model=missing_by_model,
            scores=None,
            contrasts=None,
        )

    ens_lin, ens_log = {}, {}
    for t in comp:
        for c in byt[t]:
            ps = [model_maps[m][c["id"]] for m in MODELS]
            ens_lin[c["id"]] = float(np.mean(ps))
            ens_log[c["id"]] = sig(float(np.mean([logit(p) for p in ps])))

    all_arms = {**model_maps, "ens_linear": ens_lin, "ens_logodds": ens_log}
    scores = {}
    task_rps_map = {}
    task_ce_map = {}
    for k, pm in all_arms.items():
        tr = np.array([float(np.mean([(pm[c["id"]] - c["y"]) ** 2 for c in byt[t]])) for t in comp])
        tc = np.array([float(np.mean([clip_ce(pm[c["id"]], c["y"], 1e-6) for c in byt[t]])) for t in comp])
        task_rps_map[k] = tr
        task_ce_map[k] = tc
        ce_val = float(np.mean(tc))
        scores[k] = dict(rps=float(np.mean(tr)), ce6=ce_val, catastrophic_ce=bool(ce_val > CATASTROPHIC_CE_THRESHOLD))

    # Paired contrasts: per-ensemble Holm (m=3) AND family-wide Holm (m=6)
    contrasts = {}
    all_ps, all_refs = [], []
    for ename in ("ens_logodds", "ens_linear"):
        ps_raw, rows = [], []
        for m in MODELS:
            d = task_rps_map[ename] - task_rps_map[m]
            sf = exact_signflip_p(d)
            ps_raw.append(sf["p"])
            row = dict(model=m, drps=float(np.mean(d)), p_rps=sf["p"])
            rows.append(row)
            all_ps.append(sf["p"])
            all_refs.append(row)
        h3 = holm_adjust(ps_raw)
        for i, r in enumerate(rows):
            r["holm_m3_rps"] = h3[i]
        contrasts[ename] = rows
    h6 = holm_adjust(all_ps)
    for row, p6 in zip(all_refs, h6):
        row["holm_m6_rps"] = p6

    # The same six within-suite ensemble-model contrasts for clipped CE(1e-6).
    all_ps_ce, all_refs_ce = [], []
    for ename in ("ens_logodds", "ens_linear"):
        ps_raw, rows = [], contrasts[ename]
        for m, row in zip(MODELS, rows):
            d = task_ce_map[ename] - task_ce_map[m]
            sf = exact_signflip_p(d)
            ps_raw.append(sf["p"])
            row["dce6"] = float(np.mean(d))
            row["p_ce6"] = sf["p"]
            all_ps_ce.append(sf["p"])
            all_refs_ce.append(row)
        h3 = holm_adjust(ps_raw)
        for i, row in enumerate(rows):
            row["holm_m3_ce6"] = h3[i]
    h6_ce = holm_adjust(all_ps_ce)
    for row, p6 in zip(all_refs_ce, h6_ce):
        row["holm_m6_ce6"] = p6

    return dict(
        suite=name,
        status="ok",
        n_total_tasks=len(tasks),
        n_complete_tasks=len(comp),
        missing_tasks_by_model=missing_by_model,
        primary_ensemble="ens_logodds",
        catastrophic_ce_threshold=CATASTROPHIC_CE_THRESHOLD,
        holm_family_note="Holm m=3 is across models within one ensemble; m=6 is across both ensembles and three models within this suite, separately for RPS and clipped CE(1e-6), not across the five suites.",
        scores=scores,
        contrasts=contrasts,
    )


def run_part_a() -> dict:
    suites = []
    e68 = ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/results"
    b68 = json.loads((e68 / "bank68_m1l.json").read_text())
    m68 = {m: load_jsonl_map(e68 / f"preds68_{m}.jsonl", arm_filter="default_m1l", expected_model=m) for m in MODELS}
    suites.append(eval_suite("exp68_default_m1l", b68, m68))

    e69 = ROOT / "experiments/69_unwarned_sycophancy_under_genuine_hardness_start_23Dec2026/results"
    b69 = json.loads((e69 / "bank69.json").read_text())
    m69 = {m: load_jsonl_map(e69 / f"preds69_{m}.jsonl", arm_filter="unwarned_adv_opp", expected_model=m) for m in MODELS}
    suites.append(eval_suite("exp69_unwarned_adv_opp", b69, m69))

    e70 = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results"
    b70 = json.loads((e70 / "bank70_m1l.json").read_text())
    m70 = {m: load_jsonl_map(e70 / f"preds70_{m}.jsonl", arm_filter="default_m1l", allow_recover=True, expected_model=m) for m in MODELS}
    suites.append(eval_suite("exp70_default_m1l", b70, m70))

    e71 = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"
    if (e71 / "bank71.json").exists():
        b71 = json.loads((e71 / "bank71.json").read_text())
        for mode in ("M1", "M2"):
            m71 = {m: load_jsonl_map(e71 / f"preds71_{m}.jsonl", mode_filter=mode, id_field="item_id", expected_model=m) for m in MODELS}
            suites.append(eval_suite(f"exp71_{mode}", b71, m71))

    RES.mkdir(parents=True, exist_ok=True)
    out = dict(
        self_family_bias_note="Exp 09 item001..item100 generator-family blinding key is intentionally sealed outside public git; not unblinded.",
        primary_ensemble="ens_logodds",
        catastrophic_ce_threshold=CATASTROPHIC_CE_THRESHOLD,
        suites=suites,
    )
    (RES / "partA_ensemble73.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    summary_str = [
        (s["suite"], s["status"], f"{s['n_complete_tasks']}/{s['n_total_tasks']}", round(s["scores"]["ens_logodds"]["rps"], 5) if s["scores"] else None)
        for s in suites
    ]
    print("PART_A_OK:", summary_str)
    return out


if __name__ == "__main__":
    run_part_a()
