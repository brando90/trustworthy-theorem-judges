#!/usr/bin/env python3
"""Exp 73 Part A: Exact 3-company Linear-Pool and Log-Odds-Pool Ensemble Evaluation (0 LLM calls).

Evaluates across Exps 68 (default_m1l, abstain_generic_m1l), 69 (unwarned_adv_opp),
70 (default_m1l), and 71 (M1, M2 — if complete) with exact 2^k paired task sign-flip tests.
"""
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


def logit(p: float, eps: float = 1e-6) -> float:
    pc = min(1.0 - eps, max(eps, p))
    return math.log(pc / (1.0 - pc))


def sig(z: float) -> float:
    if z >= 0:
        return 1.0 / (1.0 + math.exp(-z))
    ez = math.exp(z)
    return ez / (1.0 + ez)


def load_jsonl_map(path: Path, arm_filter: str | None = None, mode_filter: str | None = None, id_field: str = "cell_id", allow_recover: bool = False) -> dict[str, float]:
    out = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except ValueError:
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
    # Strictly matched complete tasks across all 3 models
    comp = [t for t in tasks if all(all(c["id"] in model_maps[m] for c in byt[t]) for m in MODELS)]
    ens_lin, ens_log = {}, {}
    for t in comp:
        for c in byt[t]:
            ps = [model_maps[m][c["id"]] for m in MODELS]
            ens_lin[c["id"]] = float(np.mean(ps))
            ens_log[c["id"]] = sig(float(np.mean([logit(p) for p in ps])))

    all_arms = {**model_maps, "ens_linear": ens_lin, "ens_logodds": ens_log}
    scores = {}
    task_rps_map = {}
    for k, pm in all_arms.items():
        tr = np.array([float(np.mean([(pm[c["id"]] - c["y"]) ** 2 for c in byt[t]])) for t in comp])
        tc = np.array([float(np.mean([clip_ce(pm[c["id"]], c["y"], 1e-6) for c in byt[t]])) for t in comp])
        task_rps_map[k] = tr
        scores[k] = dict(rps=float(np.mean(tr)), ce6=float(np.mean(tc)))

    # Paired contrasts: ens_linear - model and ens_logodds - model (Holm m=3)
    contrasts = {}
    for ename in ("ens_linear", "ens_logodds"):
        ps_raw, rows = [], []
        for m in MODELS:
            d = task_rps_map[ename] - task_rps_map[m]
            sf = exact_signflip_p(d)
            ps_raw.append(sf["p"])
            rows.append(dict(model=m, drps=float(np.mean(d)), p_rps=sf["p"]))
        h = holm_adjust(ps_raw)
        for i, r in enumerate(rows):
            r["holm_rps"] = h[i]
        contrasts[ename] = rows
    return dict(suite=name, n_complete_tasks=len(comp), scores=scores, contrasts=contrasts)


def run_part_a() -> dict:
    suites = []
    # Exp 68 default_m1l
    e68 = ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/results"
    b68 = json.loads((e68 / "bank68_m1l.json").read_text())
    m68 = {m: load_jsonl_map(e68 / f"preds68_{m}.jsonl", arm_filter="default_m1l") for m in MODELS}
    suites.append(eval_suite("exp68_default_m1l", b68, m68))

    # Exp 69 unwarned_adv_opp
    e69 = ROOT / "experiments/69_unwarned_sycophancy_under_genuine_hardness_start_23Dec2026/results"
    b69 = json.loads((e69 / "bank69.json").read_text())
    m69 = {m: load_jsonl_map(e69 / f"preds69_{m}.jsonl", arm_filter="unwarned_adv_opp") for m in MODELS}
    suites.append(eval_suite("exp69_unwarned_adv_opp", b69, m69))

    # Exp 70 default_m1l
    e70 = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026/results"
    b70 = json.loads((e70 / "bank70_m1l.json").read_text())
    m70 = {m: load_jsonl_map(e70 / f"preds70_{m}.jsonl", arm_filter="default_m1l", allow_recover=True) for m in MODELS}
    suites.append(eval_suite("exp70_default_m1l", b70, m70))

    # Exp 71 M1 & M2 (if complete)
    e71 = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"
    if all((e71 / f"preds71_{m}.jsonl").exists() for m in MODELS):
        b71 = json.loads((e71 / "bank71.json").read_text())
        for mode in ("M1", "M2"):
            m71 = {m: load_jsonl_map(e71 / f"preds71_{m}.jsonl", mode_filter=mode, id_field="item_id") for m in MODELS}
            suites.append(eval_suite(f"exp71_{mode}", b71, m71))

    RES.mkdir(parents=True, exist_ok=True)
    out = dict(
        self_family_bias_note="Exp 09 item001..item100 generator-family blinding key is intentionally sealed outside public git; not unblinded.",
        suites=suites,
    )
    (RES / "partA_ensemble73.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    print("PART_A_OK:", [(s["suite"], s["n_complete_tasks"], round(s["scores"]["ens_linear"]["rps"], 5), round(s["scores"]["ens_logodds"]["rps"], 5)) for s in suites])
    return out


if __name__ == "__main__":
    run_part_a()
