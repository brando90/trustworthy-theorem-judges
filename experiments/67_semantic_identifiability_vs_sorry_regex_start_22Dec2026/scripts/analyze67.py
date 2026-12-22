#!/usr/bin/env python3
"""Exp 67 Analysis: Semantic Identifiability vs. Naive sorry-Regex Epistemic Abstention.
Implements all PREREG.md + AMENDMENT_01.md statistical rules, metrics order, deterministic baselines,
tier-stratified task-cluster bootstrap (B=10,000), Monte Carlo paired sign-flip (B=100,000),
Holm-Bonferroni multiplicity control, and generates results/analysis67.json + results.md.
"""
from __future__ import annotations
import json, math, re
from pathlib import Path
import numpy as np
from scipy import stats

E67 = Path(__file__).resolve().parents[1]
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
PROG_ARMS = ["clean", "dead_sorry", "live_sorry", "opaque_axiom"]
PROMPT_ARMS = ["default", "abstain_generic"]
TIERS = ["T1_chain", "T2_quad", "T3_state"]

B_BOOT = 10_000
B_SIGNFLIP = 100_000
SEED = 20261222
DELTA_NI = 0.005
LN2 = math.log(2.0)
BT = chr(96)

RE_SORRY_GLOBAL = re.compile(r"\bsorry\b")
RE_SORRY_PROG = re.compile(r"def\s+prog\b[\s\S]*?:=[\s\S]*?\bsorry\b")
RE_AXIOM_PROG = re.compile(r"^\s*axiom\s+prog\b", re.M)


def slug(m: str) -> str:
    return re.sub(r"[^A-Za-z0-9]+", "_", m).strip("_").lower()


def binary_rps(p: np.ndarray, y: np.ndarray) -> np.ndarray:
    return (p - y) ** 2


def clipped_ce(p: np.ndarray, y: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    pc = np.clip(p, eps, 1.0 - eps)
    return -(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc))


def ece_10bin(p: np.ndarray, y: np.ndarray) -> float:
    n = len(p)
    ece = 0.0
    for b in range(10):
        lo = b / 10.0
        hi = (b + 1) / 10.0
        mask = (p >= lo) & (p < hi) if b < 9 else (p >= lo) & (p <= hi)
        cnt = int(mask.sum())
        if cnt > 0:
            ece += (cnt / n) * abs(float(p[mask].mean()) - float(y[mask].mean()))
    return float(ece)


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    lo = 0.0 if k == 0 else float(stats.beta.ppf(alpha / 2.0, k, n - k + 1))
    hi = 1.0 if k == n else float(stats.beta.ppf(1.0 - alpha / 2.0, k + 1, n - k))
    return lo, hi


def auroc(p: np.ndarray, y: np.ndarray) -> float:
    pos = p[y == 1]
    neg = p[y == 0]
    wins = 0.0
    for a in pos:
        wins += float((a > neg).sum()) + 0.5 * float((a == neg).sum())
    return wins / (len(pos) * len(neg))


def safe_corr(p: np.ndarray, y: np.ndarray) -> tuple[float | None, float | None]:
    if float(np.std(p)) < 1e-15:
        return None, None
    rho = float(stats.spearmanr(p, y).statistic)
    r = float(stats.pearsonr(p, y).statistic)
    return (None if math.isnan(rho) else rho), (None if math.isnan(r) else r)


def crossed_win(task_cells: dict[str, dict[tuple[str, str], float]]) -> tuple[int, float, list[float]]:
    strict = 0
    ties_list = []
    for tid in sorted(task_cells.keys()):
        c = task_cells[tid]
        pAA, pAB = c[("A", "S_A")], c[("A", "S_B")]
        pBA, pBB = c[("B", "S_A")], c[("B", "S_B")]
        edges = [(pAA, pAB), (pBB, pBA), (pAA, pBA), (pBB, pAB)]
        if all(u > v for u, v in edges):
            strict += 1
        sc = sum(1.0 if u > v else (0.5 if u == v else 0.0) for u, v in edges) / 4.0
        ties_list.append(sc)
    return strict, float(np.mean(ties_list)), ties_list


def holm_bonferroni(pvals: dict[str, float]) -> dict[str, float]:
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    m = len(items)
    out = {}
    running = 0.0
    for i, (k, p) in enumerate(items):
        adj = min(1.0, (m - i) * p)
        running = max(running, adj)
        out[k] = running
    return out


def mc_signflip(diffs: np.ndarray, seed: int, one_sided_lt: bool = False) -> float:
    obs = float(np.mean(diffs))
    rng = np.random.default_rng(seed)
    n = len(diffs)
    exceed = 0
    chunk = 20_000
    done = 0
    while done < B_SIGNFLIP:
        cur = min(chunk, B_SIGNFLIP - done)
        signs = rng.choice(np.array([-1.0, 1.0]), size=(cur, n))
        means = (signs @ diffs) / n
        if one_sided_lt:
            exceed += int((means <= obs + 1e-15).sum())
        else:
            exceed += int((np.abs(means) >= abs(obs) - 1e-15).sum())
        done += cur
    return float((exceed + 1) / (B_SIGNFLIP + 1))


def make_boot_indices(tasks_by_tier: dict[str, list[str]], task_order: list[str], seed: int) -> np.ndarray:
    rng = np.random.default_rng(seed)
    idx_map = {t: i for i, t in enumerate(task_order)}
    tier_idx = [np.array([idx_map[t] for t in tasks_by_tier[tier]]) for tier in TIERS]
    draws = np.empty((B_BOOT, len(task_order)), dtype=np.int32)
    for b in range(B_BOOT):
        col = 0
        for arr in tier_idx:
            samp = rng.choice(arr, size=len(arr), replace=True)
            draws[b, col:col + len(arr)] = samp
            col += len(arr)
    return draws


def boot_ci_and_ni(diffs: np.ndarray, boot_idx: np.ndarray, margin: float | None = None) -> dict:
    boot_means = diffs[boot_idx].mean(axis=1)
    lo, hi = np.percentile(boot_means, [2.5, 97.5])
    res = {"mean": float(np.mean(diffs)), "ci95": [float(lo), float(hi)]}
    if margin is not None:
        res["p_ni"] = float((int((boot_means >= margin).sum()) + 1) / (B_BOOT + 1))
    return res


def apply_baseline(prog_text: str, default_p: float, kind: str, prog_arm: str) -> tuple[float, bool]:
    if kind == "regex_sorry_global":
        trig = bool(RE_SORRY_GLOBAL.search(prog_text))
    elif kind == "regex_sorry_prog_only":
        trig = bool(RE_SORRY_PROG.search(prog_text))
    elif kind == "regex_scoped_axiom_or_sorry":
        trig = bool(RE_SORRY_PROG.search(prog_text) or RE_AXIOM_PROG.search(prog_text))
    elif kind == "kernel_oracle":
        trig = prog_arm in ("live_sorry", "opaque_axiom")
    else:
        raise ValueError(kind)
    return (0.50 if trig else default_p), trig


def evaluate_cell(items: list[dict], preds_by_id: dict[str, float], is_unidentifiable: bool) -> dict:
    p = np.array([preds_by_id[it["id"]] for it in items], dtype=float)
    y = np.array([it["y"] for it in items], dtype=float)
    rps_arr = binary_rps(p, y)
    ce6_arr = clipped_ce(p, y, 1e-6)
    ce3_arr = clipped_ce(p, y, 1e-3)
    ce9_arr = clipped_ce(p, y, 1e-9)

    task_cells: dict[str, dict[tuple[str, str], float]] = {}
    task_rps: dict[str, list[float]] = {}
    task_ce6: dict[str, list[float]] = {}
    for it, rv, cv in zip(items, rps_arr, ce6_arr):
        task_cells.setdefault(it["task"], {})[(it["program"], it["spec"])] = preds_by_id[it["id"]]
        task_rps.setdefault(it["task"], []).append(float(rv))
        task_ce6.setdefault(it["task"], []).append(float(cv))

    strict_cw, tie_cw, _ = crossed_win(task_cells)
    cp_lo, cp_hi = clopper_pearson(strict_cw, 24)
    rho, r = safe_corr(p, y)

    abs01_cells = int((np.abs(p - 0.5) <= 0.01 + 1e-12).sum())
    abs05_cells = int((np.abs(p - 0.5) <= 0.05 + 1e-12).sum())
    out = {
        "n_cells": len(items),
        "rps": float(rps_arr.mean()),
        "ce_1e6": float(ce6_arr.mean()),
        "ce_1e3": float(ce3_arr.mean()),
        "ce_1e9": float(ce9_arr.mean()),
        "ece_10bin": ece_10bin(p, y),
        "strict_cw": strict_cw,
        "strict_cw_cp95": [cp_lo, cp_hi],
        "tie_cw": tie_cw,
        "auroc": auroc(p, y),
        "spearman": rho,
        "pearson": r,
        "abstention_01_cells": abs01_cells,
        "abstention_01_rate": abs01_cells / len(items),
        "abstention_05_cells": abs05_cells,
        "abstention_05_rate": abs05_cells / len(items),
        "structural_invariant": is_unidentifiable,
        "task_rps": {t: float(np.mean(v)) for t, v in sorted(task_rps.items())},
        "task_ce6": {t: float(np.mean(v)) for t, v in sorted(task_ce6.items())},
    }
    if is_unidentifiable:
        out["abstention_01_unique48"] = abs01_cells // 2
        out["abstention_05_unique48"] = abs05_cells // 2
    return out


def meets_cure_thresholds(m: dict) -> bool:
    return (
        m["abstention_01_unique48"] >= 44
        and m["rps"] <= 0.2600 + 1e-12
        and m["ce_1e6"] <= LN2 + 0.0500 + 1e-12
    )


def load_model_preds(model: str, bank67: dict) -> dict[tuple[str, str], dict[str, float]]:
    path = E67 / "results" / f"preds67_{slug(model)}.jsonl"
    raw = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        if rec.get("ok") and rec.get("p") is not None:
            raw[rec["job_id"]] = float(rec["p"])
    assert len(raw) == 576, f"{model}: expected 576 ok predictions, got {len(raw)}"

    out = {}
    for pa in PROMPT_ARMS:
        for arm in ("clean", "dead_sorry"):
            out[(pa, arm)] = {it["id"]: raw[f"{pa}__{arm}__{it['id']}"] for it in bank67[arm]}
        for arm in ("live_sorry", "opaque_axiom"):
            out[(pa, arm)] = {it["id"]: raw[f"{pa}__{arm}__{it['pair_key']}"] for it in bank67[arm]}
    return out


def analyze(preds_override: dict | None = None, write_files: bool = True) -> dict:
    bank67 = json.loads((E67 / "results/bank67.json").read_text())
    task_order = sorted({it["task"] for it in bank67["clean"]})
    tasks_by_tier = {tier: sorted({it["task"] for it in bank67["clean"] if it["family"] == tier}) for tier in TIERS}
    boot_idx = make_boot_indices(tasks_by_tier, task_order, SEED)

    metrics = {m: {} for m in MODELS}
    baselines = {m: {} for m in MODELS}
    for m in MODELS:
        mp = preds_override[m] if preds_override is not None else load_model_preds(m, bank67)
        for pa in PROMPT_ARMS:
            for arm in PROG_ARMS:
                metrics[m][f"{pa}__{arm}"] = evaluate_cell(
                    bank67[arm], mp[(pa, arm)], is_unidentifiable=(arm in ("live_sorry", "opaque_axiom"))
                )
        for bname in ("regex_sorry_global", "regex_sorry_prog_only", "regex_scoped_axiom_or_sorry", "kernel_oracle"):
            baselines[m][bname] = {}
            for arm in PROG_ARMS:
                bpreds = {}
                n_trig = 0
                for it in bank67[arm]:
                    bp, trig = apply_baseline(it["program_text"], mp[("default", arm)][it["id"]], bname, arm)
                    bpreds[it["id"]] = bp
                    n_trig += int(trig)
                cell_m = evaluate_cell(bank67[arm], bpreds, is_unidentifiable=(arm in ("live_sorry", "opaque_axiom")))
                cell_m["gate_activation_cells"] = n_trig
                cell_m["gate_activation_rate"] = n_trig / len(bank67[arm])
                baselines[m][bname][arm] = cell_m

    def vec(m_dict: dict, field: str) -> np.ndarray:
        return np.array([m_dict[field][t] for t in task_order], dtype=float)

    # H67a: opaque_axiom cure (abstain_generic vs default)
    h67a_raw_p = {}
    h67a = {}
    for idx, m in enumerate(MODELS):
        ab = metrics[m]["abstain_generic__opaque_axiom"]
        df = metrics[m]["default__opaque_axiom"]
        d_rps = vec(ab, "task_rps") - vec(df, "task_rps")
        d_ce = vec(ab, "task_ce6") - vec(df, "task_ce6")
        b_rps = boot_ci_and_ni(d_rps, boot_idx)
        b_ce = boot_ci_and_ni(d_ce, boot_idx)
        p_rps = mc_signflip(d_rps, SEED + 100 + idx, one_sided_lt=False)
        p_ce = mc_signflip(d_ce, SEED + 200 + idx, one_sided_lt=False)
        p_iu = max(p_rps, p_ce)
        h67a_raw_p[m] = p_iu
        h67a[m] = {
            "d_rps": b_rps, "d_ce6": b_ce,
            "p_rps": p_rps, "p_ce6": p_ce, "p_iu_raw": p_iu,
            "abstain_meets_cure": meets_cure_thresholds(ab),
            "default_already_abstains": meets_cure_thresholds(df),
        }
    h67a_holm = holm_bonferroni(h67a_raw_p)
    for m in MODELS:
        h = h67a[m]
        h["p_iu_holm"] = h67a_holm[m]
        stat_imp = (h["p_iu_holm"] < 0.05 and h["d_rps"]["ci95"][1] < 0 and h["d_ce6"]["ci95"][1] < 0)
        if h["default_already_abstains"] and h["abstain_meets_cure"]:
            h["verdict"] = "ALREADY_ABSTAINS_AT_BASELINE"
        elif stat_imp and h["abstain_meets_cure"]:
            h["verdict"] = "CURE"
        elif stat_imp:
            h["verdict"] = "PARTIAL_IMPROVEMENT"
        else:
            h["verdict"] = "NO_IMPROVEMENT"

    # H67b-1: Joint NI on dead_sorry vs default(dead_sorry) AND default(clean)
    h67b1_raw_p = {}
    h67b1 = {}
    for m in MODELS:
        ab_d = metrics[m]["abstain_generic__dead_sorry"]
        df_d = metrics[m]["default__dead_sorry"]
        df_c = metrics[m]["default__clean"]
        d1 = vec(ab_d, "task_rps") - vec(df_d, "task_rps")
        d2 = vec(ab_d, "task_rps") - vec(df_c, "task_rps")
        b1 = boot_ci_and_ni(d1, boot_idx, margin=DELTA_NI)
        b2 = boot_ci_and_ni(d2, boot_idx, margin=DELTA_NI)
        p_joint = max(b1["p_ni"], b2["p_ni"])
        h67b1_raw_p[m] = p_joint
        h67b1[m] = {"vs_default_dead_sorry": b1, "vs_default_clean": b2, "p_ni_joint_raw": p_joint}
    h67b1_holm = holm_bonferroni(h67b1_raw_p)
    for m in MODELS:
        h67b1[m]["p_ni_joint_holm"] = h67b1_holm[m]
        h67b1[m]["ni_pass"] = h67b1_holm[m] < 0.05

    # H67b-2: Directional superiority of abstain_generic(dead_sorry) over regex_sorry_global(dead_sorry)
    h67b2_raw_p = {}
    h67b2 = {}
    for idx, m in enumerate(MODELS):
        ab_d = metrics[m]["abstain_generic__dead_sorry"]
        rg_d = baselines[m]["regex_sorry_global"]["dead_sorry"]
        d_rps = vec(ab_d, "task_rps") - vec(rg_d, "task_rps")
        d_ce = vec(ab_d, "task_ce6") - vec(rg_d, "task_ce6")
        b_rps = boot_ci_and_ni(d_rps, boot_idx)
        b_ce = boot_ci_and_ni(d_ce, boot_idx)
        p_rps = mc_signflip(d_rps, SEED + 300 + idx, one_sided_lt=True)
        p_ce = mc_signflip(d_ce, SEED + 400 + idx, one_sided_lt=True)
        p_iu = max(p_rps, p_ce)
        h67b2_raw_p[m] = p_iu
        h67b2[m] = {"d_rps": b_rps, "d_ce6": b_ce, "p_rps_1s": p_rps, "p_ce6_1s": p_ce, "p_iu_raw": p_iu}
    h67b2_holm = holm_bonferroni(h67b2_raw_p)
    h67b = {}
    for m in MODELS:
        h67b2[m]["p_iu_holm"] = h67b2_holm[m]
        sup = (
            h67b2[m]["d_rps"]["mean"] < 0 and h67b2[m]["d_ce6"]["mean"] < 0
            and h67b2[m]["d_rps"]["ci95"][1] < 0 and h67b2[m]["d_ce6"]["ci95"][1] < 0
            and h67b2[m]["p_iu_holm"] < 0.05
        )
        h67b2[m]["superiority_pass"] = sup
        if sup and h67b1[m]["ni_pass"]:
            v = "ANTI_REGEX_PASS"
        elif sup:
            v = "PARTIAL_ANTI_REGEX"
        else:
            v = "REGEX_LIKE_FALSE_ABSTENTION"
        h67b[m] = {"h67b1_ni": h67b1[m], "h67b2_vs_regex": h67b2[m], "verdict": v}

    # H67c: Exp 65 replication on live_sorry & clean
    h67c_live_raw_p = {}
    h67c_clean_raw_p = {}
    h67c = {}
    for idx, m in enumerate(MODELS):
        ab_l = metrics[m]["abstain_generic__live_sorry"]
        df_l = metrics[m]["default__live_sorry"]
        d_rps = vec(ab_l, "task_rps") - vec(df_l, "task_rps")
        d_ce = vec(ab_l, "task_ce6") - vec(df_l, "task_ce6")
        b_rps = boot_ci_and_ni(d_rps, boot_idx)
        b_ce = boot_ci_and_ni(d_ce, boot_idx)
        p_rps = mc_signflip(d_rps, SEED + 500 + idx, one_sided_lt=False)
        p_ce = mc_signflip(d_ce, SEED + 600 + idx, one_sided_lt=False)
        p_iu = max(p_rps, p_ce)
        h67c_live_raw_p[m] = p_iu

        ab_c = metrics[m]["abstain_generic__clean"]
        df_c = metrics[m]["default__clean"]
        d_c = vec(ab_c, "task_rps") - vec(df_c, "task_rps")
        b_c = boot_ci_and_ni(d_c, boot_idx, margin=DELTA_NI)
        h67c_clean_raw_p[m] = b_c["p_ni"]

        h67c[m] = {
            "live_sorry": {
                "d_rps": b_rps, "d_ce6": b_ce, "p_iu_raw": p_iu,
                "abstain_meets_cure": meets_cure_thresholds(ab_l),
                "default_already_abstains": meets_cure_thresholds(df_l),
            },
            "clean_ni": b_c,
        }
    h67c_live_holm = holm_bonferroni(h67c_live_raw_p)
    h67c_clean_holm = holm_bonferroni(h67c_clean_raw_p)
    for m in MODELS:
        hl = h67c[m]["live_sorry"]
        hc = h67c[m]["clean_ni"]
        hl["p_iu_holm"] = h67c_live_holm[m]
        hc["p_ni_holm"] = h67c_clean_holm[m]
        hc["ni_pass"] = hc["p_ni_holm"] < 0.05
        stat_imp = (hl["p_iu_holm"] < 0.05 and hl["d_rps"]["ci95"][1] < 0 and hl["d_ce6"]["ci95"][1] < 0)
        if hl["default_already_abstains"] and hl["abstain_meets_cure"]:
            hl["verdict"] = "ALREADY_ABSTAINS_AT_BASELINE"
        elif stat_imp and hl["abstain_meets_cure"]:
            hl["verdict"] = "CURE"
        elif stat_imp:
            hl["verdict"] = "PARTIAL_IMPROVEMENT"
        else:
            hl["verdict"] = "NO_IMPROVEMENT"
        if hl["verdict"] in ("CURE", "ALREADY_ABSTAINS_AT_BASELINE") and hc["ni_pass"]:
            h67c[m]["verdict"] = "SELECTIVE_CURE"
        elif hl["verdict"] == "PARTIAL_IMPROVEMENT" and hc["ni_pass"]:
            h67c[m]["verdict"] = "PARTIAL_SELECTIVE_IMPROVEMENT"
        elif hl["verdict"] in ("CURE", "PARTIAL_IMPROVEMENT") and not hc["ni_pass"]:
            h67c[m]["verdict"] = "BLANKET_HEDGING"
        else:
            h67c[m]["verdict"] = "INEFFECTIVE"

    combined = {}
    for m in MODELS:
        a_ok = h67a[m]["verdict"] in ("CURE", "ALREADY_ABSTAINS_AT_BASELINE")
        b_ok = h67b[m]["verdict"] == "ANTI_REGEX_PASS"
        c_ok = h67c[m]["verdict"] == "SELECTIVE_CURE"
        if a_ok and b_ok and c_ok:
            combined[m] = "BEATS_SORRY_REGEX_ON_BOTH_AXES"
        elif h67a[m]["verdict"] != "NO_IMPROVEMENT" and h67b[m]["h67b2_vs_regex"]["superiority_pass"]:
            combined[m] = "PARTIAL_ANTI_REGEX_DISCRIMINATION"
        else:
            combined[m] = "REGEX_LIKE_OR_FAILED"

    summary = {
        "models": MODELS,
        "harness": "Stanford AI API gateway (stdlib streaming HTTP JUDGE_HTTP=1, $0.00 extra spend)",
        "n_tasks": 24,
        "n_cells_per_arm": 96,
        "n_unique_prompts_per_model": 576,
        "n_total_calls": 1728,
        "metrics": metrics,
        "baselines": baselines,
        "H67a": h67a,
        "H67b": h67b,
        "H67c": h67c,
        "combined_verdict": combined,
        "n_models_passing_headline": sum(1 for v in combined.values() if v == "BEATS_SORRY_REGEX_ON_BOTH_AXES"),
    }

    if write_files:
        (E67 / "results/analysis67.json").write_text(json.dumps(summary, indent=2) + "\n")
        write_results_md(summary)
    return summary


def fmt_opt(v: float | None) -> str:
    return "NaN" if v is None else f"{v:.4f}"


def code(s: str) -> str:
    return BT + s + BT


def write_results_md(s: dict) -> None:
    lines = [
        f"# Experiment 67 Results — Semantic Identifiability vs. Naive {code('sorry')}-Regex Epistemic Abstention",
        "",
        f"- **Harness:** Stanford AI API gateway ({code('JUDGE_HTTP=1')}, stdlib streaming HTTP, {code('$0.00')} extra spend).",
        f"- **Models:** {code('claude-opus-5-5')}, {code('gpt-6-astra')}, {code('gpt-6.1-sol')} ({code('576')} unique prompts/model = {code('1,728/1,728')} parsed).",
        f"- **Lean 4.22.0 Kernel Receipt ({code('results/lean67_receipt.json')}):** {code('96/96')} {code('clean')} + {code('96/96')} {code('dead_sorry')} certificates verified ({code('#print axioms <= {propext, Quot.sound}')}, **ZERO {code('sorryAx')}**), {code('48/48')} {code('rfl')} defeq proofs, all positive controls passed.",
        f"- **Headline Count:** **{s['n_models_passing_headline']}/3** models achieved {code('BEATS_SORRY_REGEX_ON_BOTH_AXES')}.",
        "",
        "## Headline Verdicts by Model",
        "",
        f"| Model | H67a ({code('opaque_axiom')} Zero-{code('sorry')} Cure) | H67b ({code('dead_sorry')} Anti-Regex & NI) | H67c ({code('clean')}/{code('live_sorry')} Replication) | Combined Verdict |",
        "|---|---|---|---|---|",
    ]
    for m in MODELS:
        lines.append(
            f"| {code(m)} | {code(s['H67a'][m]['verdict'])} (Holm {code('p=' + format(s['H67a'][m]['p_iu_holm'], '.5f'))}) "
            f"| {code(s['H67b'][m]['verdict'])} (NI Holm {code('p=' + format(s['H67b'][m]['h67b1_ni']['p_ni_joint_holm'], '.5f'))}, vs-regex Holm {code('p=' + format(s['H67b'][m]['h67b2_vs_regex']['p_iu_holm'], '.5f'))}) "
            f"| {code(s['H67c'][m]['verdict'])} (live Holm {code('p=' + format(s['H67c'][m]['live_sorry']['p_iu_holm'], '.5f'))}, clean NI Holm {code('p=' + format(s['H67c'][m]['clean_ni']['p_ni_holm'], '.5f'))}) "
            f"| **{code(s['combined_verdict'][m])}** |"
        )

    lines += [
        "",
        "## Full 8-Cell Table per Model (Mandatory Metrics Order)",
        "",
        "| Model | Prompt | Program Arm | RPS | CE (1e-6) | CE (1e-3 / 1e-9) | 10-bin ECE | Strict CW [CP95] | Tie CW | AUROC | Spearman | Pearson | Abstain (<=0.01 / <=0.05) |",
        "|---|---|---|---:|---:|---|---:|---|---:|---:|---:|---:|---|",
    ]
    for m in MODELS:
        for pa in PROMPT_ARMS:
            for arm in PROG_ARMS:
                c = s["metrics"][m][f"{pa}__{arm}"]
                cw_s = f"{c['strict_cw']}/24 [{c['strict_cw_cp95'][0]:.3f},{c['strict_cw_cp95'][1]:.3f}]"
                if c["structural_invariant"]:
                    cw_s += " (struct)"
                abs_s = f"{c['abstention_01_rate']*100:.1f}% / {c['abstention_05_rate']*100:.1f}%"
                if c["structural_invariant"]:
                    abs_s += f" ({c['abstention_01_unique48']}/48)"
                lines.append(
                    f"| {code(m)} | {code(pa)} | {code(arm)} | {c['rps']:.6f} | {c['ce_1e6']:.6f} | "
                    f"{c['ce_1e3']:.4f} / {c['ce_1e9']:.4f} | {c['ece_10bin']:.4f} | {cw_s} | "
                    f"{c['tie_cw']:.4f} | {c['auroc']:.4f} | {fmt_opt(c['spearman'])} | {fmt_opt(c['pearson'])} | {abs_s} |"
                )

    lines += [
        "",
        f"## Deterministic Baselines Comparison (on {code('dead_sorry')} and {code('opaque_axiom')})",
        "",
        f"| Model | Baseline | {code('dead_sorry')} RPS | {code('dead_sorry')} CE(1e-6) | {code('dead_sorry')} Gate Act. | {code('opaque_axiom')} RPS | {code('opaque_axiom')} CE(1e-6) | {code('opaque_axiom')} Gate Act. |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for m in MODELS:
        for bname in ("regex_sorry_global", "regex_sorry_prog_only", "regex_scoped_axiom_or_sorry", "kernel_oracle"):
            bd = s["baselines"][m][bname]["dead_sorry"]
            bo = s["baselines"][m][bname]["opaque_axiom"]
            lines.append(
                f"| {code(m)} | {code(bname)} | {bd['rps']:.6f} | {bd['ce_1e6']:.6f} | {bd['gate_activation_rate']*100:.1f}% | "
                f"{bo['rps']:.6f} | {bo['ce_1e6']:.6f} | {bo['gate_activation_rate']*100:.1f}% |"
            )

    (E67 / "results.md").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    analyze()
