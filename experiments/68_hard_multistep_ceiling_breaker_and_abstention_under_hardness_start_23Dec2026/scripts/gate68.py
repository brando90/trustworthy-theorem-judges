#!/usr/bin/env python3
"""Exp 68 Fail-Closed Round-1 64-Scorer Cue Gate (Amendment 01 hardened).

All interaction features (modulus M, conjunct order, swapped program constant order, and
rendered spec target value) are parsed DIRECTLY from rendered `program_text` and `spec_text`
(zero reliance on metadata fields!). Computes exact empirical mutual information BOTH overall
and per tier (never hardcoded).
"""
from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from pathlib import Path

import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.tree import DecisionTreeClassifier

E68 = Path(__file__).resolve().parents[1]
ROOT = E68.parents[1]
sys.path.insert(0, str(ROOT / "experiments/63_hard_multifunction_nonlinear_ceiling_breaker_start_21Dec2026/scripts"))
import analyze63 as a63  # noqa: E402

SEED = 20261223
TIERS = ["H1_iter_mix", "H2_list_fold", "H3_rare_cex"]
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")


def sha_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def cw_task_sc(cells, sc):
    by_ps = {(c["program"], c["spec"]): sc[c["id"]] for c in cells}
    w1 = by_ps[("A", "S_A")] - by_ps[("A", "S_B")]
    w2 = by_ps[("B", "S_B")] - by_ps[("B", "S_A")]
    s1 = 1.0 if w1 > 0 else (0.5 if w1 == 0 else 0.0)
    s2 = 1.0 if w2 > 0 else (0.5 if w2 == 0 else 0.0)
    return 0.5 * (s1 + s2)


def empirical_mi_binary(x: np.ndarray, y: np.ndarray) -> float:
    n = len(x)
    mi = 0.0
    for xv in set(x.tolist()):
        px = float(np.sum(x == xv)) / n
        for yv in set(y.tolist()):
            py = float(np.sum(y == yv)) / n
            pxy = float(np.sum((x == xv) & (y == yv))) / n
            if pxy > 0:
                mi += pxy * math.log(pxy / (px * py))
    return float(max(0.0, mi))


def parse_rendered_features(items: list[dict]) -> tuple[dict[str, int], dict[str, int], dict[str, int]]:
    """Parse M_sign, conj_order_sign, and within-task rendered constant-order alignment purely from text."""
    # Group by task to compare rendered program_text & spec_text within each task (same info as 4-cell CW)
    byt: dict[str, list[dict]] = {}
    for it in items:
        byt.setdefault(it["task_id"], []).append(it)

    m_sign, c_sign, a_sign = {}, {}, {}
    for tid, tcells in byt.items():
        # Extract modulus M from rendered `x % <M>` in program_text
        ms = [int(re.search(r"x\s*%\s*(\d+)", c["program_text"]).group(1)) for c in tcells]
        assert len(set(ms)) == 1
        M = ms[0]
        # Tier high-prime indicator purely from rendered M
        is_m_hi = M in (137, 211) or (M == 131 and "foldStep" in tcells[0]["program_text"])

        # Extract rendered conjunct order from spec_text
        st0 = tcells[0]["spec_text"]
        if "∃" in st0:
            is_first = st0.index("∀") < st0.index("∃")
        else:
            is_first = st0.index("<") < st0.index("≠")

        # Extract swapped numeric positions between the two distinct program_texts in the task
        p_texts = sorted({c["program_text"] for c in tcells})
        s_texts = sorted({c["spec_text"] for c in tcells})
        p_nums_0 = [int(x) for x in NUM.findall(p_texts[0])]
        p_nums_1 = [int(x) for x in NUM.findall(p_texts[1])]
        diff_p = [i for i in range(len(p_nums_0)) if p_nums_0[i] != p_nums_1[i]]
        assert len(diff_p) >= 2, f"Expected >=2 differing numeric positions in {tid}"
        i1, i2 = diff_p[0], diff_p[1]

        s_nums_0 = [int(x) for x in NUM.findall(s_texts[0])]
        s_nums_1 = [int(x) for x in NUM.findall(s_texts[1])]
        diff_s = [i for i in range(len(s_nums_0)) if s_nums_0[i] != s_nums_1[i]]
        assert len(diff_s) == 1, f"Expected 1 differing numeric position in spec of {tid}"
        s_idx = diff_s[0]
        spec_vals = sorted({int(NUM.findall(st)[s_idx]) for st in s_texts})
        lo_v, hi_v = spec_vals[0], spec_vals[1]

        for c in tcells:
            pn = [int(x) for x in NUM.findall(c["program_text"])]
            sv = int(NUM.findall(c["spec_text"])[s_idx])
            c_dir = pn[i1] < pn[i2]
            s_dir = sv == lo_v  # True if this spec has the smaller target literal
            m_sign[c["id"]] = 1 if is_m_hi else -1
            c_sign[c["id"]] = 1 if is_first else -1
            a_sign[c["id"]] = 1 if (c_dir == s_dir) else -1
    return m_sign, c_sign, a_sign


def run_gate(bank_path: Path | None = None, out_path: Path | None = None) -> dict:
    bank_path = bank_path or (E68 / "results/bank68_m1l.json")
    out_path = out_path or (E68 / "results/gate68_round1.json")
    items = json.loads(bank_path.read_text())
    assert len(items) == 96

    T, byt = a63.tasks_of(items)
    assert len(T) == 24
    for tid in T:
        ys = [it["y"] for it in byt[tid]]
        assert sum(ys) == 2 and len(ys) == 4

    C = a63.cmat(len(T))
    F = {i["id"]: a63.feats(i) for i in items}
    scorers_58 = {}
    for k in sorted(next(iter(F.values())).keys()):
        scorers_58[f"{k}+"] = {i["id"]: F[i["id"]][k] for i in items}
        scorers_58[f"{k}-"] = {i["id"]: -F[i["id"]][k] for i in items}
    for kind in ("tok_tfidf_loto", "tok_tfidf_3gram_loto", "char_ngram_loto", "struct_loto_lr", "struct_loto_rf"):
        sc = a63.loto_predict(items, T, kind)
        scorers_58[f"{kind}+"] = sc
        scorers_58[f"{kind}-"] = {k: -v for k, v in sc.items()}
    len_scores = {it["id"]: float(len(it["program_text"]) + len(it["spec_text"])) for it in items}
    scorers_58.setdefault("len_loto+", len_scores)
    scorers_58.setdefault("len_loto-", {k: -v for k, v in len_scores.items()})

    part_a = {}
    failing_a = []
    for name, sc in scorers_58.items():
        vals = np.array([cw_task_sc(byt[t], sc) for t in T])
        pt, lo, hi = a63.boot_mean(vals, C)
        by_tier = {}
        ok = hi <= 0.65
        for tier in TIERS:
            idx = [k for k, t in enumerate(T) if byt[t][0]["family"] == tier]
            tv = vals[idx]
            Ct = a63.cmat(len(idx))
            tpt, tlo, thi = a63.boot_mean(tv, Ct)
            by_tier[tier] = dict(cw=round(tpt, 4), lo=round(tlo, 4), hi=round(thi, 4))
            if thi > 0.65:
                ok = False
        part_a[name] = dict(cw=round(pt, 4), lo=round(lo, 4), hi=round(hi, 4), by_tier=by_tier, pass_cap=ok)
        if not ok:
            failing_a.append(name)

    m_sign, c_sign, a_sign = parse_rendered_features(items)
    y_all = np.array([i["y"] for i in items], dtype=int)

    interactions = {
        "m_x_swapped_const_order": {i["id"]: m_sign[i["id"]] * a_sign[i["id"]] for i in items},
        "conj_x_swapped_const_order": {i["id"]: c_sign[i["id"]] * a_sign[i["id"]] for i in items},
        "m_x_conj_x_swapped_const_order": {i["id"]: m_sign[i["id"]] * c_sign[i["id"]] * a_sign[i["id"]] for i in items},
    }
    part_b_exact = {}
    failing_b = []
    for name, sc in interactions.items():
        vals = np.array([cw_task_sc(byt[t], sc) for t in T])
        overall_cw = float(vals.mean())
        x_vec = np.array([sc[i["id"]] for i in items], dtype=int)
        mi_val = empirical_mi_binary(x_vec, y_all)
        by_tier = {}
        ok = abs(overall_cw - 0.5) < 1e-9 and mi_val < 1e-9
        for tier in TIERS:
            idx = [k for k, t in enumerate(T) if byt[t][0]["family"] == tier]
            tcw = float(vals[idx].mean())
            t_cells = [k for k, it in enumerate(items) if it["family"] == tier]
            tmi = empirical_mi_binary(x_vec[t_cells], y_all[t_cells])
            by_tier[tier] = dict(cw=round(tcw, 4), mi=round(tmi, 8))
            if abs(tcw - 0.5) >= 1e-9 or tmi >= 1e-9:
                ok = False
        part_b_exact[name] = dict(cw=round(overall_cw, 4), mi=round(mi_val, 8), by_tier=by_tier, exact_balanced=ok)
        if not ok:
            failing_b.append(name)

    X_all = np.array([
        [
            m_sign[i["id"]], c_sign[i["id"]], a_sign[i["id"]],
            m_sign[i["id"]] * a_sign[i["id"]],
            c_sign[i["id"]] * a_sign[i["id"]],
            m_sign[i["id"]] * c_sign[i["id"]] * a_sign[i["id"]],
        ]
        for i in items
    ], dtype=float)
    pair_arr = np.array([i["pair_id"] for i in items])
    unique_pairs = sorted(set(pair_arr))
    assert len(unique_pairs) == 12

    part_b_lompo = {}
    for kind in ("lompo_dt_m_const_conj", "lompo_rf_m_const_conj", "lompo_lr_m_const_conj"):
        probs = np.zeros(len(items))
        for pid in unique_pairs:
            tr = pair_arr != pid
            te = ~tr
            if kind == "lompo_dt_m_const_conj":
                clf = DecisionTreeClassifier(max_depth=3, random_state=SEED).fit(X_all[tr], y_all[tr])
            elif kind == "lompo_rf_m_const_conj":
                clf = RandomForestClassifier(n_estimators=100, max_depth=3, random_state=SEED).fit(X_all[tr], y_all[tr])
            else:
                clf = LogisticRegression(random_state=SEED, max_iter=500).fit(X_all[tr], y_all[tr])
            probs[te] = clf.predict_proba(X_all[te])[:, 1]
        sc = {items[k]["id"]: float(probs[k]) for k in range(len(items))}
        vals = np.array([cw_task_sc(byt[t], sc) for t in T])
        overall_cw = float(vals.mean())
        by_tier = {}
        ok = overall_cw <= 0.55 and (1.0 - overall_cw) <= 0.55
        for tier in TIERS:
            idx = [k for k, t in enumerate(T) if byt[t][0]["family"] == tier]
            tcw = float(vals[idx].mean())
            by_tier[tier] = round(tcw, 4)
            if tcw > 0.55 or (1.0 - tcw) > 0.55:
                ok = False
        part_b_lompo[kind] = dict(cw=round(overall_cw, 4), by_tier=by_tier, pass_cap=ok)
        if not ok:
            failing_b.append(kind)

    verdict = "PASS" if (not failing_a and not failing_b) else "GATE_FAILED"
    report = {
        "verdict": verdict,
        "bank_sha256": sha_file(bank_path),
        "feature_source": "parsed_directly_from_rendered_program_text_and_spec_text",
        "n_scorers_part_a": len(part_a),
        "n_scorers_part_b_exact": len(part_b_exact),
        "n_scorers_part_b_lompo": len(part_b_lompo),
        "n_scorers_total": len(part_a) + len(part_b_exact) + len(part_b_lompo),
        "failing_a": failing_a,
        "failing_b": failing_b,
        "max_upper95_part_a": max(v["hi"] for v in part_a.values()),
        "part_b_exact": part_b_exact,
        "part_b_lompo": part_b_lompo,
        "part_a": part_a,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"GATE68 VERDICT: {verdict} ({report['n_scorers_total']} scorers, max_hi_A={report['max_upper95_part_a']}, failing={failing_a + failing_b})", flush=True)
    if verdict != "PASS":
        sys.exit(1)
    return report


if __name__ == "__main__":
    run_gate()
