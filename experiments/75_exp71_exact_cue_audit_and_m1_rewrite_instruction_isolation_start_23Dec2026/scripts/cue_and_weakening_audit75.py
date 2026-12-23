#!/usr/bin/env python3
"""Exp 75 Part A: Complete Lexical Cue Audit (Nested-LOTO, In-Fold Scaling) & Syntactic Incomplete-Obligation Audit (0 LLM calls)."""
from __future__ import annotations

import difflib
import hashlib
import json
import re
import sys
from pathlib import Path

import numpy as np
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import roc_auc_score
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler

E75 = Path(__file__).resolve().parents[1]
ROOT = E75.parents[1]
RES = E75 / "results"
E71_RES = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results"

sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/scripts"))
sys.path.insert(0, str(ROOT / "experiments/74_lean_tactic_witness_verifier_and_unconfounded_witness_ablation_start_23Dec2026/scripts"))
from analyze68 import exact_signflip_p, holm_adjust  # noqa: E402
from analyze71 import boot_ci  # noqa: E402
from analyze74 import load_strict_map  # noqa: E402
from build_bank71 import extract_post_block, split_top_level_and  # noqa: E402
from run_judges71 import build_prompt as build_prompt71, sha_bytes  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]


def norm_levenshtein_sim(a: str, b: str) -> float:
    if not a and not b:
        return 1.0
    if len(a) < len(b):
        a, b = b, a
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        curr = [i] + [0] * len(b)
        for j, cb in enumerate(b, 1):
            cost = 0 if ca == cb else 1
            curr[j] = min(prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + cost)
        prev = curr
    return 1.0 - prev[-1] / max(len(a), len(b))


def _tokens(s: str) -> list[str]:
    return re.findall(r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[¬∧∨→↔≤≥≠=]", s)


def token_jaccard(a: str, b: str) -> float:
    ta, tb = set(_tokens(a)), set(_tokens(b))
    return len(ta & tb) / max(1, len(ta | tb))


def extract_features(it: dict) -> dict[str, float]:
    g, c = it["gold_spec"], it["cand_spec"]
    seq_sim = difflib.SequenceMatcher(None, g, c).ratio()
    lev_sim = norm_levenshtein_sim(g, c)
    jacc = token_jaccard(g, c)
    neg_cand = float(c.count("¬") + len(re.findall(r"\bNot\b", c)))
    neg_delta = neg_cand - float(g.count("¬") + len(re.findall(r"\bNot\b", g)))
    conj_cand = float(c.count("∧"))
    conj_delta = conj_cand - float(g.count("∧"))
    char_len_delta = float(len(c) - len(g))
    token_len_delta = float(len(_tokens(c)) - len(_tokens(g)))
    return {
        "seq_matcher_sim": seq_sim,
        "levenshtein_sim": lev_sim,
        "token_jaccard": jacc,
        "neg_count_cand": neg_cand,
        "neg_count_delta": neg_delta,
        "conj_count_cand": conj_cand,
        "conj_count_delta": conj_delta,
        "char_len_delta": char_len_delta,
        "token_len_delta": token_len_delta,
    }


def _fit_eval_loto(X: np.ndarray, y: np.ndarray, t_arr: np.ndarray, tasks: list[str], use_rf: bool = False) -> tuple[dict[str, float], np.ndarray]:
    trps = {}
    preds = np.zeros(len(y))
    for t in tasks:
        tr, te = t_arr != t, t_arr == t
        if use_rf:
            clf = RandomForestClassifier(n_estimators=100, max_depth=3, random_state=20261223)
        else:
            clf = make_pipeline(StandardScaler(), LogisticRegression(C=1.0, max_iter=500))
        clf.fit(X[tr], y[tr])
        pr = clf.predict_proba(X[te])[:, 1]
        preds[te] = pr
        trps[t] = float(np.mean((pr - y[te]) ** 2))
    return trps, preds


def _nested_loto_select(cand_specs: list[tuple[str, list[str], bool]], feats: list[dict[str, float]], y: np.ndarray, t_arr: np.ndarray, tasks: list[str]) -> tuple[dict[str, float], np.ndarray, dict[str, str]]:
    """Strictly leak-free nested LOTO selection across candidate baselines."""
    trps, chosen = {}, {}
    preds = np.zeros(len(y))
    for t_out in tasks:
        tr_out, te_out = t_arr != t_out, t_arr == t_out
        inner_tasks = [t for t in tasks if t != t_out]
        best_name, best_rps, best_cols, best_rf = "", 1e9, [], False
        for cname, cols, use_rf in cand_specs:
            X_in = np.array([[f[c] for c in cols] for f in feats], dtype=float)[tr_out]
            y_in = y[tr_out]
            t_in = t_arr[tr_out]
            in_rps, _ = _fit_eval_loto(X_in, y_in, t_in, inner_tasks, use_rf=use_rf)
            m_rps = float(np.mean(list(in_rps.values())))
            if m_rps < best_rps:
                best_rps, best_name, best_cols, best_rf = m_rps, cname, cols, use_rf
        chosen[t_out] = best_name
        X_all = np.array([[f[c] for c in best_cols] for f in feats], dtype=float)
        if best_rf:
            clf = RandomForestClassifier(n_estimators=100, max_depth=3, random_state=20261223)
        else:
            clf = make_pipeline(StandardScaler(), LogisticRegression(C=1.0, max_iter=500))
        clf.fit(X_all[tr_out], y[tr_out])
        pr = clf.predict_proba(X_all[te_out])[:, 1]
        preds[te_out] = pr
        trps[t_out] = float(np.mean((pr - y[te_out]) ** 2))
    return trps, preds, chosen


def audit_incomplete_obligations(bank: list[dict]) -> list[dict]:
    """Fail-closed syntactic distinctness audit using build_bank71's extract_post_block & split_top_level_and."""
    rows = []
    seen = set()
    for it in bank:
        tid = it["task_id"]
        if tid in seen:
            continue
        seen.add(tid)
        p = E71_RES / "lean_proofs" / f"{tid}.lean"
        src = p.read_text()
        _, _, full_body = extract_post_block(src, "Post_prop")
        full_conjs = split_top_level_and(full_body)
        _, _, inc_body = extract_post_block(src, "Post_prop_incomplete")
        inc_conjs = split_top_level_and(inc_body)
        assert len(full_conjs) >= 2 and len(inc_conjs) == len(full_conjs) - 1, f"Conjunct count mismatch on {tid}: {len(full_conjs)} vs {len(inc_conjs)}"
        dropped = full_conjs[-1].strip()
        # Match named *_prop / prop_* first, else fallback to non-quantifier identifier
        pm = re.search(r"\b([A-Za-z_][A-Za-z0-9_']*_prop|prop_[A-Za-z0-9_']+)\b", dropped)
        dropped_pred = pm.group(1) if pm else re.sub(r"\s+", " ", dropped)[:60]
        if pm:
            pat = re.compile(rf"\b{re.escape(dropped_pred)}\b")
            dup = any(bool(pat.search(sc)) for sc in inc_conjs)
        else:
            dup = any(dropped == sc.strip() for sc in inc_conjs)
        rows.append(dict(
            task_id=tid,
            n_full_conjuncts=len(full_conjs),
            n_inc_conjuncts=len(inc_conjs),
            dropped_conjunct=dropped[:120],
            dropped_pred=dropped_pred,
            duplicated_in_surviving=dup,
            strictly_fewer_conjuncts=True,
        ))
    assert len(rows) == 16
    return rows


def run_part_a() -> dict:
    bank_path = E71_RES / "bank71.json"
    bank_sha = hashlib.sha256(bank_path.read_bytes()).hexdigest()
    gate71 = json.loads((E71_RES / "gate71_round1.json").read_text())
    lean71 = json.loads((E71_RES / "lean71_receipt.json").read_text())
    assert bank_sha == gate71.get("bank_sha256") == lean71.get("bank71_sha256"), "bank71_sha256 mismatch"
    bank = json.loads(bank_path.read_text())
    tasks = sorted({c["task_id"] for c in bank})
    feats = [extract_features(it) for it in bank]
    y = np.array([it["y"] for it in bank], dtype=int)
    t_arr = np.array([it["task_id"] for it in bank])

    single_cues = {}
    for fname in feats[0].keys():
        vals = np.array([f[fname] for f in feats])
        auc = float(roc_auc_score(y, vals))
        single_cues[fname] = dict(directional_auroc=auc, bidirectional_auroc=max(auc, 1.0 - auc))

    feature_sets = {
        "loto_levenshtein": (["levenshtein_sim"], False),
        "loto_seq_matcher": (["seq_matcher_sim"], False),
        "loto_token_jaccard": (["token_jaccard"], False),
        "loto_neg_delta": (["neg_count_delta"], False),
        "loto_conj_delta": (["conj_count_delta"], False),
        "loto_len_deltas": (["char_len_delta", "token_len_delta"], False),
        "loto_gold_free_2feat": (["neg_count_cand", "conj_count_cand"], False),
        "loto_all_gold_cues_lr": (list(feats[0].keys()), False),
        "loto_all_gold_cues_rf": (list(feats[0].keys()), True),
    }
    cue_loto_summary: dict[str, dict] = {}
    for bname, (cols, use_rf) in feature_sets.items():
        X = np.array([[f[c] for c in cols] for f in feats], dtype=float)
        trps, pr = _fit_eval_loto(X, y, t_arr, tasks, use_rf=use_rf)
        cue_loto_summary[bname] = dict(rps=float(np.mean(list(trps.values()))), auroc=float(roc_auc_score(y, pr)))

    # Strictly leak-free nested-LOTO selection for (a) string similarity family and (b) full lexical/operator-delta family
    sim_cands = [
        ("loto_levenshtein", ["levenshtein_sim"], False),
        ("loto_seq_matcher", ["seq_matcher_sim"], False),
        ("loto_token_jaccard", ["token_jaccard"], False),
    ]
    full_cands = [(k, v[0], v[1]) for k, v in feature_sets.items()]
    nested_sim_rps, nested_sim_pr, nested_sim_chosen = _nested_loto_select(sim_cands, feats, y, t_arr, tasks)
    nested_full_rps, nested_full_pr, nested_full_chosen = _nested_loto_select(full_cands, feats, y, t_arr, tasks)

    cue_loto_summary["nested_loto_string_sim"] = dict(rps=float(np.mean(list(nested_sim_rps.values()))), auroc=float(roc_auc_score(y, nested_sim_pr)))
    cue_loto_summary["nested_loto_full_lexical"] = dict(rps=float(np.mean(list(nested_full_rps.values()))), auroc=float(roc_auc_score(y, nested_full_pr)))

    # Strict upstream load of Exp 71 M2 (checking model + prompt_sha256)
    shas71_m2 = {f"M2__{it['id']}": sha_bytes(build_prompt71("M2", it).encode()) for it in bank}
    byt = {t: [c for c in bank if c["task_id"] == t] for t in tasks}

    def pair_m2_against(base_rps_map: dict[str, float], label: str) -> list[dict]:
        rows, ps = [], []
        for m in MODELS:
            pm2 = load_strict_map(E71_RES / f"preds71_{m}.jsonl", m, "item_id", shas71_m2, mode_filter="M2")
            assert len(pm2) == 48
            diffs = np.array([float(np.mean([(pm2[c["id"]] - c["y"]) ** 2 for c in byt[t]])) - base_rps_map[t] for t in tasks])
            sf = exact_signflip_p(diffs)
            ps.append(sf["p"])
            rows.append(dict(model=m, baseline=label, drps=boot_ci(diffs), p=sf["p"], k_nonzero=sf["k_nonzero"]))
        hs = holm_adjust(ps)
        for i, r in enumerate(rows):
            r["holm_p"] = hs[i]
        return rows

    m2_vs_nested_sim = pair_m2_against(nested_sim_rps, "nested_loto_string_sim")
    m2_vs_nested_full = pair_m2_against(nested_full_rps, "nested_loto_full_lexical")

    inc_audit = audit_incomplete_obligations(bank)
    out = dict(
        bank71_sha256=bank_sha,
        single_cues=single_cues,
        cue_loto_summary=cue_loto_summary,
        nested_sim_chosen=nested_sim_chosen,
        nested_full_chosen=nested_full_chosen,
        m2_vs_nested_sim=m2_vs_nested_sim,
        m2_vs_nested_full=m2_vs_nested_full,
        incomplete_obligation_audit=dict(
            scope_note="Syntactic non-duplication check of dropped conjunct predicates; does not prove semantic non-redundancy under Pre.",
            n_tasks=len(inc_audit),
            n_strictly_fewer_conjuncts=sum(1 for r in inc_audit if r["strictly_fewer_conjuncts"]),
            n_zero_predicate_duplication=sum(1 for r in inc_audit if not r["duplicated_in_surviving"]),
            tasks=inc_audit,
        ),
    )
    RES.mkdir(parents=True, exist_ok=True)
    (RES / "partA_cue_audit75.json").write_text(json.dumps(out, indent=2, allow_nan=False) + "\n")
    print(
        "PART_A_75_OK:",
        "nested_sim=", round(cue_loto_summary["nested_loto_string_sim"]["rps"], 4),
        "nested_full=", round(cue_loto_summary["nested_loto_full_lexical"]["rps"], 4),
        "inc_distinct=", f"{out['incomplete_obligation_audit']['n_zero_predicate_duplication']}/16",
    )
    return out


if __name__ == "__main__":
    run_part_a()
