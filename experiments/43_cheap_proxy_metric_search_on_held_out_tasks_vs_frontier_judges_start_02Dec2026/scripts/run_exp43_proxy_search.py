#!/usr/bin/env python3
"""Experiment 43: Cheap proxy-metric search vs constant baselines and frontier judges.

Extracts deterministic zero-LLM syntactic, structural, and strong-tests-style Lean heuristics
across all 175 artifacts (verified 175/175 by SHA-256 against input_hash_audit_11-26-2026.json),
maps pre-registered candidate proxy sets (C1..C12 + P0) to 6-class probability distributions,
selects strictly on validation tasks (exp27_split: 20 train -> 10 val -> 20 test, plus 50-task
cv5_fold nested OOF), and scores once on test tasks against constant baselines and frontier
LLM judges (F8, H4_3fam, candidate-fsc-v1, FG8_3fam_struct) under RPS, CE, and TVD.

CPU only ("no model, python on skampere1"), $0.00 spend, 0 model calls, no DT, not Lean-checked proofs.
Diagnostic, not confirmation.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import re
import sys
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
ROOT = EXP_DIR.parents[1]

# A clean, pinned VeriBench export can also be used outside SNAP.
VB100_DIR = Path(os.environ.get(
    "TTJ_VB100_DIR",
    "/lfs/skampere1/0/brando9/vb100/experiments/100_karpathy_recipe_tc_judge_search_human_train_val_test",
))
EXP09_DIR = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026"
EXP28_DIR = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29_DIR = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP34_DIR = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"

sys.path.insert(0, str(EXP29_DIR / "scripts"))
from lib29 import F8_FEATURES, Ordinal, ce, marginal, rps, smooth, tvd  # noqa: E402

SEED = 20261127
DRAWS = 10000
SCORES = np.arange(6, dtype=np.float64)

PINNED_FILES = {
    "artifacts_445": (
        EXP29_DIR / "data_11-27-2026/artifacts_11-27-2026.csv",
        "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e",
    ),
    "structural_features_28": (
        EXP28_DIR / "data_11-26-2026/structural_features_11-26-2026.csv",
        "d5592f66cdd5a304b83d216846a2400262b6e7aecdbec1c5ab05c0c0b25d530b",
    ),
    "input_hash_audit_28": (
        EXP28_DIR / "results/input_hash_audit_11-26-2026.json",
        "74acc081dbf5301f204e2bfec6bae2623b8ed8cc07cc6bff35c7d65c7b5edf24",
    ),
    "a1_item_map": (
        EXP09_DIR / "ratings/Brando_Miranda__native_main_A1.csv",
        "173e956e6702b32491188e29d5ab7c30c6c6d011aa325a3b6e70ccac64308be8",
    ),
    "candidate_fsc_v1_preds": (
        EXP29_DIR / "candidate_judge_v1/per_artifact_predictions.csv",
        "a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8",
    ),
    "phase0_oof_forecasts": (
        EXP34_DIR / "results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv",
        "dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98",
    ),
    "vb100_items_jsonl": (
        VB100_DIR / "inputs/items.jsonl",
        "ad9ed552fc2ffac6328e6010bf6be82215dd74f1eddd791622d433126877a96c",
    ),
}

DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+"
)
SPEC_STRENGTH_RE = re.compile(
    r"(?:∀|\bforall\b|→|->|↔|<->|≤|<=|≥|>=|≠|!=|∈|\bSorted\b|\bPerm\b|\bPairwise\b|\bNodup\b)"
)
VACUOUS_TRUE_STMT_RE = re.compile(r":\s*True\s*$")
EXEC_TEST_RE = re.compile(r"(?:#guard\b|#eval\b|\bdecide\b|\bexample\b|\bassert!\b)")

CANDIDATE_FEATURE_SETS: dict[str, list[str]] = {
    "C1_thm_ratio": ["thm_ratio"],
    "C2_excess_thm_log": ["excess_thm_log"],
    "C3_ident_jaccard": ["ident_jaccard"],
    "C4_edit_similarity": ["edit_similarity"],
    "C5_proved_non_sorry_ratio": ["proved_non_sorry_ratio"],
    "C6_spec_strength_ratio": ["spec_strength_ratio"],
    "C7_exec_test_log": ["exec_test_log"],
    "C8_rubric_heuristic": ["rubric_heuristic_0_5"],
    "C9_struct4": ["thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity"],
    "C10_strong_tests4": [
        "proved_non_sorry_ratio",
        "spec_strength_ratio",
        "exec_test_log",
        "rubric_heuristic_0_5",
    ],
    "C11_cov_plus_strength5": [
        "thm_ratio",
        "ident_jaccard",
        "stmt_seq_sim",
        "proved_non_sorry_ratio",
        "spec_strength_ratio",
    ],
    "C12_all9_cheap_proxies": [
        "thm_ratio",
        "excess_thm_log",
        "ident_jaccard",
        "edit_similarity",
        "stmt_seq_sim",
        "proved_non_sorry_ratio",
        "spec_strength_ratio",
        "exec_test_log",
        "rubric_heuristic_0_5",
    ],
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_pins() -> dict[str, str]:
    verified = {}
    for k, (path, exp_h) in PINNED_FILES.items():
        act = sha256_file(path)
        if act != exp_h:
            raise RuntimeError(f"SHA-256 mismatch on {k}: expected {exp_h}, got {act}")
        verified[k] = act
    return verified


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)
    return re.sub(r"--[^\n]*", " ", src)


def extract_statements(src: str) -> list[str]:
    clean = strip_comments(src)
    out = []
    for m in DECL_RE.finditer(clean):
        j, depth = m.start(), 0
        while j < len(clean):
            ch = clean[j]
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩":
                depth = max(0, depth - 1)
            elif depth == 0 and clean.startswith(":=", j):
                break
            elif depth == 0 and ch == "\n" and re.match(r"\n[ \t]*\|", clean[j:]):
                break
            j += 1
        out.append(" ".join(clean[m.start() : j].split()))
    return out


def extract_strong_test_heuristics(
    gold_text: str,
    cand_text: str,
    n_gold: int,
    n_cand: int,
    cand_sorry: int,
    thm_ratio: float,
    ident_jaccard: float,
) -> dict[str, float]:
    gold_stmts = extract_statements(gold_text)
    cand_stmts = extract_statements(cand_text)
    cand_clean = strip_comments(cand_text)

    proved_non_sorry = max(0, n_cand - cand_sorry)
    proved_non_sorry_ratio = min(1.0, proved_non_sorry / max(1, n_gold))

    gold_q_tokens = len(SPEC_STRENGTH_RE.findall(" ".join(gold_stmts)))
    cand_q_tokens = len(SPEC_STRENGTH_RE.findall(" ".join(cand_stmts)))
    if len(cand_stmts) == 0:
        vacuous_share = 1.0
    else:
        n_vac = sum(1 for s in cand_stmts if VACUOUS_TRUE_STMT_RE.search(s) is not None)
        vacuous_share = n_vac / len(cand_stmts)
    spec_strength_ratio = min(1.0, (cand_q_tokens + 1.0) / (gold_q_tokens + 1.0)) * (1.0 - vacuous_share)

    exec_cnt = len(EXEC_TEST_RE.findall(cand_clean))
    exec_test_log = math.log1p(exec_cnt)

    spam_flag = 1.0 if n_cand > (2 * max(1, n_gold) + 5) else 0.0
    raw_h = (
        0.35 * thm_ratio
        + 0.25 * spec_strength_ratio
        + 0.20 * proved_non_sorry_ratio
        + 0.20 * ident_jaccard
        - 0.40 * spam_flag
    )
    rubric_heuristic_0_5 = 5.0 * min(1.0, max(0.0, raw_h))
    return {
        "proved_non_sorry_ratio": float(proved_non_sorry_ratio),
        "spec_strength_ratio": float(spec_strength_ratio),
        "exec_test_log": float(exec_test_log),
        "spam_flag": float(spam_flag),
        "rubric_heuristic_0_5": float(rubric_heuristic_0_5),
    }


def interp_score_0_5_to_pmf(scores_0_5: np.ndarray) -> np.ndarray:
    """Zero-parameter piecewise-linear probability mass function over {0..5}, smoothed at 1e-6."""
    s = np.clip(np.asarray(scores_0_5, dtype=np.float64), 0.0, 5.0)
    Q = np.zeros((len(s), 6), dtype=np.float64)
    lo = np.floor(s).astype(int)
    hi = np.minimum(5, lo + 1)
    frac = s - lo
    idx = np.arange(len(s))
    np.add.at(Q, (idx, lo), 1.0 - frac)
    np.add.at(Q, (idx, hi), frac)
    return smooth(Q)


def _ranks_tie_avg(x: np.ndarray) -> np.ndarray:
    n = len(x)
    order = np.argsort(x, kind="mergesort")
    xs = x[order]
    diff = np.empty(n + 1, dtype=bool)
    diff[0] = True
    diff[-1] = True
    if n > 1:
        diff[1:-1] = xs[1:] != xs[:-1]
    starts = np.flatnonzero(diff[:-1])
    ends = np.flatnonzero(diff[1:])
    avg_ranks = 0.5 * (starts + ends) + 1.0
    ranks = np.empty(n, dtype=np.float64)
    ranks[order] = np.repeat(avg_ranks, ends - starts + 1)
    return ranks


def pearson_safe(x: np.ndarray, y: np.ndarray) -> float:
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    if len(x) < 2:
        return float("nan")
    dx = x - x.mean()
    dy = y - y.mean()
    vx = float(dx @ dx)
    vy = float(dy @ dy)
    if vx <= 1e-24 * len(x) or vy <= 1e-24 * len(x):
        return float("nan")
    return float((dx @ dy) / np.sqrt(vx * vy))


def spearman_safe(x: np.ndarray, y: np.ndarray) -> float:
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    if len(x) < 2 or float(x.max() - x.min()) <= 1e-12 or float(y.max() - y.min()) <= 1e-12:
        return float("nan")
    return pearson_safe(_ranks_tie_avg(x), _ranks_tie_avg(y))


def load_and_extract_proxies() -> dict:
    with PINNED_FILES["artifacts_445"][0].open(newline="") as fh:
        rows = list(csv.DictReader(fh))
    if len(rows) != 175:
        raise RuntimeError(f"Expected 175 artifacts, got {len(rows)}")

    with PINNED_FILES["structural_features_28"][0].open(newline="") as fh2:
        sf_map = {r["item"]: r for r in csv.DictReader(fh2)}

    audit_items = {
        r["item"]: r
        for r in json.loads(PINNED_FILES["input_hash_audit_28"][0].read_text())["items"]
    }

    old_meta = {
        r["item"]: r
        for r in (json.loads(line) for line in PINNED_FILES["vb100_items_jsonl"][0].read_text().splitlines() if line.strip())
    }
    with PINNED_FILES["a1_item_map"][0].open(newline="") as fh3:
        new_map = {r["item_id"]: r for r in csv.DictReader(fh3)}

    n = len(rows)
    D: dict[str, object] = {
        "item": np.array([r["item"] for r in rows]),
        "task": np.array([r["task"] for r in rows]),
        "set": np.array([r["set"] for r in rows]),
        "split": np.array([r["split"] for r in rows]),
        "cv5_fold": np.array([int(r["cv5_fold"]) for r in rows]),
        "C": np.zeros((n, 6), dtype=np.float64),
        "P": np.zeros((n, 6), dtype=np.float64),
        "n": n,
    }
    for col in (
        "astra", "opus", "h3_score", "h3_expected",
        "h4_astra", "h4_argon", "h4_opus",
        "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity",
    ):
        D[col] = np.array([float(r[col]) for r in rows], dtype=np.float64)

    stmt_seq = np.zeros(n, dtype=np.float64)
    p_nonsorry = np.zeros(n, dtype=np.float64)
    p_strength = np.zeros(n, dtype=np.float64)
    p_exectest = np.zeros(n, dtype=np.float64)
    p_rubric = np.zeros(n, dtype=np.float64)

    exp09_main = EXP09_DIR / "rating_task_packet/main_rating_task"
    tot_r = 0
    for i, r in enumerate(rows):
        it = r["item"]
        rats = [int(x) for x in r["ratings_all"].split()]
        D["C"][i] = np.bincount(rats, minlength=6)
        D["P"][i] = D["C"][i] / D["C"][i].sum()
        tot_r += len(rats)

        sf = sf_map[it]
        stmt_seq[i] = float(sf["stmt_seq_sim"])

        if r["set"] == "old":
            om = old_meta[it]
            ref_b = (VB100_DIR / om["ref_ann_path"]).read_bytes()
            cand_b = (VB100_DIR / om["candidate_path"]).read_bytes()
        else:
            nm = new_map[it]
            ref_b = (exp09_main / nm["task_folder"] / "gold_lean/reference.lean").read_bytes()
            cand_b = (exp09_main / nm["candidate_file"]).read_bytes()

        # Byte-exact SHA-256 verification against input_hash_audit_11-26-2026.json
        au = audit_items[it]
        if hashlib.sha256(ref_b).hexdigest() != au["ref_sha256"] or hashlib.sha256(cand_b).hexdigest() != au["cand_sha256"]:
            raise RuntimeError(f"Lean source hash mismatch on {it}")

        h_feats = extract_strong_test_heuristics(
            gold_text=ref_b.decode("utf-8", "replace"),
            cand_text=cand_b.decode("utf-8", "replace"),
            n_gold=int(sf["n_gold_theorems"]),
            n_cand=int(sf["n_cand_theorems"]),
            cand_sorry=int(sf["cand_sorry_count"]),
            thm_ratio=float(sf["thm_ratio"]),
            ident_jaccard=float(sf["ident_jaccard"]),
        )
        p_nonsorry[i] = h_feats["proved_non_sorry_ratio"]
        p_strength[i] = h_feats["spec_strength_ratio"]
        p_exectest[i] = h_feats["exec_test_log"]
        p_rubric[i] = h_feats["rubric_heuristic_0_5"]

    if tot_r != 445:
        raise RuntimeError(f"Expected 445 ratings, got {tot_r}")

    D["stmt_seq_sim"] = stmt_seq
    D["proved_non_sorry_ratio"] = p_nonsorry
    D["spec_strength_ratio"] = p_strength
    D["exec_test_log"] = p_exectest
    D["rubric_heuristic_0_5"] = p_rubric
    return D


def better_val_record(a: dict, b: dict | None) -> bool:
    if b is None:
        return True
    ka = (
        a["val_rps"],
        a["val_ce"],
        a["alpha"],
        abs(math.log(a["temperature"])),
        a["mix"],
        a["n_features"],
        a["feature_set"],
        a["objective"],
    )
    kb = (
        b["val_rps"],
        b["val_ce"],
        b["alpha"],
        abs(math.log(b["temperature"])),
        b["mix"],
        b["n_features"],
        b["feature_set"],
        b["objective"],
    )
    return ka < kb


def select_on_train_val(D: dict, feature_sets: dict[str, list[str]], include_p0: bool = True) -> dict:
    """Fit strictly on 20 train tasks, score strictly on 10 validation tasks. Zero test access."""
    tr = np.where(D["split"] == "train")[0]
    va = np.where(D["split"] == "val")[0]
    P_va = D["P"][va]

    grid_rows = []
    best = None
    best_per_set: dict[str, dict] = {}

    if include_p0:
        q_va_p0 = interp_score_0_5_to_pmf(5.0 * D["thm_ratio"][va])
        rec_p0 = {
            "feature_set": "P0_raw_thm_ratio_interp",
            "features": ["thm_ratio"],
            "n_features": 1,
            "objective": "none_interp",
            "alpha": 0.0,
            "mix": 0.0,
            "temperature": 1.0,
            "optimizer_success": True,
            "val_rps": float(rps(P_va, q_va_p0).mean()),
            "val_ce": float(ce(P_va, q_va_p0).mean()),
            "val_tvd": float(tvd(P_va, q_va_p0).mean()),
        }
        grid_rows.append(rec_p0)
        best = rec_p0
        best_per_set["P0_raw_thm_ratio_interp"] = rec_p0

    for fs_name, cols in feature_sets.items():
        for obj in ("ce", "rps"):
            for alpha in (0.0, 0.1, 1.0, 10.0):
                for mix in (0.0, 0.25, 0.5):
                    model = Ordinal(cols, alpha=alpha, m=mix, objective=obj, const_mode="pooled").fit(D, tr)
                    for temp in (1.0, 1.5):
                        q_va = model.predict(D, va, temperature=temp)
                        rec = {
                            "feature_set": fs_name,
                            "features": list(cols),
                            "n_features": len(cols),
                            "objective": obj,
                            "alpha": alpha,
                            "mix": mix,
                            "temperature": temp,
                            "optimizer_success": bool(model.optimizer_success),
                            "val_rps": float(rps(P_va, q_va).mean()),
                            "val_ce": float(ce(P_va, q_va).mean()),
                            "val_tvd": float(tvd(P_va, q_va).mean()),
                        }
                        grid_rows.append(rec)
                        if rec["optimizer_success"]:
                            if better_val_record(rec, best):
                                best = rec
                            if better_val_record(rec, best_per_set.get(fs_name)):
                                best_per_set[fs_name] = rec

    if best is None:
        raise RuntimeError("No converged configuration found on validation")
    return {
        "n_candidates_evaluated": len(grid_rows),
        "selected_winner": best,
        "best_per_feature_set": best_per_set,
        "top10_validation_rows": sorted(grid_rows, key=lambda r: (not r["optimizer_success"], r["val_rps"], r["val_ce"]))[:10],
    }


def predict_from_selected_spec(D: dict, fit_idx: np.ndarray, eval_idx: np.ndarray, spec: dict) -> np.ndarray:
    if spec["feature_set"] == "P0_raw_thm_ratio_interp":
        return interp_score_0_5_to_pmf(5.0 * D["thm_ratio"][eval_idx])
    model = Ordinal(
        spec["features"],
        alpha=float(spec["alpha"]),
        m=float(spec["mix"]),
        objective=str(spec["objective"]),
        const_mode="pooled",
    ).fit(D, fit_idx)
    return model.predict(D, eval_idx, temperature=float(spec["temperature"]))


def run_nested_cv5_proxy_search(D: dict) -> tuple[np.ndarray, list[dict]]:
    """50-task strict nested 5-fold OOF proxy search matching Experiment 29 inner-fold splits."""
    Q_oof = np.zeros((D["n"], 6), dtype=np.float64)
    chosen_folds = []
    for fold in range(5):
        te = np.where(D["cv5_fold"] == fold)[0]
        train_mask = D["cv5_fold"] != fold
        train_tasks = sorted(set(D["task"][train_mask].tolist()))
        rng = np.random.default_rng(SEED + fold)
        old_tasks = [t for t in train_tasks if np.any((D["task"] == t) & (D["set"] == "old"))]
        new_tasks = [t for t in train_tasks if np.any((D["task"] == t) & (D["set"] == "new"))]
        rng.shuffle(old_tasks)
        rng.shuffle(new_tasks)
        inner = {t: i % 4 for i, t in enumerate(old_tasks)}
        inner.update({t: i % 4 for i, t in enumerate(new_tasks)})
        task_inner = np.array([inner.get(t, -1) for t in D["task"]])

        best = None
        for fs_name, cols in CANDIDATE_FEATURE_SETS.items():
            for obj in ("ce", "rps"):
                for alpha in (0.0, 1.0):
                    for mix in (0.0, 0.25):
                        fitted = []
                        all_ok = True
                        for inf in range(4):
                            f_ix = np.where(train_mask & (task_inner != inf) & (task_inner >= 0))[0]
                            s_ix = np.where(task_inner == inf)[0]
                            mod = Ordinal(cols, alpha=alpha, m=mix, objective=obj, const_mode="pooled").fit(D, f_ix)
                            if not mod.optimizer_success:
                                all_ok = False
                            fitted.append((mod, s_ix))
                        if not all_ok:
                            continue
                        for temp in (1.0, 1.5):
                            m_rps = float(np.mean([rps(D["P"][sx], mod.predict(D, sx, temp)).mean() for mod, sx in fitted]))
                            m_ce = float(np.mean([ce(D["P"][sx], mod.predict(D, sx, temp)).mean() for mod, sx in fitted]))
                            rec = {
                                "feature_set": fs_name,
                                "features": list(cols),
                                "n_features": len(cols),
                                "objective": obj,
                                "alpha": alpha,
                                "mix": mix,
                                "temperature": temp,
                                "val_rps": m_rps,
                                "val_ce": m_ce,
                            }
                            if better_val_record(rec, best):
                                best = rec
        if best is None:
            raise RuntimeError(f"No converged inner-CV proxy on fold {fold}")
        fit_outer = np.where(train_mask)[0]
        Q_oof[te] = predict_from_selected_spec(D, fit_outer, te, best)
        chosen_folds.append({"fold": fold, **{k: best[k] for k in ("feature_set", "objective", "alpha", "mix", "temperature", "val_rps")}})
    return Q_oof, chosen_folds


def evaluate_panel_with_contrasts(
    tasks: np.ndarray,
    sets: np.ndarray,
    P: np.ndarray,
    Q_set_const: np.ndarray,
    Q_proxy_ref: np.ndarray,
    forecasts: dict[str, np.ndarray],
    draws: int = DRAWS,
    seed: int = SEED,
) -> dict[str, dict]:
    y_full = P @ SCORES
    r_const, c_const, t_const = rps(P, Q_set_const), ce(P, Q_set_const), tvd(P, Q_set_const)
    r_prox, c_prox, t_prox = rps(P, Q_proxy_ref), ce(P, Q_proxy_ref), tvd(P, Q_proxy_ref)

    out: dict[str, dict] = {}
    for sub in ("pooled", "old", "new"):
        mask = np.ones(len(P), dtype=bool) if sub == "pooled" else (sets == sub)
        sub_idx = np.where(mask)[0]
        ut = sorted(set(tasks[sub_idx].tolist()))
        groups = [np.where((tasks == t) & mask)[0] for t in ut]
        rng = np.random.default_rng(seed)
        boot_ix = [np.concatenate([groups[i] for i in rng.integers(0, len(ut), len(ut))]) for _ in range(draws)]

        def ci(arr: np.ndarray) -> list[float | None]:
            fin = arr[np.isfinite(arr)]
            if len(fin) == 0:
                return [None, None]
            return [float(np.percentile(fin, 2.5)), float(np.percentile(fin, 97.5))]

        for mname, Q in forecasts.items():
            rv, cv, tv = rps(P, Q), ce(P, Q), tvd(P, Q)
            drv_c, dcv_c, dtv_c = rv - r_const, cv - c_const, tv - t_const
            drv_p, dcv_p, dtv_p = rv - r_prox, cv - c_prox, tv - t_prox
            x_full = Q @ SCORES

            b_rps = np.array([float(rv[ix].mean()) for ix in boot_ix])
            b_ce = np.array([float(cv[ix].mean()) for ix in boot_ix])
            b_tvd = np.array([float(tv[ix].mean()) for ix in boot_ix])
            b_dr_c = np.array([float(drv_c[ix].mean()) for ix in boot_ix])
            b_dc_c = np.array([float(dcv_c[ix].mean()) for ix in boot_ix])
            b_dt_c = np.array([float(dtv_c[ix].mean()) for ix in boot_ix])
            b_dr_p = np.array([float(drv_p[ix].mean()) for ix in boot_ix])
            b_dc_p = np.array([float(dcv_p[ix].mean()) for ix in boot_ix])
            b_dt_p = np.array([float(dtv_p[ix].mean()) for ix in boot_ix])
            b_sp = np.array([spearman_safe(x_full[ix], y_full[ix]) for ix in boot_ix])
            b_pe = np.array([pearson_safe(x_full[ix], y_full[ix]) for ix in boot_ix])

            dr_c_ci = ci(b_dr_c)
            dr_p_ci = ci(b_dr_p)
            pt_dc_c = float(dcv_c[sub_idx].mean())
            pt_dt_c = float(dtv_c[sub_idx].mean())
            pt_dc_p = float(dcv_p[sub_idx].mean())
            pt_dt_p = float(dtv_p[sub_idx].mean())

            out.setdefault(mname, {})[sub] = {
                "n_tasks": len(ut),
                "n_artifacts": len(sub_idx),
                "RPS": float(rv[sub_idx].mean()),
                "RPS_ci95": ci(b_rps),
                "CE": float(cv[sub_idx].mean()),
                "CE_ci95": ci(b_ce),
                "TVD": float(tv[sub_idx].mean()),
                "TVD_ci95": ci(b_tvd),
                "dRPS_vs_set_const": float(drv_c[sub_idx].mean()),
                "dRPS_vs_set_const_ci95": dr_c_ci,
                "dCE_vs_set_const": pt_dc_c,
                "dCE_vs_set_const_ci95": ci(b_dc_c),
                "dTVD_vs_set_const": pt_dt_c,
                "dTVD_vs_set_const_ci95": ci(b_dt_c),
                "dRPS_vs_selected_proxy": float(drv_p[sub_idx].mean()),
                "dRPS_vs_selected_proxy_ci95": dr_p_ci,
                "dCE_vs_selected_proxy": pt_dc_p,
                "dTVD_vs_selected_proxy": pt_dt_p,
                "bias_judge_minus_human": float(x_full[sub_idx].mean() - y_full[sub_idx].mean()),
                "Spearman": spearman_safe(x_full[sub_idx], y_full[sub_idx]),
                "Spearman_ci95": ci(b_sp),
                "Pearson": pearson_safe(x_full[sub_idx], y_full[sub_idx]),
                "Pearson_ci95": ci(b_pe),
                "beats_set_constant": bool(
                    dr_c_ci[1] is not None and dr_c_ci[1] < 0.0 and pt_dc_c <= 0.0 and pt_dt_c <= 0.0
                ),
                "beats_selected_proxy": bool(
                    dr_p_ci[1] is not None and dr_p_ci[1] < 0.0 and pt_dc_p <= 0.0 and pt_dt_p <= 0.0
                ),
            }
    return out


def make_figure(test20: dict[str, dict], oof50: dict[str, dict], out_path: Path) -> None:
    fig, axes = plt.subplots(1, 2, figsize=(12.6, 5.0), dpi=180)

    # Panel A: 20-task held-out test RPS [95% CI] across cheap proxies, constants, and frontier judges
    ax = axes[0]
    rows_a = [
        ("exp27_pooled_constant", "Pooled Constant", "#888888"),
        ("P0_raw_thm_ratio_interp", "Raw thm_ratio Interp (P0)", "#d95f02"),
        ("C4_edit_similarity", "Proxy: edit_similarity", "#d95f02"),
        ("C3_ident_jaccard", "Proxy: ident_jaccard", "#d95f02"),
        ("C1_thm_ratio", "Proxy: thm_ratio", "#d95f02"),
        ("C6_spec_strength_ratio", "Proxy: spec_strength_ratio", "#d95f02"),
        ("C5_proved_non_sorry_ratio", "Proxy: proved_non_sorry", "#d95f02"),
        ("C8_rubric_heuristic", "Proxy: rubric_heuristic", "#d95f02"),
        ("selected_cheap_proxy", "Selected Cheap Proxy (Val Winner)", "#e7298a"),
        ("exp27_set_aware_constant", "Set-Aware Constant", "#555555"),
        ("frontier_H4_3fam", "Frontier Judge: H4 3-Family", "#1b9e77"),
        ("frontier_F8", "Frontier Judge: Exp 27 F8", "#1b9e77"),
    ]
    yp = np.arange(len(rows_a))
    for i, (k, _, col) in enumerate(rows_a):
        e = test20[k]["pooled"]
        lo, hi = e["RPS_ci95"]
        ax.plot([lo, hi], [i, i], color=col, linewidth=2.6)
        ax.scatter([e["RPS"]], [i], color=col, s=36, zorder=3)
    ax.axvline(test20["exp27_set_aware_constant"]["pooled"]["RPS"], color="#444444", linestyle="--", linewidth=1.1)
    ax.set_yticks(yp)
    ax.set_yticklabels([lbl for _, lbl, _ in rows_a], fontsize=8.3)
    ax.invert_yaxis()
    ax.set_xlabel("Held-out Test RPS (20 tasks, 70 items; lower = better)")
    ax.set_title("A. 20-Task Test: Cheap Proxies vs Frontier Judges", fontsize=10)
    ax.grid(True, linestyle="--", alpha=0.5)

    # Panel B: 50-task nested OOF paired dRPS vs Set-Aware Constant
    ax2 = axes[1]
    rows_b = [
        ("foldwise_pooled_constant", "Pooled Constant (50t)", "#888888"),
        ("P0_raw_thm_ratio_interp", "Raw thm_ratio Interp (50t)", "#d95f02"),
        ("nested_cheap_proxy", "Nested Cheap-Proxy Winner (50t)", "#e7298a"),
        ("FG8_3fam_struct", "Frontier Judge: FG8_3fam (50t)", "#1b9e77"),
        ("candidate-fsc-v1", "Frontier Judge: cand-fsc-v1 (50t)", "#1b9e77"),
    ]
    yp2 = np.arange(len(rows_b))
    for i, (k, _, col) in enumerate(rows_b):
        e = oof50[k]["pooled"]
        lo, hi = e["dRPS_vs_set_const_ci95"]
        ax2.plot([lo, hi], [i, i], color=col, linewidth=3.0)
        ax2.scatter([e["dRPS_vs_set_const"]], [i], color=col, s=42, zorder=3)
    ax2.axvline(0.0, color="#222222", linestyle="--", linewidth=1.1)
    ax2.set_yticks(yp2)
    ax2.set_yticklabels([lbl for _, lbl, _ in rows_b], fontsize=8.8)
    ax2.invert_yaxis()
    ax2.set_xlabel("Paired dRPS vs Foldwise Set-Aware Constant (50 tasks; < 0 = beats)")
    ax2.set_title("B. 50-Task Nested OOF: Cheap Proxy vs Frontier", fontsize=10)
    ax2.grid(True, linestyle="--", alpha=0.5)

    fig.tight_layout()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path)
    plt.close(fig)


def run_all(out_dir: Path) -> dict:
    verified_hashes = verify_pins()
    D = load_and_extract_proxies()
    out_dir.mkdir(parents=True, exist_ok=True)

    # Stage 1: Strict train -> val selection (ZERO test labels read!)
    val_sel = select_on_train_val(D, CANDIDATE_FEATURE_SETS, include_p0=True)
    # Also select pure zero-demo H4_3fam frontier comparator on exact same train -> val protocol
    h4_sel = select_on_train_val(D, {"frontier_H4_3fam": ["h4_astra", "h4_argon", "h4_opus"]}, include_p0=False)

    (out_dir / "validation_selection_12-02-2026.json").write_text(
        json.dumps({"cheap_proxy_selection": val_sel, "h4_3fam_frontier_selection": h4_sel["selected_winner"]}, indent=2) + "\n"
    )

    # Stage 2: Refit on train+val (30 tasks, 105 items) and score ONCE on 20 held-out test tasks (70 items)
    fit_idx = np.where(D["split"] != "test")[0]
    te_idx = np.where(D["split"] == "test")[0]
    if set(D["task"][fit_idx]).intersection(set(D["task"][te_idx])):
        raise RuntimeError("Task leakage between train+val and test")

    per_set_c = {s: marginal(D["C"][fit_idx][D["set"][fit_idx] == s]) for s in ("old", "new")}
    q_set_const_20 = np.stack([per_set_c[s] for s in D["set"][te_idx]])
    q_pool_const_20 = np.repeat(marginal(D["C"][fit_idx])[None, :], len(te_idx), axis=0)

    q_selected_proxy_20 = predict_from_selected_spec(D, fit_idx, te_idx, val_sel["selected_winner"])
    q_h4_20 = predict_from_selected_spec(D, fit_idx, te_idx, h4_sel["selected_winner"])
    q_f8_20 = Ordinal(F8_FEATURES, alpha=0.0, m=0.0, objective="ce", const_mode="pooled").fit(D, fit_idx).predict(D, te_idx, 1.0)
    q_f3_20 = Ordinal(["astra", "opus"], alpha=0.0, m=0.0, objective="ce", const_mode="pooled").fit(D, fit_idx).predict(D, te_idx, 1.0)

    forecasts_20: dict[str, np.ndarray] = {
        "exp27_set_aware_constant": q_set_const_20,
        "exp27_pooled_constant": q_pool_const_20,
        "selected_cheap_proxy": q_selected_proxy_20,
        "P0_raw_thm_ratio_interp": interp_score_0_5_to_pmf(5.0 * D["thm_ratio"][te_idx]),
    }
    for fs_name, rec in val_sel["best_per_feature_set"].items():
        if fs_name == "P0_raw_thm_ratio_interp":
            continue
        forecasts_20[fs_name] = predict_from_selected_spec(D, fit_idx, te_idx, rec)
    forecasts_20["frontier_H4_3fam"] = q_h4_20
    forecasts_20["frontier_F3_H2only"] = q_f3_20
    forecasts_20["frontier_F8"] = q_f8_20

    test20_eval = evaluate_panel_with_contrasts(
        tasks=D["task"][te_idx],
        sets=D["set"][te_idx],
        P=D["P"][te_idx],
        Q_set_const=q_set_const_20,
        Q_proxy_ref=q_selected_proxy_20,
        forecasts=forecasts_20,
        draws=DRAWS,
        seed=SEED,
    )

    # Stage 3: 50-task nested 5-fold OOF check
    q_nested_proxy_50, nested_fold_choices = run_nested_cv5_proxy_search(D)
    with PINNED_FILES["candidate_fsc_v1_preds"][0].open(newline="") as fh:
        cand_map = {r["item"]: np.array([float(r[f"judge_p{k}"]) for k in range(6)], dtype=np.float64) for r in csv.DictReader(fh)}
    q_cand_50 = np.stack([cand_map[it] for it in D["item"]])

    by_m50: dict[str, dict[str, np.ndarray]] = {}
    with PINNED_FILES["phase0_oof_forecasts"][0].open(newline="") as fh2:
        for r in csv.DictReader(fh2):
            by_m50.setdefault(r["model"], {})[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)], dtype=np.float64)
    q_set_const_50 = np.stack([by_m50["constant_set"][it] for it in D["item"]])
    q_fg8_50 = np.stack([by_m50["FG8_3fam_struct"][it] for it in D["item"]])

    q_pool_const_50 = np.zeros((D["n"], 6), dtype=np.float64)
    for f in range(5):
        te = np.where(D["cv5_fold"] == f)[0]
        tr = np.where(D["cv5_fold"] != f)[0]
        q_pool_const_50[te] = marginal(D["C"][tr])

    forecasts_50 = {
        "foldwise_set_aware_constant": q_set_const_50,
        "foldwise_pooled_constant": q_pool_const_50,
        "P0_raw_thm_ratio_interp": interp_score_0_5_to_pmf(5.0 * D["thm_ratio"]),
        "nested_cheap_proxy": q_nested_proxy_50,
        "FG8_3fam_struct": q_fg8_50,
        "candidate-fsc-v1": q_cand_50,
    }
    oof50_eval = evaluate_panel_with_contrasts(
        tasks=D["task"],
        sets=D["set"],
        P=D["P"],
        Q_set_const=q_set_const_50,
        Q_proxy_ref=q_nested_proxy_50,
        forecasts=forecasts_50,
        draws=DRAWS,
        seed=SEED,
    )

    # Adjudicate PREREG hypotheses H1 and H2
    h1_proxy_beats_set_const_20 = bool(test20_eval["selected_cheap_proxy"]["pooled"]["beats_set_constant"])
    h2_f8_beats_proxy_20 = bool(test20_eval["frontier_F8"]["pooled"]["beats_selected_proxy"])
    h2_h4_beats_proxy_20 = bool(test20_eval["frontier_H4_3fam"]["pooled"]["beats_selected_proxy"])
    h2_cand_beats_proxy_50 = bool(oof50_eval["candidate-fsc-v1"]["pooled"]["beats_selected_proxy"])
    h2_fg8_beats_proxy_50 = bool(oof50_eval["FG8_3fam_struct"]["pooled"]["beats_selected_proxy"])
    h2_pass = bool(h2_f8_beats_proxy_20 and h2_h4_beats_proxy_20 and h2_cand_beats_proxy_50 and h2_fg8_beats_proxy_50)

    if h1_proxy_beats_set_const_20:
        overall_verdict = "CHEAP PROXY BEATS SET-AWARE CONSTANT (diagnostic)"
    elif h2_pass:
        overall_verdict = "FRONTIER JUDGES BEAT CHEAP PROXIES; CHEAP PROXIES FAIL SET-AWARE BAR (diagnostic)"
    else:
        overall_verdict = "INCONCLUSIVE — NEITHER PROXY BEATS CONSTANT NOR FRONTIER CLEARLY BEATS PROXY (diagnostic)"

    make_figure(test20_eval, oof50_eval, out_dir / "fig_exp43_proxy_search.png")

    with (out_dir / "exp43_proxy_summary_12-02-2026.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow([
            "panel", "model", "stratum", "n_tasks", "n_artifacts",
            "RPS", "RPS_lo", "RPS_hi",
            "CE", "CE_lo", "CE_hi",
            "TVD", "TVD_lo", "TVD_hi",
            "dRPS_vs_set_const", "dRPS_const_lo", "dRPS_const_hi", "beats_set_constant",
            "dRPS_vs_selected_proxy", "dRPS_proxy_lo", "dRPS_proxy_hi", "beats_selected_proxy",
            "bias_J_minus_H",
            "Spearman", "Spearman_lo", "Spearman_hi",
            "Pearson", "Pearson_lo", "Pearson_hi",
        ])
        for pname, pdict in (("test20_exp27_split", test20_eval), ("oof50_cv5_nested", oof50_eval)):
            for mname, mdict in pdict.items():
                for sub in ("pooled", "old", "new"):
                    e = mdict[sub]
                    w.writerow([
                        pname, mname, sub, e["n_tasks"], e["n_artifacts"],
                        f"{e['RPS']:.6f}", f"{e['RPS_ci95'][0]:.6f}", f"{e['RPS_ci95'][1]:.6f}",
                        f"{e['CE']:.6f}", f"{e['CE_ci95'][0]:.6f}", f"{e['CE_ci95'][1]:.6f}",
                        f"{e['TVD']:.6f}", f"{e['TVD_ci95'][0]:.6f}", f"{e['TVD_ci95'][1]:.6f}",
                        f"{e['dRPS_vs_set_const']:.6f}", f"{e['dRPS_vs_set_const_ci95'][0]:.6f}", f"{e['dRPS_vs_set_const_ci95'][1]:.6f}", e["beats_set_constant"],
                        f"{e['dRPS_vs_selected_proxy']:.6f}", f"{e['dRPS_vs_selected_proxy_ci95'][0]:.6f}", f"{e['dRPS_vs_selected_proxy_ci95'][1]:.6f}", e["beats_selected_proxy"],
                        f"{e['bias_judge_minus_human']:.6f}",
                        f"{e['Spearman']:.6f}" if np.isfinite(e["Spearman"]) else "nan",
                        f"{e['Spearman_ci95'][0]:.6f}" if e["Spearman_ci95"][0] is not None else "nan",
                        f"{e['Spearman_ci95'][1]:.6f}" if e["Spearman_ci95"][1] is not None else "nan",
                        f"{e['Pearson']:.6f}" if np.isfinite(e["Pearson"]) else "nan",
                        f"{e['Pearson_ci95'][0]:.6f}" if e["Pearson_ci95"][0] is not None else "nan",
                        f"{e['Pearson_ci95'][1]:.6f}" if e["Pearson_ci95"][1] is not None else "nan",
                    ])

    payload = {
        "experiment": "43_cheap_proxy_metric_search_on_held_out_tasks_vs_frontier_judges_start_02Dec2026",
        "date": "12-02-2026",
        "status": "diagnostic, not confirmation",
        "no_dt": True,
        "not_lean_checked_proofs": True,
        "harness_and_model": {
            "analysis": "no model, python on skampere1",
            "python": sys.version.split()[0],
            "numpy": np.__version__,
            "matplotlib": matplotlib.__version__,
            "proxy_cost_usd": 0.0,
            "frontier_comparators": "Cached F8 (Exp 27/29), H4_3fam (Exp 28), candidate-fsc-v1 (Exp 29), FG8_3fam_struct (Exp 34)",
        },
        "seed": SEED,
        "bootstrap_draws": DRAWS,
        "completeness_gate": {
            "n_total_artifacts": 175,
            "n_train_artifacts": int(np.sum(D["split"] == "train")),
            "n_val_artifacts": int(np.sum(D["split"] == "val")),
            "n_test_artifacts": int(np.sum(D["split"] == "test")),
            "all_175_lean_hashes_verified": True,
            "failed_or_skipped_entries": 0,
        },
        "pinned_sha256": verified_hashes,
        "hypotheses": {
            "H1_selected_cheap_proxy_beats_set_aware_constant_on_20_test_tasks": {
                "pass": h1_proxy_beats_set_const_20,
                "selected_winner": val_sel["selected_winner"],
                "test20_RPS": test20_eval["selected_cheap_proxy"]["pooled"]["RPS"],
                "test20_dRPS_vs_set_const": test20_eval["selected_cheap_proxy"]["pooled"]["dRPS_vs_set_const"],
                "test20_dRPS_vs_set_const_ci95": test20_eval["selected_cheap_proxy"]["pooled"]["dRPS_vs_set_const_ci95"],
            },
            "H2_frontier_judges_beat_selected_cheap_proxy": {
                "pass": h2_pass,
                "F8_beats_proxy_20": h2_f8_beats_proxy_20,
                "H4_3fam_beats_proxy_20": h2_h4_beats_proxy_20,
                "candidate_fsc_v1_beats_proxy_50": h2_cand_beats_proxy_50,
                "FG8_3fam_struct_beats_proxy_50": h2_fg8_beats_proxy_50,
            },
            "overall_verdict": overall_verdict,
        },
        "nested_50task_fold_choices": nested_fold_choices,
        "test20_evaluation": test20_eval,
        "oof50_evaluation": oof50_eval,
    }
    (out_dir / "exp43_proxy_search_12-02-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--output-dir", type=Path, default=EXP_DIR / "results")
    args = ap.parse_args()
    res = run_all(args.output_dir)
    print("Overall verdict:", res["hypotheses"]["overall_verdict"])
    print("Hypotheses:", json.dumps(res["hypotheses"], indent=2))


if __name__ == "__main__":
    main()
