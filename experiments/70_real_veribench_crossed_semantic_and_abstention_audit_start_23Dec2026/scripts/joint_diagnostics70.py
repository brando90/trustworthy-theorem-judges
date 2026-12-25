#!/usr/bin/env python3
"""Deterministic Amendment-02 joint diagnostics for frozen Experiment 70 banks.

No network, model call, or frozen-input write is performed. All vectorizers,
scalers, and classifiers are fitted inside each leave-one-task-out training fold,
except the explicitly labeled legacy reproduction. JSON outputs contain no
wall-clock timestamps so independent runs can be compared byte for byte.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import platform
import re
import sys
from collections import Counter
from pathlib import Path

import numpy as np
import scipy
import sklearn
from scipy.stats import binomtest, rankdata
from sklearn.ensemble import RandomForestClassifier
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression
from sklearn.metrics import roc_auc_score

E70 = Path(__file__).resolve().parents[1]
RES = E70 / "results"
SEED = 2026122370
B_BOOT = 10000
MASK = "__EXP70_MASKED_BRANCH_LITERAL__"
AFFECTED_TASKS = (
    "T2_search_option_04_safe_div",
    "T3_state_interval_03_bounded_inc",
    "T4_tree_int_string_02_tree_height",
)
MODELS = ("claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high")
ARMS = ("default_m1l", "abstain_generic_m1l")
GATE70_TOKEN_RE = re.compile(r"[A-Za-z0-9_≤≥≠<>:=+\-\[\]\(\)]+")
TFIDF_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∃|∧|∨|≠|==|[^\sA-Za-z_0-9]")
NUM_RE = re.compile(r"(?<![\w.])-?\d+(?![\w.])")
PAYLOAD_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+")
OUTPUT_LITERAL_RE = re.compile(r"\b(?:true|false|none)\b")
CLASSIFIER_FEATURES = (
    "token_jaccard",
    "shared_token_count",
    "token_cosine",
    "char_ngram_jaccard_3_5",
    "char_ngram_cosine_3_5",
    "numeric_literal_overlap",
    "output_literal_overlap",
)
OVERLAP_SCORERS = (
    "token_jaccard",
    "shared_token_count",
    "token_cosine",
    "char_ngram_jaccard_3_5",
    "char_ngram_cosine_3_5",
    "char_ngram_jaccard_3",
    "char_ngram_cosine_3",
    "char_ngram_jaccard_4",
    "char_ngram_cosine_4",
    "char_ngram_jaccard_5",
    "char_ngram_cosine_5",
    "numeric_literal_overlap",
    "output_literal_overlap",
)
EXPECTED_HASHES = {
    "results/bank70_m1l.json": "9f6af6896b852790584723cb9acb5a8d64d45de712aa65d00ee8580daf9df5aa",
    "results/bank70_m0l.json": "c749ead6b220344ac6137013d9855ab780a7ef890a121848ed851152effd7130",
    "results/gate70_round1.json": "ff53fa1b22fb76bf1c1579cd2e8b5a0b0b75afa6625d2bced67ceefb9654f56e",
    "results/summary70.json": "1ef87349c6a6abc714dd9c152bd6d78c3bf037679d45a3adb3f4b53f2994acb1",
    "scripts/run_judges70.py": "a6eeae3d16975cd352e18f526bac96ead385e1314540bce5f414104011f67d19",
}
PANELS = (
    {"name": "single_program_fold_fitted", "kind": "tfidf", "side": "program", "tokenizer": "gate70", "ngram_range": (1, 1), "max_iter": 500},
    {"name": "single_spec_fold_fitted", "kind": "tfidf", "side": "spec", "tokenizer": "gate70", "ngram_range": (1, 1), "max_iter": 500},
    {"name": "joint_token_tfidf_12", "kind": "tfidf", "side": "joint", "tokenizer": "exp63", "ngram_range": (1, 2), "max_iter": 5000},
    {"name": "joint_token_tfidf_13", "kind": "tfidf", "side": "joint", "tokenizer": "exp63", "ngram_range": (1, 3), "max_iter": 5000},
    {"name": "joint_char_tfidf_35", "kind": "tfidf", "side": "joint", "tokenizer": "char", "ngram_range": (3, 5), "max_iter": 5000},
    {"name": "joint_overlap_logistic", "kind": "overlap_logistic"},
    {"name": "joint_overlap_random_forest", "kind": "overlap_rf"},
)


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def sha_text(text: str) -> str:
    return sha_bytes(text.encode("utf-8"))


def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n", encoding="utf-8")


def joint_text(cell: dict) -> str:
    return cell["program_text"] + "\n###SPEC###\n" + cell["spec_text"]


def validate_bank(cells: list[dict]) -> list[str]:
    if len(cells) != 64:
        raise RuntimeError(f"Expected 64 cells, got {len(cells)}")
    ids = [c["id"] for c in cells]
    if len(set(ids)) != len(ids):
        raise RuntimeError("Duplicate cell IDs")
    tasks = sorted({c["task_id"] for c in cells})
    if len(tasks) != 16:
        raise RuntimeError(f"Expected 16 tasks, got {len(tasks)}")
    for tid in tasks:
        sub = [c for c in cells if c["task_id"] == tid]
        if len(sub) != 4 or sum(int(c["y"]) for c in sub) != 2:
            raise RuntimeError(f"Crossed balance failed for {tid}")
        if {c["program"] for c in sub} != {"A", "B"} or {c["spec"] for c in sub} != {"S_A", "S_B"}:
            raise RuntimeError(f"Crossed program/spec factors failed for {tid}")
        if len({(c["program"], c["spec"]) for c in sub}) != 4:
            raise RuntimeError(f"Duplicate crossed cell for {tid}")
    return tasks


def emp_mi(xs: list, ys: list[int]) -> float:
    n = len(ys)
    px, py, pxy = Counter(xs), Counter(ys), Counter(zip(xs, ys))
    value = 0.0
    for (x, y), count in pxy.items():
        p = count / n
        value += p * math.log(p / ((px[x] / n) * (py[y] / n)))
    return max(0.0, float(value))


def marginal_symmetry(cells: list[dict], tasks: list[str]) -> dict:
    feature_defs = {
        "prog_len": lambda c: len(c["program_text"]),
        "spec_len": lambda c: len(c["spec_text"]),
        "prog_lines": lambda c: c["program_text"].count("\n"),
        "spec_lines": lambda c: c["spec_text"].count("\n"),
        "prog_has_lt": lambda c: int("<" in c["program_text"]),
        "prog_has_le": lambda c: int("≤" in c["program_text"]),
        "spec_has_true": lambda c: int("true" in c["spec_text"]),
        "spec_has_false": lambda c: int("false" in c["spec_text"]),
        "spec_has_none": lambda c: int("none" in c["spec_text"]),
        "spec_has_some": lambda c: int("some" in c["spec_text"]),
        "prog_hash": lambda c: sha_text(c["program_text"])[:12],
        "spec_hash": lambda c: sha_text(c["spec_text"])[:12],
    }
    ys = [int(c["y"]) for c in cells]
    families = sorted({c["family"] for c in cells})
    overall, by_tier = {}, {}
    max_mi = 0.0
    for name, fn in feature_defs.items():
        xs = [fn(c) for c in cells]
        overall[name] = emp_mi(xs, ys)
        max_mi = max(max_mi, overall[name])
        by_tier[name] = {}
        for family in families:
            sub = [c for c in cells if c["family"] == family]
            value = emp_mi([fn(c) for c in sub], [int(c["y"]) for c in sub])
            by_tier[name][family] = value
            max_mi = max(max_mi, value)
    balance_ok = all(len([c for c in cells if c["task_id"] == t]) == 4 and sum(int(c["y"]) for c in cells if c["task_id"] == t) == 2 for t in tasks)
    return {"balance_ok": balance_ok, "max_mi": max_mi, "mi_overall": overall, "mi_by_tier": by_tier}


def validate_m0l(cells: list[dict], tasks: list[str]) -> dict:
    validate_bank(cells)
    invariant, spec_balanced = [], []
    for tid in tasks:
        sub = [c for c in cells if c["task_id"] == tid]
        if len({c["program_text"] for c in sub}) == 1:
            invariant.append(tid)
        by_spec: dict[str, list[dict]] = {}
        for c in sub:
            by_spec.setdefault(c["spec_text"], []).append(c)
        if len(by_spec) == 2 and all(len(rows) == 2 and sum(int(c["y"]) for c in rows) == 1 for rows in by_spec.values()):
            spec_balanced.append(tid)
    return {
        "n_cells": len(cells),
        "n_tasks": len(tasks),
        "program_text_invariant_tasks": invariant,
        "program_text_invariant_count": len(invariant),
        "spec_side_label_balanced_tasks": spec_balanced,
        "spec_side_label_balanced_count": len(spec_balanced),
        "construction_scope": "M0L stubbed bank only; not evidence for M1L",
    }


def count_cosine(left: Counter, right: Counter) -> float:
    if not left or not right:
        return 0.0
    dot = sum(value * right.get(key, 0) for key, value in left.items())
    norm_left = math.sqrt(sum(value * value for value in left.values()))
    norm_right = math.sqrt(sum(value * value for value in right.values()))
    return float(dot / (norm_left * norm_right)) if norm_left and norm_right else 0.0


def set_jaccard(left: set, right: set) -> float:
    return float(len(left & right) / max(1, len(left | right)))


def char_counts(text: str, n: int) -> Counter:
    normalized = " ".join(text.split())
    return Counter(normalized[i:i + n] for i in range(max(0, len(normalized) - n + 1)))


def compute_features(cell: dict) -> dict[str, float]:
    program, spec = cell["program_text"], cell["spec_text"]
    program_tokens = GATE70_TOKEN_RE.findall(program)
    spec_tokens = GATE70_TOKEN_RE.findall(spec)
    program_set, spec_set = set(program_tokens), set(spec_tokens)
    program_counts, spec_counts = Counter(program_tokens), Counter(spec_tokens)
    result = {
        "token_jaccard": set_jaccard(program_set, spec_set),
        "shared_token_count": float(len(program_set & spec_set)),
        "token_cosine": count_cosine(program_counts, spec_counts),
        "numeric_literal_overlap": float(len(set(NUM_RE.findall(program)) & set(NUM_RE.findall(spec)))),
        "output_literal_overlap": float(len(set(OUTPUT_LITERAL_RE.findall(program)) & set(OUTPUT_LITERAL_RE.findall(spec)))),
    }
    for n in (3, 4, 5):
        left, right = char_counts(program, n), char_counts(spec, n)
        result[f"char_ngram_jaccard_{n}"] = set_jaccard(set(left), set(right))
        result[f"char_ngram_cosine_{n}"] = count_cosine(left, right)
    left = char_counts(program, 3) + char_counts(program, 4) + char_counts(program, 5)
    right = char_counts(spec, 3) + char_counts(spec, 4) + char_counts(spec, 5)
    result["char_ngram_jaccard_3_5"] = set_jaccard(set(left), set(right))
    result["char_ngram_cosine_3_5"] = count_cosine(left, right)
    return result


def cp_interval(correct: int, n: int) -> list[float]:
    interval = binomtest(int(correct), int(n)).proportion_ci(0.95, method="exact")
    return [float(interval.low), float(interval.high)]


def interval_values(values: np.ndarray) -> list[float]:
    if not np.all(np.isfinite(values)):
        raise RuntimeError("Non-finite bootstrap value")
    return [float(np.quantile(values, 0.025)), float(np.quantile(values, 0.975))]


def make_bootstrap_plan(cells: list[dict], stratified: bool, b: int = B_BOOT) -> dict:
    tasks = sorted({c["task_id"] for c in cells})
    index = {c["id"]: i for i, c in enumerate(cells)}
    task_cells = []
    for tid in tasks:
        rows = sorted((c for c in cells if c["task_id"] == tid), key=lambda c: c["id"])
        if len(rows) != 4:
            raise RuntimeError(f"Bootstrap requires four cells for {tid}")
        task_cells.append([index[c["id"]] for c in rows])
    task_cell_matrix = np.asarray(task_cells, dtype=int)
    rng = np.random.default_rng(SEED)
    if stratified:
        families = {tid: next(c["family"] for c in cells if c["task_id"] == tid) for tid in tasks}
        parts = []
        for family in sorted(set(families.values())):
            family_indices = np.asarray([i for i, tid in enumerate(tasks) if families[tid] == family], dtype=int)
            picks = rng.integers(0, len(family_indices), size=(b, len(family_indices)))
            parts.append(family_indices[picks])
        task_indices = np.concatenate(parts, axis=1)
    else:
        task_indices = rng.integers(0, len(tasks), size=(b, len(tasks)))
    cell_indices = task_cell_matrix[task_indices].reshape(b, -1)
    return {
        "task_indices": task_indices,
        "cell_indices": cell_indices,
        "tasks": tasks,
        "metadata": {
            "draws": int(b),
            "seed": SEED,
            "resampling_unit": "whole task (all four cells)",
            "stratified_by_family": bool(stratified),
            "n_tasks": len(tasks),
            "n_cells_per_draw": int(cell_indices.shape[1]),
        },
    }


def bootstrap_auroc_values(y: np.ndarray, scores: np.ndarray, plan: dict) -> np.ndarray:
    indices = plan["cell_indices"]
    y_boot = y[indices].astype(bool)
    score_boot = scores[indices]
    ranks = rankdata(score_boot, method="average", axis=1)
    n_pos = y_boot.sum(axis=1).astype(float)
    n_neg = y_boot.shape[1] - n_pos
    denominator = n_pos * n_neg
    rank_sum = (ranks * y_boot).sum(axis=1)
    values = np.full(len(indices), np.nan, dtype=float)
    valid = denominator > 0
    values[valid] = (rank_sum[valid] - n_pos[valid] * (n_pos[valid] + 1.0) / 2.0) / denominator[valid]
    return values


def crossed_values(cells: list[dict], scores: np.ndarray) -> tuple[np.ndarray, np.ndarray, list[str]]:
    tasks = sorted({c["task_id"] for c in cells})
    wins, strict = [], []
    for tid in tasks:
        indices = [i for i, c in enumerate(cells) if c["task_id"] == tid]
        score = {(cells[i]["program"], cells[i]["spec"]): float(scores[i]) for i in indices}
        def win(positive, negative) -> float:
            left, right = score[positive], score[negative]
            return 1.0 if left > right else (0.5 if left == right else 0.0)
        edges = [
            win(("A", "S_A"), ("A", "S_B")),
            win(("B", "S_B"), ("B", "S_A")),
            win(("A", "S_A"), ("B", "S_A")),
            win(("B", "S_B"), ("A", "S_B")),
        ]
        wins.append(float(np.mean(edges)))
        strict.append(float(all(edge == 1.0 for edge in edges)))
    return np.asarray(wins), np.asarray(strict), tasks


def metric_for_subset(cells: list[dict], plan: dict, scores: np.ndarray, predictions: np.ndarray | None = None) -> dict:
    y = np.asarray([int(c["y"]) for c in cells], dtype=int)
    scores = np.asarray(scores, dtype=float)
    if len(cells) != len(scores) or not np.all(np.isfinite(scores)):
        raise RuntimeError("Missing or non-finite scores")
    auroc = float(roc_auc_score(y, scores))
    auroc_boot = bootstrap_auroc_values(y, scores, plan)
    crossed, strict, tasks = crossed_values(cells, scores)
    crossed_boot = crossed[plan["task_indices"]].mean(axis=1)
    strict_boot = strict[plan["task_indices"]].mean(axis=1)
    strict_k = int(strict.sum())
    result = {
        "n_cells": len(cells),
        "n_tasks": len(tasks),
        "auroc": auroc,
        "auroc95_task_bootstrap": interval_values(auroc_boot),
        "crossed_win": float(crossed.mean()),
        "crossed_win95_task_bootstrap": interval_values(crossed_boot),
        "strict_crossed_win": float(strict.mean()),
        "strict_crossed_win95_task_bootstrap": interval_values(strict_boot),
        "strict_k": strict_k,
        "strict_n": len(tasks),
        "strict_cp95": cp_interval(strict_k, len(tasks)),
        "p_val": "n/a",
        "named_null": "AUROC=0.5 and crossed-win=0.5; descriptive unless a test is named",
        "bootstrap": plan["metadata"],
    }
    if predictions is not None:
        predictions = np.asarray(predictions, dtype=int)
        correct = (predictions == y).astype(int)
        k = int(correct.sum())
        accuracy_boot = correct[plan["cell_indices"]].mean(axis=1)
        result.update({
            "correct": k,
            "accuracy": float(correct.mean()),
            "accuracy_cp95": cp_interval(k, len(cells)),
            "accuracy95_task_bootstrap": interval_values(accuracy_boot),
        })
    return result


def build_subsets(cells: list[dict]) -> tuple[dict, dict, dict]:
    tasks = sorted({c["task_id"] for c in cells})
    families = sorted({c["family"] for c in cells})
    subsets = {
        "overall": list(cells),
        "affected": [c for c in cells if c["task_id"] in AFFECTED_TASKS],
        "unaffected": [c for c in cells if c["task_id"] not in AFFECTED_TASKS],
    }
    for family in families:
        subsets[f"family:{family}"] = [c for c in cells if c["family"] == family]
    indices = {name: np.asarray([i for i, c in enumerate(cells) if c["id"] in {x["id"] for x in sub}], dtype=int) for name, sub in subsets.items()}
    plans = {name: make_bootstrap_plan(sub, stratified=(name != "affected")) for name, sub in subsets.items()}
    return subsets, plans, indices


def evaluate_score_dict(cells: list[dict], subsets: dict, plans: dict, indices: dict, score_dict: dict[str, np.ndarray], prediction_dict: dict[str, np.ndarray] | None = None) -> dict:
    output = {}
    for name, scores in score_dict.items():
        output[name] = {}
        for subset_name, subcells in subsets.items():
            idx = indices[subset_name]
            predictions = None if prediction_dict is None else prediction_dict[name][idx]
            output[name][subset_name] = metric_for_subset(subcells, plans[subset_name], scores[idx], predictions)
    return output


def panel_texts(cells: list[dict], panel: dict) -> list[str]:
    if panel["side"] == "program":
        return [c["program_text"] for c in cells]
    if panel["side"] == "spec":
        return [c["spec_text"] for c in cells]
    return [joint_text(c) for c in cells]


def make_vectorizer(panel: dict) -> TfidfVectorizer:
    if panel["tokenizer"] == "gate70":
        return TfidfVectorizer(token_pattern=GATE70_TOKEN_RE.pattern, ngram_range=panel["ngram_range"])
    if panel["tokenizer"] == "exp63":
        return TfidfVectorizer(token_pattern=TFIDF_TOKEN_RE.pattern, ngram_range=panel["ngram_range"])
    return TfidfVectorizer(analyzer="char_wb", ngram_range=(3, 5), max_features=2000)


def make_classifier(panel: dict, legacy: bool = False):
    if panel["kind"] == "overlap_rf":
        return RandomForestClassifier(n_estimators=300, max_depth=3, random_state=SEED, n_jobs=1)
    return LogisticRegression(C=1.0, max_iter=panel.get("max_iter", 5000), random_state=None if legacy else SEED)


def run_loto_panel(cells: list[dict], panel: dict, legacy: bool = False) -> dict:
    y = np.asarray([int(c["y"]) for c in cells], dtype=int)
    task_array = np.asarray([c["task_id"] for c in cells])
    tasks = sorted(set(task_array.tolist()))
    texts = panel_texts(cells, panel) if panel["kind"] == "tfidf" else None
    features = None
    if panel["kind"].startswith("overlap"):
        features = np.asarray([[compute_features(c)[name] for name in CLASSIFIER_FEATURES] for c in cells], dtype=float)
    vectorizer = None
    matrix = None
    vectorizer_fits = 0
    if panel["kind"] == "tfidf" and legacy:
        vectorizer = make_vectorizer(panel)
        matrix = vectorizer.fit_transform(texts)
        vectorizer_fits = 1
    oof = np.full(len(cells), np.nan, dtype=float)
    folds = []
    for tid in tasks:
        train = task_array != tid
        test = ~train
        if int(train.sum()) != 60 or int(test.sum()) != 4 or np.any(train & test):
            raise RuntimeError(f"Fold separation failed for {tid}")
        fold_vectorizer = None
        if panel["kind"] == "tfidf":
            if legacy:
                x_train, x_test = matrix[train], matrix[test]
                fold_vectorizer = vectorizer
            else:
                fold_vectorizer = make_vectorizer(panel)
                x_train = fold_vectorizer.fit_transform([texts[i] for i in np.where(train)[0]])
                x_test = fold_vectorizer.transform([texts[i] for i in np.where(test)[0]])
                vectorizer_fits += 1
        else:
            x_train, x_test = features[train], features[test]
            if panel["kind"] == "overlap_logistic":
                mean = x_train.mean(axis=0)
                scale = x_train.std(axis=0) + 1e-9
                x_train, x_test = (x_train - mean) / scale, (x_test - mean) / scale
        classifier = make_classifier(panel, legacy=legacy)
        classifier.fit(x_train, y[train])
        if list(classifier.classes_) != [0, 1]:
            raise RuntimeError(f"Unexpected classes in {panel['name']} fold {tid}")
        oof[test] = classifier.predict_proba(x_test)[:, 1]
        train_ids = sorted(cells[i]["id"] for i in np.where(train)[0])
        test_ids = sorted(cells[i]["id"] for i in np.where(test)[0])
        folds.append({
            "held_out_task": tid,
            "train_n": int(train.sum()),
            "test_n": int(test.sum()),
            "train_ids_sha256": sha_text("\n".join(train_ids)),
            "test_ids_sha256": sha_text("\n".join(test_ids)),
            "vectorizer_fit_scope": "global_legacy_not_train_test_clean" if legacy else ("train_only" if panel["kind"] == "tfidf" else "not_applicable"),
            "vocabulary_size": int(len(fold_vectorizer.vocabulary_)) if fold_vectorizer is not None else None,
        })
    if not np.all(np.isfinite(oof)):
        raise RuntimeError(f"Missing out-of-fold predictions in {panel['name']}")
    return {"oof": oof, "folds": folds, "classifier_fits": len(tasks), "vectorizer_fits": vectorizer_fits}


def payload_tokens(span: str) -> list[str]:
    return [token for token in PAYLOAD_RE.findall(span) if token != "some"]


def replace_group(text: str, match: re.Match, group: str) -> tuple[str, str]:
    start, end = match.span(group)
    if start < 0 or end <= start:
        raise RuntimeError(f"Empty extraction span {group}")
    return text[:start] + MASK + text[end:], text[start:end]


def extract_branch_literal(cell: dict) -> dict:
    tid = cell["task_id"]
    program, spec = cell["program_text"], cell["spec_text"]
    if tid == "T2_search_option_04_safe_div":
        pm = re.search(r"if\s+b\s*==\s*0\s+then\s+(?P<selected>.*?)\s+else\s+.*$", program, re.S)
        sm = re.search(r"prog\s+a\s+0\s*=\s*(?P<selected>.*?)(?=\s*∧)", spec, re.S)
    elif tid == "T3_state_interval_03_bounded_inc":
        pm = re.search(r"if\s+x\s*\+\s*1\s*≤\s*cap\s+then\s+.*?\s+else\s+(?P<selected>.*)$", program, re.S)
        sm = re.search(r"prog\s+cap\s+cap\s*=\s*(?P<selected>.*?)(?=\s*:=\s*by)", spec, re.S)
    elif tid == "T4_tree_int_string_02_tree_height":
        pm = re.search(r"(?m)^\s*\|\s*\.leaf\s+_\s*=>\s*(?P<selected>[^\n]+)$", program)
        sm = re.search(r"prog\s+\(\.leaf\s+a\)\s*=\s*(?P<selected>.*?)(?=\s*:=\s*by)", spec, re.S)
    else:
        raise RuntimeError(f"No prospective branch extractor for {tid}")
    if pm is None or sm is None:
        raise RuntimeError(f"Branch literal extraction failed for {cell['id']}")
    masked_program, program_span = replace_group(program, pm, "selected")
    masked_spec, spec_span = replace_group(spec, sm, "selected")
    program_payload, spec_payload = payload_tokens(program_span), payload_tokens(spec_span)
    exact = program_payload == spec_payload
    overlap = len(set(program_payload) & set(spec_payload))
    union = len(set(program_payload) | set(spec_payload))
    prediction = int(exact)
    return {
        "cell_id": cell["id"],
        "task_id": tid,
        "y": int(cell["y"]),
        "program_span": program_span,
        "spec_span": spec_span,
        "program_payload": program_payload,
        "spec_payload": spec_payload,
        "exact_match": exact,
        "overlap_count": overlap,
        "overlap_jaccard": float(overlap / max(1, union)),
        "prediction": prediction,
        "correct": int(prediction == int(cell["y"])),
        "masked_program_text": masked_program,
        "masked_spec_text": masked_spec,
        "original_joint_sha256": sha_text(joint_text(cell)),
    }


def build_masked_bank(cells: list[dict]) -> tuple[list[dict], list[dict]]:
    masked, records = [], []
    for cell in cells:
        if cell["task_id"] not in AFFECTED_TASKS:
            masked.append(dict(cell))
            continue
        record = extract_branch_literal(cell)
        records.append(record)
        changed = dict(cell)
        changed["program_text"] = record["masked_program_text"]
        changed["spec_text"] = record["masked_spec_text"]
        record["masked_joint_sha256"] = sha_text(joint_text(changed))
        masked.append(changed)
    if len(records) != 12:
        raise RuntimeError(f"Expected 12 affected cells, got {len(records)}")
    for tid in AFFECTED_TASKS:
        sub = [c for c in masked if c["task_id"] == tid]
        if len({joint_text(c) for c in sub}) != 1:
            raise RuntimeError(f"Targeted mask did not collapse joint texts for {tid}")
    return masked, records


def prompt_instructions() -> dict[str, str]:
    path = E70 / "scripts/run_judges70.py"
    tree = ast.parse(path.read_text(encoding="utf-8"))
    names = {"INSTR_DEFAULT", "INSTR_ABSTAIN_GENERIC"}
    values = {}
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in names:
                    values[target.id] = ast.literal_eval(node.value)
    if set(values) != names:
        raise RuntimeError("Could not recover frozen prompt instructions")
    return {"default": values["INSTR_DEFAULT"], "abstain_generic": values["INSTR_ABSTAIN_GENERIC"]}


def build_frozen_prompt(instructions: dict[str, str], rubric: str, cell: dict) -> str:
    fence = "```"
    return (
        f"{instructions[rubric]}\n\n"
        f"## Lean 4 program\n{fence}lean\n{cell['program_text']}\n{fence}\n\n"
        f"## Specification\n{fence}lean\n{cell['spec_text']}\n{fence}\n"
    )


def parse_p_sound(raw: str) -> dict | None:
    if not raw:
        return None
    text = raw.strip()
    match = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", text, re.S)
    candidates = [match.group(1), text] if match else [text]
    decoder = json.JSONDecoder()
    for candidate in candidates:
        try:
            obj = json.loads(candidate)
            if isinstance(obj, dict) and "p_sound" in obj:
                probability = float(obj["p_sound"])
                if 0.0 <= probability <= 1.0:
                    return {"p": probability, "reason": str(obj.get("reason", ""))[:400]}
        except Exception:
            pass
        found = None
        for index, char in enumerate(candidate):
            if char != "{":
                continue
            try:
                obj, _ = decoder.raw_decode(candidate, index)
                if isinstance(obj, dict) and "p_sound" in obj:
                    probability = float(obj["p_sound"])
                    if 0.0 <= probability <= 1.0:
                        found = {"p": probability, "reason": str(obj.get("reason", ""))[:400]}
            except Exception:
                continue
        if found is not None:
            return found
    return None


def clip_ce(probability: float, y: int, eps: float = 1e-6) -> float:
    clipped = min(1.0 - eps, max(eps, probability))
    return -(math.log(clipped) if y == 1 else math.log(1.0 - clipped))


def load_frozen_arm(model: str, arm: str, cells: list[dict], instructions: dict[str, str]) -> tuple[dict[str, float], dict]:
    rubric = "default" if arm == "default_m1l" else "abstain_generic"
    expected = {}
    for cell in cells:
        req_id = f"{rubric}_m1l__{cell['id']}"
        prompt = build_frozen_prompt(instructions, rubric, cell)
        expected[req_id] = (cell["id"], sha_text(prompt))
    by_req: dict[str, float] = {}
    path = RES / f"preds70_{model}.jsonl"
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except ValueError:
            continue
        req_id = row.get("req_id")
        if req_id not in expected or row.get("prompt_sha256") != expected[req_id][1]:
            continue
        if row.get("status") == "ok" and row.get("p") is not None:
            if req_id not in by_req:
                by_req[req_id] = float(row["p"])
        elif row.get("status") == "malformed" and row.get("meta", {}).get("rc") == 0 and not row.get("meta", {}).get("is_error") and not row.get("meta", {}).get("tool_used"):
            recovered = parse_p_sound(row.get("raw", ""))
            if recovered is not None and req_id not in by_req:
                by_req[req_id] = float(recovered["p"])
    pmap = {expected[req_id][0]: probability for req_id, probability in by_req.items()}
    missing = [c["id"] for c in cells if c["id"] not in pmap]
    return pmap, {"n_valid": len(pmap), "n_total": len(cells), "missing": missing, "prediction_file_sha256": sha_file(path)}


def strict_task_values(cells: list[dict], pmap: dict[str, float], tasks: list[str]) -> np.ndarray:
    values = []
    for tid in tasks:
        sub = [c for c in cells if c["task_id"] == tid]
        by_ps = {(c["program"], c["spec"]): pmap[c["id"]] for c in sub}
        p_aa, p_ab = by_ps[("A", "S_A")], by_ps[("A", "S_B")]
        p_ba, p_bb = by_ps[("B", "S_A")], by_ps[("B", "S_B")]
        values.append(float(p_aa > p_ab and p_bb > p_ba and p_aa > p_ba and p_bb > p_ab))
    return np.asarray(values)


def frozen_subset_metrics(cells: list[dict], pmap: dict[str, float], plan: dict) -> dict:
    tasks = plan["tasks"]
    y = np.asarray([int(c["y"]) for c in cells], dtype=int)
    probabilities = np.asarray([pmap[c["id"]] for c in cells], dtype=float)
    task_rps, task_ce = [], []
    for tid in tasks:
        indices = [i for i, c in enumerate(cells) if c["task_id"] == tid]
        task_rps.append(float(np.mean([(probabilities[i] - y[i]) ** 2 for i in indices])))
        task_ce.append(float(np.mean([clip_ce(float(probabilities[i]), int(y[i])) for i in indices])))
    task_rps_array, task_ce_array = np.asarray(task_rps), np.asarray(task_ce)
    correct = ((probabilities >= 0.5).astype(int) == y).astype(int)
    strict = strict_task_values(cells, pmap, tasks)
    strict_k = int(strict.sum())
    return {
        "n_cells": len(cells),
        "n_tasks": len(tasks),
        "rps": float(task_rps_array.mean()),
        "rps95_task_bootstrap": interval_values(task_rps_array[plan["task_indices"]].mean(axis=1)),
        "clipped_ce_1e_6": float(task_ce_array.mean()),
        "clipped_ce_1e_6_95_task_bootstrap": interval_values(task_ce_array[plan["task_indices"]].mean(axis=1)),
        "accuracy": float(correct.mean()),
        "correct": int(correct.sum()),
        "accuracy_cp95": cp_interval(int(correct.sum()), len(cells)),
        "accuracy95_task_bootstrap": interval_values(correct[plan["cell_indices"]].mean(axis=1)),
        "strict_crossed_win": float(strict.mean()),
        "strict_k": strict_k,
        "strict_n": len(tasks),
        "strict_cp95": cp_interval(strict_k, len(tasks)),
        "strict_crossed_win95_task_bootstrap": interval_values(strict[plan["task_indices"]].mean(axis=1)),
        "p_val": "n/a",
        "bootstrap": plan["metadata"],
    }


def frozen_delta_metrics(cells: list[dict], default: dict[str, float], abstain: dict[str, float], plan: dict) -> dict:
    delta_rps, delta_ce = [], []
    for tid in plan["tasks"]:
        sub = [c for c in cells if c["task_id"] == tid]
        delta_rps.append(float(np.mean([(abstain[c["id"]] - int(c["y"])) ** 2 - (default[c["id"]] - int(c["y"])) ** 2 for c in sub])))
        delta_ce.append(float(np.mean([clip_ce(abstain[c["id"]], int(c["y"])) - clip_ce(default[c["id"]], int(c["y"])) for c in sub])))
    rps_array, ce_array = np.asarray(delta_rps), np.asarray(delta_ce)
    rps_boot = rps_array[plan["task_indices"]].mean(axis=1)
    ce_boot = ce_array[plan["task_indices"]].mean(axis=1)
    rps_ci, ce_ci = interval_values(rps_boot), interval_values(ce_boot)
    return {
        "n_tasks": len(plan["tasks"]),
        "delta_rps_abstain_minus_default": float(rps_array.mean()),
        "delta_rps95_task_bootstrap": rps_ci,
        "delta_clipped_ce_1e_6": float(ce_array.mean()),
        "delta_clipped_ce_1e_6_95_task_bootstrap": ce_ci,
        "m1l_ni_upper_rps_le_0_02_descriptive": bool(rps_ci[1] <= 0.02),
        "p_val": "n/a",
        "bootstrap": plan["metadata"],
    }


def crosscheck_frozen_arm(model: str, arm: str, cells: list[dict], pmap: dict[str, float], summary: dict, loader: dict) -> dict:
    tasks = sorted({c["task_id"] for c in cells})
    task_rps, task_ce = [], []
    for tid in tasks:
        sub = [c for c in cells if c["task_id"] == tid]
        task_rps.append(float(np.mean([(pmap[c["id"]] - int(c["y"])) ** 2 for c in sub])))
        task_ce.append(float(np.mean([clip_ce(pmap[c["id"]], int(c["y"])) for c in sub])))
    expected = summary["models"][model]["arms"][arm]
    rps_diff = float(np.max(np.abs(np.asarray(task_rps) - np.asarray(expected["task_rps"]))))
    ce_diff = float(np.max(np.abs(np.asarray(task_ce) - np.asarray(expected["task_ce6"]))))
    strict_k = int(strict_task_values(cells, pmap, tasks).sum())
    strict_match = strict_k == int(expected["strict_k"])
    if loader["missing"] or rps_diff > 1e-12 or ce_diff > 1e-12 or not strict_match:
        raise RuntimeError(f"Frozen prediction cross-check failed for {model}/{arm}: missing={loader['missing']}, rps_diff={rps_diff}, ce_diff={ce_diff}, strict_match={strict_match}")
    return {**loader, "max_abs_task_rps_diff": rps_diff, "max_abs_task_ce_diff": ce_diff, "strict_k": strict_k, "strict_k_match": strict_match}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=RES)
    args = parser.parse_args()
    output_dir = args.output_dir.resolve()

    input_paths = {name: E70 / name for name in EXPECTED_HASHES}
    for model in MODELS:
        input_paths[f"results/preds70_{model}.jsonl"] = RES / f"preds70_{model}.jsonl"
    input_receipt = {}
    for name, path in input_paths.items():
        actual = sha_file(path)
        expected = EXPECTED_HASHES.get(name)
        if expected is not None and actual != expected:
            raise RuntimeError(f"Frozen input hash mismatch for {name}: {actual} != {expected}")
        input_receipt[name] = {"sha256": actual, "expected_sha256": expected, "match": expected is None or actual == expected}

    cells = read_json(E70 / "results/bank70_m1l.json")
    m0l = read_json(E70 / "results/bank70_m0l.json")
    historical_gate = read_json(E70 / "results/gate70_round1.json")
    summary = read_json(E70 / "results/summary70.json")
    tasks = validate_bank(cells)
    symmetry = marginal_symmetry(cells, tasks)
    m0l_receipt = validate_m0l(m0l, tasks)
    original_features = {c["id"]: compute_features(c) for c in cells}
    masked_cells, branch_records = build_masked_bank(cells)
    masked_features = {c["id"]: compute_features(c) for c in masked_cells}
    branch_correct = sum(r["correct"] for r in branch_records)
    if branch_correct != 12:
        raise RuntimeError(f"Prospective branch extractor predicted {branch_correct}/12, expected plan-QA 12/12; inspect extractor before interpretation")
    subsets, plans, indices = build_subsets(cells)

    original_overlap_scores = {name: np.asarray([original_features[c["id"]][name] for c in cells], dtype=float) for name in OVERLAP_SCORERS}
    masked_overlap_scores = {name: np.asarray([masked_features[c["id"]][name] for c in cells], dtype=float) for name in OVERLAP_SCORERS}
    original_overlap = evaluate_score_dict(cells, subsets, plans, indices, original_overlap_scores)
    masked_overlap = evaluate_score_dict(cells, subsets, plans, indices, masked_overlap_scores)

    original_panels, masked_panels = {}, {}
    original_loto, masked_loto = {}, {}
    prediction_receipt = {"schema_version": 1, "original": {"features": original_features, "loto": {}}, "targeted_masked": {"features": masked_features, "loto": {}}}
    for panel in PANELS:
        name = panel["name"]
        original_result = run_loto_panel(cells, panel)
        masked_result = run_loto_panel(masked_cells, panel)
        original_panels[name] = original_result
        masked_panels[name] = masked_result
        original_predictions = (original_result["oof"] >= 0.5).astype(int)
        masked_predictions = (masked_result["oof"] >= 0.5).astype(int)
        original_loto[name] = evaluate_score_dict(cells, subsets, plans, indices, {name: original_result["oof"]}, {name: original_predictions})[name]
        masked_loto[name] = evaluate_score_dict(cells, subsets, plans, indices, {name: masked_result["oof"]}, {name: masked_predictions})[name]
        prediction_receipt["original"]["loto"][name] = {c["id"]: float(original_result["oof"][i]) for i, c in enumerate(cells)}
        prediction_receipt["targeted_masked"]["loto"][name] = {c["id"]: float(masked_result["oof"][i]) for i, c in enumerate(cells)}

    for name, metrics in masked_overlap.items():
        affected = metrics["affected"]
        if abs(affected["auroc"] - 0.5) > 1e-12 or abs(affected["crossed_win"] - 0.5) > 1e-12:
            raise RuntimeError(f"Masked overlap negative control failed for {name}: {affected}")
    for name, metrics in masked_loto.items():
        affected = metrics["affected"]
        if affected["correct"] != 6 or abs(affected["accuracy"] - 0.5) > 1e-12 or abs(affected["auroc"] - 0.5) > 1e-12 or abs(affected["crossed_win"] - 0.5) > 1e-12:
            raise RuntimeError(f"Masked LOTO negative control failed for {name}: {affected}")

    legacy = {}
    for panel in PANELS[:2]:
        result = run_loto_panel(cells, panel, legacy=True)
        side = "program_text" if panel["side"] == "program" else "spec_text"
        correct = int(((result["oof"] >= 0.5).astype(int) == np.asarray([int(c["y"]) for c in cells])).sum())
        historical = historical_gate["loto_single_sided"][side]
        interval = cp_interval(correct, len(cells))
        match = correct == historical["correct"] and abs(interval[1] - historical["cp95_hi"]) <= 1e-15
        if not match:
            raise RuntimeError(f"Legacy reproduction mismatch for {side}: {correct}/64 upper {interval[1]} vs {historical}")
        legacy[side] = {"correct": correct, "n": len(cells), "accuracy": correct / len(cells), "cp95": interval, "historical": historical, "match": match, "classifier_fits": result["classifier_fits"], "vectorizer_fits": result["vectorizer_fits"], "fit_scope": "global vectorizer; reproduction only, not new train/test-clean evidence"}

    instructions = prompt_instructions()
    frozen_models = {}
    arm_coverage = {}
    for model in MODELS:
        frozen_models[model] = {"arms": {}, "h70c_m1l_delta": {}}
        arm_coverage[model] = {}
        maps = {}
        for arm in ARMS:
            pmap, loader = load_frozen_arm(model, arm, cells, instructions)
            crosscheck = crosscheck_frozen_arm(model, arm, cells, pmap, summary, loader)
            maps[arm] = pmap
            arm_coverage[model][arm] = crosscheck
            frozen_models[model]["arms"][arm] = {}
            for subset_name in ("affected", "unaffected"):
                subcells = subsets[subset_name]
                frozen_models[model]["arms"][arm][subset_name] = frozen_subset_metrics(subcells, pmap, plans[subset_name])
        for subset_name in ("affected", "unaffected"):
            subcells = subsets[subset_name]
            frozen_models[model]["h70c_m1l_delta"][subset_name] = frozen_delta_metrics(subcells, maps["default_m1l"], maps["abstain_generic_m1l"], plans[subset_name])
        shared_ids = set(maps["default_m1l"]) & set(maps["abstain_generic_m1l"])
        affected_ids = {c["id"] for c in subsets["affected"]}
        arm_coverage[model]["shared_cell_ids"] = len(shared_ids)
        arm_coverage[model]["affected_shared_cell_ids"] = len(shared_ids & affected_ids)
        if len(shared_ids) != 64 or len(shared_ids & affected_ids) != 12:
            raise RuntimeError(f"M1L arm cell coverage failed for {model}")

    single_names = [p["name"] for p in PANELS[:2]]
    new_original_gate = bool(symmetry["balance_ok"] and symmetry["max_mi"] < 1e-9 and all(original_loto[name]["overall"]["accuracy_cp95"][1] <= 0.60 for name in single_names))
    new_amended_gate = bool(symmetry["balance_ok"] and symmetry["max_mi"] < 1e-9 and all(original_loto[name]["overall"]["accuracy"] <= 0.5001 for name in single_names))
    historical_original_gate = bool(historical_gate["balance_ok"] and historical_gate["max_mi"] < 1e-9 and all(v["cp95_hi"] <= 0.60 for v in historical_gate["loto_single_sided"].values()))
    historical_amended_gate = bool(historical_gate["balance_ok"] and historical_gate["max_mi"] < 1e-9 and all(v["acc"] <= 0.5001 for v in historical_gate["loto_single_sided"].values()))

    panel_receipt = {}
    for panel in PANELS:
        name = panel["name"]
        panel_receipt[name] = {
            "spec": {k: (list(v) if isinstance(v, tuple) else v) for k, v in panel.items()},
            "original": {
                "metrics": original_loto[name],
                "folds": original_panels[name]["folds"],
                "classifier_fits": original_panels[name]["classifier_fits"],
                "vectorizer_fits": original_panels[name]["vectorizer_fits"],
            },
            "targeted_masked": {
                "metrics": masked_loto[name],
                "folds": masked_panels[name]["folds"],
                "classifier_fits": masked_panels[name]["classifier_fits"],
                "vectorizer_fits": masked_panels[name]["vectorizer_fits"],
            },
            "gate_scope": "single_sided_formal" if name in single_names else "joint_diagnostic_only",
            "original_overall_criteria": {
                "cp95_upper_le_0_60": bool(original_loto[name]["overall"]["accuracy_cp95"][1] <= 0.60),
                "accuracy_le_0_5001": bool(original_loto[name]["overall"]["accuracy"] <= 0.5001),
            },
        }

    branch_cells = [{k: v for k, v in record.items() if k not in {"masked_program_text", "masked_spec_text"}} for record in branch_records]
    receipt = {
        "schema_version": 1,
        "amendment": "AMENDMENT_02_JOINT_DIAGNOSTICS_12-25-2026.md",
        "status": "DIAGNOSTICS_COMPLETE__NEGATIVE_AND_INCONCLUSIVE_FINDINGS_PRESERVED__NO_GATE_CLOSURE_CLAIM",
        "base_git": "82ed00c5",
        "runtime": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__, "sklearn": sklearn.__version__, "platform": platform.platform()},
        "inputs": input_receipt,
        "constants": {"seed": SEED, "bootstrap_draws": B_BOOT, "mask": MASK, "affected_tasks": list(AFFECTED_TASKS), "classifier_features": list(CLASSIFIER_FEATURES), "overlap_scorers": list(OVERLAP_SCORERS)},
        "bank_validation": {"n_tasks": len(tasks), "n_cells": len(cells), "tasks": tasks, "marginal_symmetry": symmetry, "m0l": m0l_receipt},
        "arm_text_sharing": {
            "constructor": "scripts/run_judges70.py build_queue iterates both rubrics over the same M1L rows and calls build_prompt with the same program_text and spec_text; only instructions differ",
            "constructor_sha256": input_receipt["scripts/run_judges70.py"]["sha256"],
            "cell_text_hash": "sha256(program_text + '\\n###SPEC###\\n' + spec_text)",
            "models": arm_coverage,
        },
        "branch_literal": {
            "n_cells": len(branch_records),
            "correct": branch_correct,
            "accuracy": branch_correct / len(branch_records),
            "cp95": cp_interval(branch_correct, len(branch_records)),
            "exact_binomial_two_sided_p": float(binomtest(branch_correct, len(branch_records), 0.5).pvalue),
            "named_null": "branch-literal exact-match accuracy=0.5",
            "cells": branch_cells,
            "mask": {
                "n_masked_cells": len(branch_records),
                "n_unaffected_cells_byte_identical": sum(1 for before, after in zip(cells, masked_cells) if before["task_id"] not in AFFECTED_TASKS and before == after),
                "identical_joint_text_tasks": [tid for tid in AFFECTED_TASKS if len({joint_text(c) for c in masked_cells if c["task_id"] == tid}) == 1],
                "negative_control": "PASS: every masked affected overlap scorer has AUROC/crossed-win 0.5; every masked affected LOTO panel has 6/12 correct and AUROC/crossed-win 0.5",
            },
        },
        "overlap": {"original": original_overlap, "targeted_masked": masked_overlap},
        "loto": panel_receipt,
        "legacy_reproduction": legacy,
        "gates": {
            "historical": {"original_cp95_upper_le_0_60_pass": historical_original_gate, "amended_accuracy_le_0_5001_pass": historical_amended_gate, "recorded": historical_gate},
            "fold_fitted_single_sided": {"original_cp95_upper_le_0_60_pass": new_original_gate, "amended_accuracy_le_0_5001_pass": new_amended_gate, "balance_ok": symmetry["balance_ok"], "max_mi": symmetry["max_mi"]},
            "joint_scope": "Diagnostic-only; Amendment 02 creates no retroactive joint pass/fail gate",
            "original_gate_closure_claimed": False,
        },
        "frozen_model_sensitivity": frozen_models,
        "claim_scope": {
            "h70a": "NARROWED: performance on this crossed bank in the presence of measured branch-literal cues; not branch-literal-independent semantic reasoning",
            "h70c_m1l_non_inferiority": "NARROWED: same bank and cue limitation; masked diagnostics do not deconfound the original model calls",
            "h70b_and_h70c_m0l": "Separate stubbed construction; do not generalize M0L to M1L",
            "mask_interpretation": "Targeted mask is a negative control, not proof of the mechanism used by frozen models",
        },
        "reproduction": {"command": "python3 scripts/joint_diagnostics70.py", "timestamp_in_json": False, "strict_json": True},
    }
    write_json(output_dir / "joint_diagnostics70.json", receipt)
    write_json(output_dir / "joint_diagnostics70_predictions.json", prediction_receipt)

    for name, path in input_paths.items():
        if sha_file(path) != input_receipt[name]["sha256"]:
            raise RuntimeError(f"Frozen input changed during run: {name}")
    print(f"DIAGNOSTICS COMPLETE: branch={branch_correct}/12; panels={len(PANELS)} x 2 banks x 16 folds; legacy=match; masked negative control=PASS")
    print(f"GATES: historical original={historical_original_gate}, historical amended={historical_amended_gate}; fold-fitted original={new_original_gate}, fold-fitted amended={new_amended_gate}")
    for name in single_names + [p["name"] for p in PANELS[2:]]:
        overall = original_loto[name]["overall"]
        print(f"{name}: {overall['correct']}/64 acc={overall['accuracy']:.6f} CP95=[{overall['accuracy_cp95'][0]:.6f},{overall['accuracy_cp95'][1]:.6f}] AUROC={overall['auroc']:.6f}")
    print(f"WROTE {output_dir / 'joint_diagnostics70.json'}")
    print(f"WROTE {output_dir / 'joint_diagnostics70_predictions.json'}")


if __name__ == "__main__":
    main()
