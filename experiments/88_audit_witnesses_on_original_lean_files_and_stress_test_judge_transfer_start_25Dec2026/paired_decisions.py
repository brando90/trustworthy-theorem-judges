"""Replay paired decisions from saved experiment 79 and 80 scores and flags.

Run with Python 3 and NumPy. Only metadata, frozen labels, forecast probabilities
and verification flags enter this calculation. It makes no model or prover calls.
"""

import hashlib
import json
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
MODELS = ("claude-opus-5-5", "gemini-4-neon-high", "gpt-6-astra")
LABELS = {"equiv_rewrite": 1, "no_neg_unsound": 0, "wrong_prog_incomplete": 0}
SEED = 2026122588
DRAWS = 10_000
N_TASKS = 24


def require(condition, message):
    if not condition:
        raise ValueError(message)


def results_path(root, number):
    dirs = [
        p / "results"
        for pattern in (f"{number}_*", f"archive/{number}_*")
        for p in (root / "experiments").glob(pattern)
        if (p / "results").is_dir()
    ]
    require(len(dirs) == 1, f"Expected exactly one results directory for {number}")
    return dirs[0]


def load_scores(root, path, hashes, model=None, mode=None, receipts=False):
    data = path.read_bytes()
    hashes[str(path.relative_to(root))] = hashlib.sha256(data).hexdigest()
    scores = {}
    for line in data.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        if mode and row["mode"] != mode:
            continue
        if not receipts and row["status"] != "ok":
            continue
        require(
            row["model"] in MODELS and (not model or row["model"] == model),
            "Model mismatch",
        )
        key = (row["model"], row["item_id"])
        require(key not in scores, "Duplicate successful prediction or receipt")
        variant = row["variant"]
        require(variant in LABELS and row["y"] == LABELS[variant], "Label mismatch")
        prob = row["p_sound" if mode else "p_valid"]
        require(type(prob) in (int, float) and 0 <= prob <= 1, "Invalid probability")
        flag = row["verified"] if receipts else None
        if receipts:
            require(
                type(flag) is bool and (not flag or prob < 0.5),
                "Inconsistent certified flag",
            )
        scores[key] = ((row["task_id"], variant, row["y"]), prob, flag)
    return scores


def paired_rows(root, hashes):
    text, witness = {}, {}
    exp79, exp80 = results_path(root, 79), results_path(root, 80)
    for model in MODELS:
        text.update(
            load_scores(root, exp79 / f"preds79_{model}.jsonl", hashes, model, "M2")
        )
        witness.update(
            load_scores(root, exp80 / f"preds80_{model}.jsonl", hashes, model)
        )
    checks = load_scores(
        root, exp80 / "witness_receipts80.jsonl", hashes, receipts=True
    )
    require(text.keys() == witness.keys() == checks.keys(), "Unmatched records")
    items = {item for model, item in text if model == MODELS[0]}
    require(len(items) == N_TASKS * len(LABELS), "Unexpected number of distinct items")
    require(
        set(text) == {(m, i) for m in MODELS for i in items}, "Incomplete model panel"
    )
    for key, (meta, _, _) in text.items():
        require(
            meta == witness[key][0] == checks[key][0] == text[MODELS[0], key[1]][0],
            "Task, variant or label mismatch",
        )
        require(witness[key][1] == checks[key][1], "Receipt probability mismatch")
    by_pair = {text[MODELS[0], item][0][:2]: item for item in items}
    tasks = sorted({task for task, _ in by_pair})
    require(
        len(tasks) == N_TASKS
        and len(by_pair) == len(items)
        and set(by_pair) == {(t, v) for t in tasks for v in LABELS},
        "Expected one item per task and variant",
    )
    for model in MODELS:
        keys = [(model, by_pair[t, v]) for t in tasks for v in LABELS]
        shape = (N_TASKS, len(LABELS))
        yield (
            model,
            np.array([text[k][1] for k in keys]).reshape(shape),
            np.array([witness[k][1] for k in keys]).reshape(shape),
            np.array([checks[k][2] for k in keys], dtype=bool).reshape(shape),
        )


def interval(values, indices):
    # One row per task. Resample all variants and both systems together.
    by_task = values.mean(axis=1)
    boot = by_task[indices].mean(axis=1)
    return {
        "mean": float(by_task.mean()),
        "paired_task_bootstrap_95": np.quantile(boot, [0.025, 0.975]).tolist(),
    }


def transitions(before, after, indices):
    n = int(before.sum())
    both = int((before & after).sum())
    return {
        "before": n,
        "after": int(after.sum()),
        "both": both,
        "before_only": n - both,
        "after_only": int((~before & after).sum()),
        "neither": int((~before & ~after).sum()),
        "retained_fraction_of_before": both / n if n else None,
        "flag_rate_after_minus_before": interval(after.astype(float) - before, indices),
    }


def analyze(text, witness, verified, indices):
    flags = {"text": text < 0.5, "witness": witness < 0.5, "verified": verified}
    comparisons = {}
    groups = {name: [j] for j, name in enumerate(LABELS)}
    groups["all_defects"] = [j for j, y in enumerate(LABELS.values()) if y == 0]
    for group, cols in groups.items():
        comparisons[group] = {
            "items": N_TASKS * len(cols),
            **{
                f"{a}_to_{b}": transitions(
                    flags[a][:, cols], flags[b][:, cols], indices
                )
                for a, b in (
                    ("text", "witness"),
                    ("witness", "verified"),
                    ("text", "verified"),
                )
            },
        }
    # A missing certificate is no proof of validity. Leave the forecast alone.
    probs = {
        "text": text,
        "witness": witness,
        "text_fallback": np.where(verified, 0.0, text),
        "witness_fallback": np.where(verified, 0.0, witness),
    }
    y = np.array(list(LABELS.values()))
    losses = {k: (p - y) ** 2 for k, p in probs.items()}
    return {
        "n_tasks": N_TASKS,
        "n_items": int(text.size),
        "flags_by_stratum": comparisons,
        "binary_rps": {k: interval(v, indices) for k, v in losses.items()},
        "paired_binary_rps_differences": {
            f"{a}_minus_{b}": interval(losses[a] - losses[b], indices)
            for a, b in (
                ("witness", "text"),
                ("text_fallback", "text"),
                ("witness_fallback", "witness"),
                ("witness_fallback", "text"),
            )
        },
        "verified_overrides_changing_text_decision": int(
            (verified & ~flags["text"]).sum()
        ),
        "verified_overrides_changing_witness_decision": int(
            (verified & ~flags["witness"]).sum()
        ),
    }


def main():
    root = next(p for p in HERE.parents if (p / "experiments/README.md").is_file())
    hashes = {}
    indices = np.random.default_rng(SEED).integers(0, N_TASKS, (DRAWS, N_TASKS))
    report = {
        "scope": "Post hoc paired comparison on the same 24 tasks. Prompts differ.",
        "flag_rule": "Text and witness flag p(valid) < 0.5. Verified uses only saved true flags.",
        "retention": "Both divided by before. Null when before has no flags.",
        "fallback": "p(valid) = 0 if verified. Otherwise keep the named forecast.",
        "binary_rps": "Mean squared probability error. Lower is better.",
        "uncertainty": "Percentile intervals resample whole tasks. Constant observed differences "
        "give point intervals, which do not imply population certainty.",
        "bootstrap": {"seed": SEED, "draws": DRAWS, "unit": "task", "paired": True},
        "models": {
            m: analyze(t, w, v, indices) for m, t, w, v in paired_rows(root, hashes)
        },
        "sha256": hashes,
    }
    (HERE / "paired_decisions.json").write_text(
        json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    )


if __name__ == "__main__":
    main()
