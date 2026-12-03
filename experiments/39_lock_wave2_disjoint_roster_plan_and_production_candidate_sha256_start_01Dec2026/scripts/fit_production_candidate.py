#!/usr/bin/env python3
"""Pin the single-vector pre-Wave-2 production candidate package (Experiment 39, Gate G2).

CPU only. No model, API, prover or network call. Uses only DEV_HISTORY_445
(175 artifacts, 50 tasks, 445 ratings); no Wave-2 data exists or is read.

Fits on all 175 artifacts:
  (a) candidate_fsc_v1_full50_modal: Experiment 29 Ordinal (cumulative logit) on
      astra, opus, h4_astra, h4_argon, h4_opus, thm_ratio, excess_thm_log,
      ident_jaccard, edit_similarity; CE, alpha=0, mix=0.25, T=1.0, pooled constant.
  (b) fg8_3fam_struct_full50: Experiment 28/34 (M+K) calibrator, FG8 dists
      (h4_astra, h4_argon, h4_opus) and FG8 features; CE, alpha=0.3, alpha_a=0.05,
      dirichlet_eta=0.0, use_quad=True, no set-aware prior.

Each is fitted twice from scratch (G2 requires max_abs_diff == 0.0), replayed from
the saved parameter file, and checked for valid 6-category distributions.
Reference diagnostic metrics are out-of-fold on the Experiment 28/29 cv5_fold draw
(same fixed spec in every fold), with 10,000 task-cluster bootstrap draws, seed 20261127.
In-sample full-50 scores are also reported, labeled optimistic.

    python3 scripts/fit_production_candidate.py
"""
from __future__ import annotations

import csv
import hashlib
import json
import platform
import socket
import sys
import time
from pathlib import Path

import numpy as np
import scipy
from scipy import optimize

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
ROOT = EXP.parents[1]
EXP28 = ROOT / "experiments/28_multi_family_distributional_judge_and_open_weight_lora_on_new_ratings_start_26Nov2026"
EXP29 = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP34 = ROOT / "experiments/34_phase0_cpu_consolidation_and_prospective_amendment_start_29Nov2026"
sys.path.insert(0, str(EXP34 / "scripts"))
sys.path.insert(0, str(EXP29 / "scripts"))
sys.path.insert(0, str(EXP28 / "scripts"))

from lib29 import ce, fit_config, rps, tvd  # noqa: E402
from run_experiment import load_artifacts  # noqa: E402
from freeze_candidate_v1 import max_abs_diff, pack_model, predict_from_pack  # noqa: E402
import data_exp28 as de  # noqa: E402
import distlib as dl  # noqa: E402
from search_inner_cv import build_lp_and_x  # noqa: E402
from run_nested_cv import (  # noqa: E402
    FG8_DKEYS, FG8_FKEYS, assert_h2_free, foldwise_set_aware_constant, load_exp29,
    pack_metrics, paired,
)

DATE = "12-01-2026"
DRAWS = 10000
SEED = 20261127
OUT = EXP / "production_candidate_pre_wave2"
RESULTS = EXP / "results"

PINS = {
    "artifacts_11-27-2026.csv": (EXP29 / "data_11-27-2026/artifacts_11-27-2026.csv",
                                 "4652c33401488c595012ad87430ac4fd3176f34750cf711e290450d2f024b88e"),
    "CANDIDATE.json": (EXP29 / "candidate_judge_v1/CANDIDATE.json",
                       "469777e5e6f2b439dd2701e457886f14c54dc1606e5feb22a61af53a7157389d"),
    "per_artifact_predictions.csv": (EXP29 / "candidate_judge_v1/per_artifact_predictions.csv",
                                     "a9df59394b40e5016d123553fecd884d43084340ffc206c569ce8fad1dc406b8"),
    "nested_cv_445_per_artifact_forecasts_11-29-2026.csv": (
        EXP34 / "results/nested_cv_445_per_artifact_forecasts_11-29-2026.csv",
        "dd6a7cb36f64e105070cf49473ca5342fe21ebab2b02c8b77b97d55d2074bd98"),
}
MODAL_FEATURES = ["astra", "opus", "h4_astra", "h4_argon", "h4_opus",
                  "thm_ratio", "excess_thm_log", "ident_jaccard", "edit_similarity"]
MODAL_SPEC = {
    "family": "ordinal", "feature_set": "h2_h4_struct", "features": MODAL_FEATURES, "sources": [],
    "objective": "ce", "alpha": 0.0, "mix": 0.25, "const_mode": "pooled", "set_aware": False,
    "temperature": 1.0,
}
FG8_SPEC = {"objective": "ce", "alpha": 0.3, "alpha_a": 0.05, "dirichlet_eta": 0.0,
            "use_quad": True, "set_aware_prior": False}
Q_MIN = 1e-6
SUM_TOL = 1e-12

HYGIENE_GATES = [
    {
        "gate": "exp33_phase1_opus_harness_unification",
        "requirement": "Route item091..item100 (claude-opus-5-5) through the same harness as item001..item090 so the h4_opus feature comes from one harness (fixes the Experiment 28 165/10 split).",
        "status": "OPEN_NOT_DONE",
        "needs": "new subscription-lane model calls; out of scope for this CPU task",
        "affects": ["h4_opus feature of both candidates"],
    },
    {
        "gate": "exp33_phase1_agy_argon_label_in_prompt",
        "requirement": "agy_argon (Antigravity / Gemini 4 Argon) must pass Karpathy label-in-prompt sanity >= 0.99 (last recorded r = 0.622, MAE = 0.668).",
        "status": "OPEN_NOT_DONE",
        "needs": "new subscription-lane model calls; out of scope for this CPU task",
        "affects": ["h4_argon feature of both candidates"],
    },
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TrackedMK(dl.MKCalibrator):
    """MKCalibrator.fit copied verbatim, additionally keeping the optimizer result."""

    def fit(self, lp_stack, x, is_new, p_emp):
        self.mu = x.mean(axis=0) if x.shape[1] > 0 else np.zeros(0)
        self.sd = (x.std(axis=0) + 1e-8) if x.shape[1] > 0 else np.zeros(0)
        z = (x - self.mu) / self.sd if x.shape[1] > 0 else np.zeros((len(p_emp), 0))
        m_dist, d_feat = lp_stack.shape[1], z.shape[1]
        self.p_global = dl.smooth(p_emp.mean(axis=0), eps=dl.EPS)
        self.p_by_set = {}
        for flag in (0.0, 1.0):
            mask = is_new == flag
            self.p_by_set[flag] = dl.smooth(p_emp[mask].mean(axis=0), eps=dl.EPS) if mask.any() else self.p_global
        theta0 = np.zeros(6 + m_dist + d_feat * (2 if self.use_quad else 1), dtype=np.float64)
        res = optimize.minimize(lambda th: self.loss_and_grad(th, lp_stack, z, p_emp), theta0,
                                method="L-BFGS-B", jac=True)
        self.theta = res.x
        self.optimizer_success = bool(res.success)
        self.optimizer_message = str(res.message)
        self.train_loss = float(res.fun)
        self.n_iter = int(res.nit)
        return self


def fit_fg8(lp, x, is_new, P, cls=TrackedMK):
    return cls(**FG8_SPEC).fit(lp, x, is_new, P)


def pack_fg8(cal: TrackedMK) -> dict:
    return {
        "family": "mk_logit_pool_calibrator",
        "dist_keys": FG8_DKEYS,
        "feature_keys": FG8_FKEYS,
        **FG8_SPEC,
        "theta": [float(v) for v in cal.theta],
        "theta_layout": "a[6] (centered at use), tau[len(dist_keys)], w1[len(feature_keys)], w2[len(feature_keys)]",
        "mu": {k: float(v) for k, v in zip(FG8_FKEYS, cal.mu)},
        "sd": {k: float(v) for k, v in zip(FG8_FKEYS, cal.sd)},
        "p_global": [float(v) for v in cal.p_global],
        "optimizer_success": cal.optimizer_success,
        "optimizer_message": cal.optimizer_message,
        "train_loss": cal.train_loss,
        "n_iter": cal.n_iter,
    }


def predict_fg8_from_pack(packed: dict, lp, x) -> np.ndarray:
    """Replay MKCalibrator.predict from saved parameters only. No optimizer."""
    cal = dl.MKCalibrator(**{k: packed[k] for k in FG8_SPEC})
    cal.theta = np.array(packed["theta"])
    cal.mu = np.array([packed["mu"][k] for k in packed["feature_keys"]])
    cal.sd = np.array([packed["sd"][k] for k in packed["feature_keys"]])
    cal.p_global = np.array(packed["p_global"])
    cal.p_by_set = {0.0: cal.p_global, 1.0: cal.p_global}
    return cal.predict(lp, x, np.zeros(len(lp)))


def validity(Q: np.ndarray) -> dict:
    return {
        "n_rows": int(Q.shape[0]),
        "n_categories": int(Q.shape[1]),
        "min_q": float(Q.min()),
        "max_abs_sum_minus_1": float(np.max(np.abs(Q.sum(axis=1) - 1.0))),
        "rows_with_q_below_1e-6": int(np.sum(np.any(Q < Q_MIN, axis=1))),
        "valid": bool(Q.shape[1] == 6 and Q.min() >= Q_MIN and np.max(np.abs(Q.sum(axis=1) - 1.0)) <= SUM_TOL),
    }


def write_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2) + "\n")


def write_forecasts(path: Path, D, Q):
    with path.open("w", newline="") as handle:
        w = csv.writer(handle, lineterminator="\n")
        w.writerow(["item", "task", "set", *[f"q{k}" for k in range(6)]])
        for i in range(len(D["item"])):
            w.writerow([D["item"][i], D["task"][i], D["set"][i], *[repr(float(v)) for v in Q[i]]])


def load_exp34_model(items, name):
    by = {}
    with PINS["nested_cv_445_per_artifact_forecasts_11-29-2026.csv"][0].open(newline="") as h:
        for r in csv.DictReader(h):
            if r["model"] == name:
                by[r["item"]] = np.array([float(r[f"q{k}"]) for k in range(6)])
    return np.stack([by[i] for i in items])


def load_candidate(items):
    by = {}
    with PINS["per_artifact_predictions.csv"][0].open(newline="") as h:
        for r in csv.DictReader(h):
            by[r["item"]] = np.array([float(r[f"judge_p{k}"]) for k in range(6)])
    return np.stack([by[i] for i in items])


def main() -> int:
    t0 = time.time()
    input_sha = {}
    for name, (path, want) in PINS.items():
        got = sha256(path)
        input_sha[name] = {"path": str(path.relative_to(ROOT)), "sha256": got, "pinned": want, "match": got == want}
    if not all(v["match"] for v in input_sha.values()):
        print(json.dumps(input_sha, indent=2))
        raise SystemExit("input SHA-256 mismatch; stopping before any fit")

    # ---------------- (a) candidate_fsc_v1_full50_modal ----------------
    D = load_artifacts("all")
    n = len(D["item"])
    n_ratings = int(D["C"].sum())
    if n != 175 or len(set(D["task"].tolist())) != 50 or n_ratings != 445:
        raise RuntimeError((n, len(set(D["task"].tolist())), n_ratings))
    idx = np.arange(n)
    m1 = fit_config(D, idx, MODAL_SPEC)
    m2 = fit_config(D, idx, MODAL_SPEC)
    p1, p2 = pack_model(m1, MODAL_SPEC), pack_model(m2, MODAL_SPEC)
    for p in (p1, p2):
        p.update({"version": "candidate_fsc_v1_full50_modal", "n_fit_artifacts": n, "n_fit_tasks": 50,
                  "n_fit_ratings": n_ratings, "fit_pool": "DEV_HISTORY_445 (all 175 artifacts)",
                  "wave2_data_used": False})
    Qa1 = m1.predict(D, idx, 1.0)
    Qa2 = m2.predict(D, idx, 1.0)
    Qa_replay = predict_from_pack(D, idx, p1)
    a_param_diff, a_where = max_abs_diff(p1, p2)
    a_pred_diff = float(np.max(np.abs(Qa1 - Qa2)))
    a_replay_diff = float(np.max(np.abs(Qa_replay - Qa1)))

    # ---------------- (b) fg8_3fam_struct_full50 ----------------
    assert_h2_free(FG8_DKEYS + FG8_FKEYS)
    D28 = de.load_bundle(include_test=True, require_complete=True)
    if list(D28["item"]) != list(D["item"]):
        order = {it: i for i, it in enumerate(D28["item"])}
        perm = np.array([order[it] for it in D["item"]])
    else:
        perm = np.arange(n)
    lp, x = build_lp_and_x(D28, FG8_DKEYS, FG8_FKEYS)
    lp, x = lp[perm], x[perm]
    is_new = D28["is_new"][perm]
    P28 = D28["P"][perm]
    if float(np.max(np.abs(P28 - D["P"]))) != 0.0:
        raise RuntimeError("Experiment 28 and 29 human distributions differ")
    c1 = fit_fg8(lp, x, is_new, P28)
    c2 = fit_fg8(lp, x, is_new, P28)
    c_lib = fit_fg8(lp, x, is_new, P28, cls=dl.MKCalibrator)
    q1, q2 = pack_fg8(c1), pack_fg8(c2)
    for q in (q1, q2):
        q.update({"version": "fg8_3fam_struct_full50", "n_fit_artifacts": n, "n_fit_tasks": 50,
                  "n_fit_ratings": n_ratings, "fit_pool": "DEV_HISTORY_445 (all 175 artifacts)",
                  "wave2_data_used": False, "h2_free": True, "h3_free": True})
    Qb1 = c1.predict(lp, x, is_new)
    Qb2 = c2.predict(lp, x, is_new)
    Qb_replay = predict_fg8_from_pack(q1, lp, x)
    b_param_diff, b_where = max_abs_diff(q1, q2)
    b_pred_diff = float(np.max(np.abs(Qb1 - Qb2)))
    b_replay_diff = float(np.max(np.abs(Qb_replay - Qb1)))
    b_lib_diff = float(np.max(np.abs(c_lib.theta - c1.theta)))

    # ---------------- reference out-of-fold diagnostics (fixed spec per fold) ----------------
    folds = D["cv5_fold"]
    Qa_oof = np.zeros((n, 6))
    Qb_oof = np.zeros((n, 6))
    oof_success = {"candidate_fsc_v1_full50_modal": [], "fg8_3fam_struct_full50": []}
    for f in range(5):
        te, tr = np.where(folds == f)[0], np.where(folds != f)[0]
        if set(D["task"][te]) & set(D["task"][tr]):
            raise RuntimeError("task leakage")
        mf = fit_config(D, tr, MODAL_SPEC)
        Qa_oof[te] = mf.predict(D, te, 1.0)
        oof_success["candidate_fsc_v1_full50_modal"].append(bool(mf.optimizer_success))
        cf = fit_fg8(lp[tr], x[tr], is_new[tr], P28[tr])
        Qb_oof[te] = cf.predict(lp[te], x[te], is_new[te])
        oof_success["fg8_3fam_struct_full50"].append(cf.optimizer_success)

    D34 = load_exp34()
    Qconst = load_exp34_model(D["item"], "constant_set")
    Qconst_recomputed = foldwise_set_aware_constant(D34)
    Qcand = load_candidate(D["item"])
    Qfg8_e34 = load_exp34_model(D["item"], "FG8_3fam_struct")
    P, tasks, sets = D["P"], D["task"], D["set"]
    forecasts = {
        "constant_set_foldwise": ("out-of-fold", Qconst),
        "candidate-fsc-v1_published_oof": ("out-of-fold (5 nested specs)", Qcand),
        "candidate_fsc_v1_full50_modal__oof_spec": ("out-of-fold (fixed modal spec)", Qa_oof),
        "fg8_3fam_struct_full50__oof_spec": ("out-of-fold (fixed spec)", Qb_oof),
        "candidate_fsc_v1_full50_modal__in_sample": ("in-sample, optimistic", Qa1),
        "fg8_3fam_struct_full50__in_sample": ("in-sample, optimistic", Qb1),
    }
    metrics = {}
    for name, (kind, Q) in forecasts.items():
        metrics[name] = {"kind": kind, **pack_metrics(P, Q, tasks, sets, draws=DRAWS, seed=SEED)}
        if name != "constant_set_foldwise":
            metrics[name]["paired_vs_constant_set_foldwise"] = paired(P, Q, Qconst, tasks, sets, draws=DRAWS, seed=SEED)
    modal_pub = json.loads((EXP29 / "candidate_judge_v1/uniform_modal_sensitivity.json").read_text())
    alignment = {
        "modal_oof_pooled_RPS_vs_exp29_uniform_modal_sensitivity": {
            "ours": metrics["candidate_fsc_v1_full50_modal__oof_spec"]["cohorts"]["pooled"]["RPS"]["point"],
            "published": modal_pub["models"]["uniform_modal"]["cohorts"]["pooled"]["RPS"]["point"],
        },
        "fg8_oof_vs_exp34_FG8_3fam_struct_forecasts_max_abs_diff": float(np.max(np.abs(Qb_oof - Qfg8_e34))),
        "constant_csv_vs_recomputed_max_abs_diff": float(np.max(np.abs(Qconst - Qconst_recomputed))),
    }
    a = alignment["modal_oof_pooled_RPS_vs_exp29_uniform_modal_sensitivity"]
    a["abs_diff"] = abs(a["ours"] - a["published"])

    va, vb = validity(Qa1), validity(Qb1)
    g2 = {
        "candidate_fsc_v1_full50_modal": {
            "optimizer_success": [bool(m1.optimizer_success), bool(m2.optimizer_success)],
            "fresh_refit_param_max_abs_diff": a_param_diff, "where": a_where,
            "fresh_refit_prediction_max_abs_diff": a_pred_diff,
            "replay_from_parameter_file_max_abs_diff": a_replay_diff,
            "validity": va,
        },
        "fg8_3fam_struct_full50": {
            "optimizer_success": [c1.optimizer_success, c2.optimizer_success],
            "optimizer_message": c1.optimizer_message,
            "fresh_refit_param_max_abs_diff": b_param_diff, "where": b_where,
            "fresh_refit_prediction_max_abs_diff": b_pred_diff,
            "replay_from_parameter_file_max_abs_diff": b_replay_diff,
            "tracked_vs_library_fit_theta_max_abs_diff": b_lib_diff,
            "validity": vb,
        },
        "reference_oof_complete": {k: f"{v['n_artifacts']}/175 artifacts, {v['n_tasks']}/50 tasks"
                                   for k, v in metrics.items()},
        "oof_fold_optimizer_success": oof_success,
    }
    g2_pass = True
    for k in ("candidate_fsc_v1_full50_modal", "fg8_3fam_struct_full50"):
        b = g2[k]
        ok = (all(b["optimizer_success"]) and b["fresh_refit_param_max_abs_diff"] == 0.0
              and b["fresh_refit_prediction_max_abs_diff"] == 0.0 and b["validity"]["valid"]
              and b["replay_from_parameter_file_max_abs_diff"] <= 1e-12)
        b["pass"] = bool(ok)
        g2_pass &= ok
    g2_pass &= all(v["n_artifacts"] == 175 and v["n_tasks"] == 50 for v in metrics.values())
    g2["G2_pass"] = bool(g2_pass)

    # ---------------- write package ----------------
    OUT.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    files = {
        "candidate_fsc_v1_full50_modal_parameters.json": p1,
        "fg8_3fam_struct_full50_parameters.json": q1,
    }
    for fname, obj in files.items():
        write_json(OUT / fname, obj)
    write_forecasts(OUT / "candidate_fsc_v1_full50_modal_in_sample_forecasts.csv", D, Qa1)
    write_forecasts(OUT / "fg8_3fam_struct_full50_in_sample_forecasts.csv", D, Qb1)
    env = {
        "host": socket.gethostname(), "python": platform.python_version(),
        "numpy": np.__version__, "scipy": scipy.__version__,
        "note": "no model, python on " + socket.gethostname(),
        "runtime_seconds": round(time.time() - t0, 1),
    }
    pkg_files = sorted(p.name for p in OUT.iterdir() if p.is_file() and p.name != "PRODUCTION_CANDIDATE_MANIFEST.json")
    manifest = {
        "experiment_id": 39,
        "date": DATE,
        "package": "production_candidate_pre_wave2",
        "status": "PINNED_PRE_WAVE2__NOT_DEPLOYABLE_UNTIL_HYGIENE_GATES_PASS",
        "fit_pool": "DEV_HISTORY_445: 175 artifacts, 50 tasks, 445 ratings; zero Wave-2 data",
        "candidates": {
            "candidate_fsc_v1_full50_modal": {
                "role": "primary single-vector production candidate (modal candidate-fsc-v1 spec)",
                "spec": {k: MODAL_SPEC[k] for k in ("family", "features", "objective", "alpha", "mix", "temperature", "const_mode")},
                "parameter_file": "candidate_fsc_v1_full50_modal_parameters.json",
                "uses_h2_features": True,
            },
            "fg8_3fam_struct_full50": {
                "role": "all-frontier H2-free/H3-free comparator head",
                "spec": {"dist_keys": FG8_DKEYS, "feature_keys": FG8_FKEYS, **FG8_SPEC},
                "parameter_file": "fg8_3fam_struct_full50_parameters.json",
                "uses_h2_features": False,
            },
        },
        "file_sha256": {f: sha256(OUT / f) for f in pkg_files},
        "input_sha256": input_sha,
        "upstream_code": {
            "lib29.py": sha256(EXP29 / "scripts/lib29.py"),
            "distlib.py": sha256(EXP28 / "scripts/distlib.py"),
            "fit_production_candidate.py": sha256(Path(__file__)),
        },
        "G2_pass": g2["G2_pass"],
        "remaining_hygiene_gates_before_wave2": HYGIENE_GATES,
        "other_blockers_before_wave2": [
            "Brando Experiment 15 sign-off on m (default 51; see WAVE2_DISJOINT_ROSTER_PLAN_12-01-2026.md)",
            "N5 Part B rater recruitment/dispatch not before 12-11-2026",
            "If a hygiene gate changes any h4 feature, this package must be refit and re-pinned in a new dated manifest before Wave-2 opens",
        ],
        "what_it_is_not": "Not a sealed-test judge, not a Wave-2 confirmation, not a Lean-checked proof of coverage; no differential testing (DT).",
        "environment": env,
        "model_calls": 0,
        "spend_usd": 0.0,
    }
    write_json(OUT / "PRODUCTION_CANDIDATE_MANIFEST.json", manifest)
    receipt = {
        "experiment_id": 39, "date": DATE, "G2": g2, "alignment": alignment,
        "metrics": metrics, "bootstrap": {"draws": DRAWS, "seed": SEED, "unit": "task"},
        "manifest_sha256": sha256(OUT / "PRODUCTION_CANDIDATE_MANIFEST.json"),
        "environment": env, "model_calls": 0, "spend_usd": 0.0,
    }
    write_json(RESULTS / f"g2_production_candidate_and_reference_metrics_{DATE}.json", receipt)
    print("G2", "PASS" if g2["G2_pass"] else "FAIL")
    print(json.dumps({k: {kk: vv for kk, vv in v.items() if kk != "validity"} | {"valid": v["validity"]}
                      for k, v in g2.items() if isinstance(v, dict) and "validity" in v}, indent=1))
    print("alignment", json.dumps(alignment))
    for name, m in metrics.items():
        b = m["cohorts"]["pooled"]
        print(f"{name:45s} RPS {b['RPS']['point']:.4f} CE {b['CE']['point']:.3f} TVD {b['TVD']['point']:.3f}")
    return 0 if g2["G2_pass"] else 1


def load_exp34():
    return load_exp29()


if __name__ == "__main__":
    sys.exit(main())
