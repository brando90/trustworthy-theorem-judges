#!/usr/bin/env python3
"""Experiment 73 Part B: sequential typed Lean verification and full analysis."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.stats import binomtest

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
sys.path.insert(0, str(ROOT / "experiments/68_hard_multistep_ceiling_breaker_and_abstention_under_hardness_start_23Dec2026/scripts"))
sys.path.insert(0, str(E73 / "scripts"))
from analyze68 import clip_ce, exact_signflip_p, fmt_num, fmt_signed, holm_adjust  # noqa: E402
from partA_ensemble73 import load_jsonl_map, run_part_a  # noqa: E402
from run_witness73 import build_queue, sha_bytes  # noqa: E402
import posthoc_intervals73  # noqa: E402
import witness_verifier73 as wv  # noqa: E402

MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
SEED = 2026122373
B_BOOT = 10000
RECEIPT_PATH = RES / "witness_verification_receipts73.json"
VALIDATION_PATH = RES / "witness_receipt_validation73.json"
REQUIRED_RECEIPT_FIELDS = [
    "req_id", "source_exp", "source_id", "task_id", "witness_lean", "sanitized_witness",
    "status", "verified", "returncode", "elapsed_sec", "base_proof_sha256",
    "base_scope_sha256", "snippet_sha256", "full_source_sha256", "reported_theorem",
    "reported_axioms", "stderr_excerpt", "timeout_sec", "lean_invoked",
]


def utc_now() -> str:
    return datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds")


def file_record(path: Path) -> dict:
    return {"path": str(path.relative_to(ROOT)), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def source_hashes() -> dict:
    bank70 = wv.E70 / "results/bank70_m1l.json"
    bank71 = wv.E71 / "results/bank71.json"
    proofs = sorted((wv.E71 / "results/lean_proofs").glob("*.lean"))
    return {
        "bank70": file_record(bank70),
        "bank71": file_record(bank71),
        "predictions73": {model: file_record(RES / f"preds73_{model}.jsonl") for model in MODELS},
        "exp71_proof_files": {path.stem: file_record(path) for path in proofs},
        "runner": file_record(E73 / "scripts/run_witness73.py"),
        "verifier_module": file_record(E73 / "scripts/witness_verifier73.py"),
        "analyzer": file_record(E73 / "scripts/verify_and_analyze73.py"),
        "part_a_analyzer": file_record(E73 / "scripts/partA_ensemble73.py"),
        "post_hoc_analyzer": file_record(E73 / "scripts/posthoc_intervals73.py"),
    }


def load_responses73(reqs: list[dict]) -> tuple[dict[str, dict[str, dict]], dict]:
    expected = {req["req_id"]: req for req in reqs}
    expected_shas = {req["req_id"]: sha_bytes(req["prompt"].encode()) for req in reqs}
    responses: dict[str, dict[str, dict]] = {}
    audit = {"models": {}, "n_expected_per_model": 64, "n_expected_total": 192}
    for model in MODELS:
        path = RES / f"preds73_{model}.jsonl"
        by_req: dict[str, dict] = {}
        attempts = 0
        ignored = Counter()
        issues: list[str] = []
        for line_number, line in enumerate(path.read_text().splitlines(), 1):
            if not line.strip():
                continue
            attempts += 1
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                ignored["invalid_json"] += 1
                continue
            rid = row.get("req_id")
            if row.get("status") != "ok":
                ignored[f"status_{row.get('status')}"] += 1
                continue
            if row.get("model") != model:
                ignored["wrong_model"] += 1
                continue
            if rid not in expected or row.get("prompt_sha256") != expected_shas.get(rid):
                ignored["wrong_request_or_prompt_sha"] += 1
                continue
            req = expected[rid]
            metadata_match = all(row.get(field) == req[field] for field in ("source_exp", "source_id", "task_id", "y"))
            if not metadata_match:
                issues.append(f"line {line_number}: metadata mismatch for {rid}")
                continue
            try:
                probability = float(row.get("p"))
            except (TypeError, ValueError):
                issues.append(f"line {line_number}: invalid probability for {rid}")
                continue
            verdict = row.get("verdict")
            witness = row.get("witness_lean")
            if not math.isfinite(probability) or not 0.0 <= probability <= 1.0 or verdict not in ("sound", "unsound"):
                issues.append(f"line {line_number}: invalid forecast schema for {rid}")
                continue
            if witness is not None and not isinstance(witness, str):
                issues.append(f"line {line_number}: non-string witness for {rid}")
                continue
            witness = witness.strip() if isinstance(witness, str) and witness.strip() else None
            schema = (verdict == "sound" and probability >= 0.5) or (verdict == "unsound" and probability < 0.5 and witness is not None)
            if bool(row.get("schema_consistent")) != schema:
                issues.append(f"line {line_number}: stored schema_consistent mismatch for {rid}")
                continue
            if rid in by_req:
                issues.append(f"line {line_number}: duplicate valid response for {rid}")
                continue
            normalized = dict(row)
            normalized.update({"p": probability, "witness_lean": witness, "schema_consistent": schema})
            by_req[rid] = normalized
        missing = sorted(set(expected) - set(by_req))
        if missing or issues:
            raise RuntimeError(f"{model}: invalid response panel; missing={missing}, issues={issues[:10]}")
        responses[model] = by_req
        audit["models"][model] = {
            "attempts_logged": attempts,
            "n_valid": len(by_req),
            "n_missing": len(missing),
            "ignored_rows": dict(sorted(ignored.items())),
            "issues": issues,
            "prediction_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        }
    audit["n_valid_total"] = sum(len(rows) for rows in responses.values())
    audit["n_attempts_total"] = sum(row["attempts_logged"] for row in audit["models"].values())
    if audit["n_valid_total"] != 192:
        raise RuntimeError(f"Expected 192 valid responses, got {audit['n_valid_total']}")
    return responses, audit


def eligible(row: dict) -> bool:
    return row["p"] < 0.5 and bool(row.get("witness_lean"))


def collect_unique(responses: dict[str, dict[str, dict]]) -> tuple[dict[tuple, dict], dict]:
    unique: dict[tuple, dict] = {}
    n_flagged = 0
    n_sound = 0
    for model in MODELS:
        for rid, row in responses[model].items():
            if row["y"] == 1:
                n_sound += 1
            if not eligible(row):
                continue
            n_flagged += 1
            witness = row["witness_lean"]
            sanitized = wv.sanitize_witness(witness)
            witness_key = sanitized if sanitized is not None else "invalid:" + wv.sha_text(witness)
            key = (row["source_exp"], row["source_id"], witness_key)
            if key not in unique:
                unique[key] = {
                    "source_exp": row["source_exp"],
                    "source_id": row["source_id"],
                    "task_id": row["task_id"],
                    "witness_lean": witness,
                    "sanitized_witness": sanitized,
                    "request_map": [],
                }
            unique[key]["request_map"].append({
                "req_id": rid,
                "model": model,
                "source_exp": row["source_exp"],
                "source_id": row["source_id"],
                "task_id": row["task_id"],
                "y": row["y"],
            })
    ordered = {key: unique[key] for key in sorted(unique)}
    audit = {
        "n_flagged_rows": n_flagged,
        "n_sound_rows": n_sound,
        "n_unique_checks": len(ordered),
        "dedup_key": "(source_exp, source_id, sanitized_witness); invalid lexical forms use invalid:<sha256>",
    }
    if n_flagged != 96 or n_sound != 96 or len(ordered) != 33:
        raise RuntimeError(f"Unexpected frozen response shape: {audit}")
    return ordered, audit


def register_scope(scopes: dict[str, dict], scope: dict) -> None:
    if not scope:
        return
    key = scope["source_scope_key"]
    if key in scopes and scopes[key]["base_scope_sha256"] != scope["base_scope_sha256"]:
        raise RuntimeError(f"Conflicting source scope: {key}")
    scopes[key] = scope


def run_controls() -> tuple[list[dict], dict[str, dict], list[dict], dict]:
    receipts, scopes, parser = wv.run_lean_controls()
    lean_counts = Counter(receipt["status"] for receipt in receipts)
    summary = {
        "n_lean_controls": len(receipts),
        "n_positive": sum(receipt.get("control_role") == "positive" for receipt in receipts),
        "n_negative": sum(receipt.get("control_role") == "negative" for receipt in receipts),
        "n_positive_verified": sum(receipt.get("control_role") == "positive" and receipt["status"] == "verified" for receipt in receipts),
        "n_negative_compile_rejected": sum(receipt.get("control_role") == "negative" and receipt["status"] == "compile_rejected" for receipt in receipts),
        "n_pre_negative": sum(receipt.get("control_role") == "pre_negative" for receipt in receipts),
        "n_pre_negative_compile_rejected": sum(receipt.get("control_role") == "pre_negative" and receipt["status"] == "compile_rejected" for receipt in receipts),
        "n_parser_controls": len(parser),
        "n_parser_pass": sum(receipt["control_pass"] for receipt in parser),
        "status_counts": dict(sorted(lean_counts.items())),
        "all_pass": all(receipt["control_pass"] for receipt in receipts) and all(receipt["control_pass"] for receipt in parser),
    }
    if len(receipts) != 66 or summary["n_positive"] != 32 or summary["n_negative"] != 32 or summary["n_pre_negative"] != 2 or len(parser) != 13:
        raise RuntimeError(f"Unexpected control panel: {summary}")
    return receipts, scopes, parser, summary


def verify_panel(unique: dict[tuple, dict], bank70: dict, bank71: dict) -> tuple[list[dict], dict[str, dict]]:
    receipts: list[dict] = []
    scopes: dict[str, dict] = {}
    for index, (key, item) in enumerate(unique.items(), 1):
        cell = (bank70 if item["source_exp"] == "exp70" else bank71)[item["source_id"]]
        receipt, scope = wv.verify_unique(item["source_exp"], cell, item["witness_lean"], item["request_map"])
        receipt["dedup_key"] = {"source_exp": key[0], "source_id": key[1], "witness_key": key[2]}
        receipts.append(receipt)
        wv.append_receipt_jsonl(receipt)
        register_scope(scopes, scope)
        print(
            f"WITNESS {index}/{len(unique)} {item['source_exp']} {item['source_id']} "
            f"status={receipt['status']} rc={receipt['returncode']} sec={receipt['elapsed_sec']}",
            flush=True,
        )
    return receipts, scopes


def build_request_results(responses: dict[str, dict[str, dict]], unique_receipts: list[dict], bank70: dict, bank71: dict) -> list[dict]:
    by_request: dict[tuple[str, str], dict] = {}
    for receipt in unique_receipts:
        for mapping in receipt["model_source_map"]:
            by_request[(mapping["model"], mapping["req_id"])] = receipt
    output = []
    for model in MODELS:
        for rid, row in sorted(responses[model].items()):
            cell = (bank70 if row["source_exp"] == "exp70" else bank71)[row["source_id"]]
            if eligible(row):
                invocation = by_request[(model, rid)]
                entry = {field: invocation.get(field) for field in REQUIRED_RECEIPT_FIELDS}
                entry.update({
                    "req_id": rid,
                    "req_ids": [rid],
                    "model": model,
                    "model_source_map": [next(item for item in invocation["model_source_map"] if item["req_id"] == rid and item["model"] == model)],
                    "invocation_id": invocation["invocation_id"],
                    "shared_unique_receipt": True,
                    "lean_invoked": invocation["status"] not in ("sanitized_rejected", "source_rejected"),
                    "error": invocation.get("error", ""),
                })
            else:
                if row["y"] == 1 and row["p"] >= 0.5:
                    status = "not_invoked_sound"
                    reason = "Eligibility rule: p >= 0.5 on a sound control; Lean was not invoked."
                elif not row.get("witness_lean"):
                    status = "not_invoked_no_witness"
                    reason = "Eligibility rule: no nonempty witness; Lean was not invoked."
                else:
                    status = "not_invoked_ineligible"
                    reason = "Eligibility rule: witness verification requires p < 0.5 and a nonempty witness."
                prepared = wv.prepare_cell(row["source_exp"], cell)
                entry = {
                    "req_id": rid,
                    "req_ids": [rid],
                    "model": model,
                    "model_source_map": [{"req_id": rid, "model": model, "source_exp": row["source_exp"], "source_id": row["source_id"], "task_id": row["task_id"], "y": row["y"]}],
                    "source_exp": row["source_exp"],
                    "source_id": row["source_id"],
                    "task_id": row["task_id"],
                    "witness_lean": row.get("witness_lean"),
                    "sanitized_witness": None,
                    "status": status,
                    "verified": False,
                    "returncode": None,
                    "elapsed_sec": 0.0,
                    "base_proof_sha256": prepared["base_proof_sha256"],
                    "base_scope_sha256": prepared["base_scope_sha256"],
                    "snippet_sha256": None,
                    "full_source_sha256": None,
                    "reported_theorem": None,
                    "reported_axioms": None,
                    "stderr_excerpt": reason,
                    "timeout_sec": prepared["timeout_sec"],
                    "lean_invoked": False,
                    "error": "",
                }
            output.append(entry)
    return output


def receipt_summary(unique_receipts: list[dict], request_results: list[dict], control_summary: dict, response_audit: dict, unique_audit: dict) -> dict:
    flagged = [row for row in request_results if row["status"] not in ("not_invoked_sound", "not_invoked_no_witness", "not_invoked_ineligible")]
    sound = [row for row in request_results if any(mapping["y"] == 1 for mapping in row["model_source_map"])]
    return {
        "response_audit": response_audit,
        "unique_audit": unique_audit,
        "n_request_receipts": len(request_results),
        "n_flagged_request_receipts": len(flagged),
        "n_unique_invocations": len(unique_receipts),
        "unique_status_counts": dict(sorted(Counter(row["status"] for row in unique_receipts).items())),
        "request_status_counts": dict(sorted(Counter(row["status"] for row in request_results).items())),
        "n_sound_requests": len(sound),
        "n_sound_requests_with_lean_invocation_mapped": sum(bool(row["lean_invoked"]) for row in sound),
        "n_sound_unique_lean_invocations": sum(
            row["status"] not in ("sanitized_rejected", "source_rejected") and any(mapping["y"] == 1 for mapping in row["model_source_map"])
            for row in unique_receipts
        ),
        "controls": control_summary,
        "all_unique_checks_resolved": all(row["status"] not in ("timeout_unresolved", "receipt_invalid", "source_rejected") for row in unique_receipts),
    }


def write_receipt_document(path: Path, phase: str, scopes: dict[str, dict], parser_controls: list[dict], controls: list[dict], unique_receipts: list[dict], request_results: list[dict], summary: dict) -> None:
    document = {
        "schema_version": "1.0",
        "phase": phase,
        "created_utc": utc_now(),
        "lean_version": wv.LEAN_VERSION,
        "lean_path_sha256": wv.sha_text(wv.LEAN_ENV.get("LEAN_PATH", "")),
        "policy": {
            "new_llm_calls": 0,
            "sequential": True,
            "exp70_timeout_sec": wv.EXP70_TIMEOUT_SEC,
            "exp71_timeout_sec": wv.EXP71_TIMEOUT_SEC,
            "allowed_axioms": sorted(wv.ALLOWED_AXIOMS),
            "status_definitions": {
                "verified": "Lean returned 0 and exactly one target #print axioms report listed only allowed axioms",
                "compile_rejected": "Lean returned nonzero; the witness was not certified",
                "sanitized_rejected": "Typed data-only parsing failed closed before Lean was invoked",
                "timeout_unresolved": "Lean exceeded the timeout; neither success nor failure is inferred",
                "axiom_rejected": "Lean returned 0 but the target used a disallowed axiom",
                "receipt_invalid": "Lean returned 0 without one valid target axiom report or emitted sorry evidence",
                "source_rejected": "Trusted source preparation failed closed",
            },
            "source_assembly": "full_source = source_scopes[base_scope_lean] + invocation[snippet_lean] + invocation[namespace_end]",
            "exp71_scope": "Prefix before the semantic-verification marker plus only the target Post_prop definition; exp71_unsound_false, exp71_equiv, exp71_incomplete_implies and suffix #print commands are excluded",
            "control_selection": "Experiment 70 controls are hand-derived from frozen S_A/S_B cells; Experiment 71 controls come from frozen exp71_unsound_false let-bindings; no preds73 row selects a control",
        },
        "source_hashes": source_hashes(),
        "source_scopes": wv.scope_document(scopes),
        "parser_controls": parser_controls,
        "controls": controls,
        "unique_invocations": unique_receipts,
        "request_results": request_results,
        "summary": summary,
    }
    path.write_text(json.dumps(document, indent=2, allow_nan=False) + "\n")


def posthoc_interval(diffs: np.ndarray, indices: np.ndarray) -> list[float]:
    draws = diffs[indices].mean(axis=1)
    return [float(np.quantile(draws, 0.025)), float(np.quantile(draws, 0.975))]


def compute_part_b(reqs: list[dict], responses: dict[str, dict[str, dict]], request_results: list[dict], control_summary: dict) -> tuple[dict, dict]:
    blind70 = {
        model: load_jsonl_map(wv.E70 / f"results/preds70_{model}.jsonl", arm_filter="default_m1l", allow_recover=True, expected_model=model)
        for model in MODELS
    }
    blind71 = {
        model: load_jsonl_map(wv.E71 / f"results/preds71_{model}.jsonl", mode_filter="M1", id_field="item_id", expected_model=model)
        for model in MODELS
    }
    request_map = {(row["model"], row["req_id"]): row for row in request_results}
    part_b: dict[str, dict] = {}
    for model_index, model in enumerate(MODELS):
        model_stats = {
            "attempts_logged": sum(1 for line in (RES / f"preds73_{model}.jsonl").read_text().splitlines() if line.strip()),
            "n_expected": 64,
            "n_valid": len(responses[model]),
            "n_missing": 64 - len(responses[model]),
            "by_source": {},
        }
        for source_index, source in enumerate(("exp70", "exp71")):
            expected = [req for req in reqs if req["source_exp"] == source]
            rows = [row for row in responses[model].values() if row["source_exp"] == source]
            positive = [row for row in rows if row["y"] == 1]
            negative = [row for row in rows if row["y"] == 0]
            pos_receipts = [request_map[(model, row["req_id"])] for row in positive]
            neg_receipts = [request_map[(model, row["req_id"])] for row in negative]
            prob_fa = sum(row["p"] < 0.5 for row in positive)
            cert_fa = sum(receipt["status"] == "verified" for receipt in pos_receipts)
            fa_timeout = sum(receipt["status"] == "timeout_unresolved" for receipt in pos_receipts)
            fa_infrastructure = sum(receipt["status"] in ("receipt_invalid", "source_rejected") for receipt in pos_receipts)
            prob_det = sum(row["p"] < 0.5 for row in negative)
            cert_recall = sum(receipt["status"] == "verified" for receipt in neg_receipts)
            det_timeout = sum(receipt["status"] == "timeout_unresolved" for receipt in neg_receipts)
            det_compile_rejected = sum(receipt["status"] in ("compile_rejected", "axiom_rejected") for receipt in neg_receipts)
            det_sanitized_rejected = sum(receipt["status"] == "sanitized_rejected" for receipt in neg_receipts)
            det_infrastructure = sum(receipt["status"] in ("receipt_invalid", "source_rejected") for receipt in neg_receipts)
            cp_fa = binomtest(cert_fa, len(positive)).proportion_ci(0.95, method="exact") if positive else None
            rps_w = float(np.mean([(row["p"] - row["y"]) ** 2 for row in rows])) if rows else None
            ce_w = float(np.mean([clip_ce(row["p"], row["y"], 1e-6) for row in rows])) if rows else None
            blind = blind70[model] if source == "exp70" else blind71[model]
            task_ids = sorted({row["task_id"] for row in rows})
            diffs_rps: list[float] = []
            diffs_ce: list[float] = []
            for task_id in task_ids:
                task_rows = [row for row in rows if row["task_id"] == task_id and row["source_id"] in blind]
                if len(task_rows) == 2:
                    diffs_rps.append(float(np.mean([(row["p"] - row["y"]) ** 2 - (blind[row["source_id"]] - row["y"]) ** 2 for row in task_rows])))
                    diffs_ce.append(float(np.mean([clip_ce(row["p"], row["y"], 1e-6) - clip_ce(blind[row["source_id"]], row["y"], 1e-6) for row in task_rows])))
            rps_array = np.asarray(diffs_rps, dtype=float)
            ce_array = np.asarray(diffs_ce, dtype=float)
            sign_rps = exact_signflip_p(rps_array) if len(rps_array) else None
            sign_ce = exact_signflip_p(ce_array) if len(ce_array) else None
            bootstrap_seed = SEED + 100 * source_index + model_index
            rng = np.random.default_rng(bootstrap_seed)
            indices = rng.integers(0, len(rps_array), size=(B_BOOT, len(rps_array))) if len(rps_array) else None
            model_stats["by_source"][source] = {
                "n_expected": len(expected),
                "n_valid": len(rows),
                "n_missing": len(expected) - len(rows),
                "n_sound": len(positive),
                "n_unsound": len(negative),
                "n_schema_inconsistent": sum(not row["schema_consistent"] for row in rows),
                "prob_fa": prob_fa,
                "cert_fa": cert_fa,
                "cert_fa_cp95": [float(cp_fa.low), float(cp_fa.high)] if cp_fa else None,
                "fa_timeout_unresolved": fa_timeout,
                "fa_infrastructure_error": fa_infrastructure,
                "prob_det": prob_det,
                "cert_witness_recall": cert_recall,
                "det_timeout_unresolved": det_timeout,
                "det_compile_or_axiom_rejected": det_compile_rejected,
                "det_sanitized_rejected": det_sanitized_rejected,
                "det_infrastructure_error": det_infrastructure,
                "uncertified_flag_excluding_timeout": prob_det - cert_recall - det_timeout,
                "rps_witness": rps_w,
                "ce6_witness": ce_w,
                "n_paired_tasks": len(diffs_rps),
                "n_signflip_nonzero_rps": sign_rps["k_nonzero"] if sign_rps else None,
                "n_signflip_nonzero_ce6": sign_ce["k_nonzero"] if sign_ce else None,
                "drps_vs_blind": float(np.mean(rps_array)) if len(rps_array) else None,
                "p_rps_vs_blind": sign_rps["p"] if sign_rps else None,
                "drps_vs_blind_posthoc95": posthoc_interval(rps_array, indices) if indices is not None else None,
                "dce6_vs_blind": float(np.mean(ce_array)) if len(ce_array) else None,
                "p_ce6_vs_blind": sign_ce["p"] if sign_ce else None,
                "dce6_vs_blind_posthoc95": posthoc_interval(ce_array, indices) if indices is not None else None,
                "posthoc_bootstrap": {"B": B_BOOT, "seed": bootstrap_seed, "post_hoc": True, "method": "unstratified paired task resampling; identical indices for RPS and CE"},
                "n_sound_lean_invocations_mapped": sum(bool(receipt["lean_invoked"]) for receipt in pos_receipts),
            }
        part_b[model] = model_stats

    for source in ("exp70", "exp71"):
        p_rps = [part_b[model]["by_source"][source]["p_rps_vs_blind"] for model in MODELS]
        p_ce = [part_b[model]["by_source"][source]["p_ce6_vs_blind"] for model in MODELS]
        if all(value is not None for value in p_rps):
            adjusted_rps = holm_adjust(p_rps)
            adjusted_ce = holm_adjust(p_ce)
            for index, model in enumerate(MODELS):
                part_b[model]["by_source"][source]["holm_rps_vs_blind"] = adjusted_rps[index]
                part_b[model]["by_source"][source]["holm_ce6_vs_blind"] = adjusted_ce[index]

    pooled = {}
    h73b_models = {}
    for model in MODELS:
        sources = [part_b[model]["by_source"][source] for source in ("exp70", "exp71")]
        cert_fa = sum(source["cert_fa"] for source in sources)
        n_sound = sum(source["n_sound"] for source in sources)
        prob_fa = sum(source["prob_fa"] for source in sources)
        fa_timeout = sum(source["fa_timeout_unresolved"] for source in sources)
        fa_infrastructure = sum(source["fa_infrastructure_error"] for source in sources)
        cp = binomtest(cert_fa, n_sound).proportion_ci(0.95, method="exact") if n_sound else None
        exp70 = part_b[model]["by_source"]["exp70"]
        verified_recall = exp70["cert_witness_recall"]
        unresolved_recall = exp70["det_timeout_unresolved"] + exp70["det_infrastructure_error"]
        if verified_recall >= 9:
            recall_verdict = "PASS"
        elif verified_recall + unresolved_recall >= 9:
            recall_verdict = "UNRESOLVED"
        else:
            recall_verdict = "NOT_CONFIRMED"
        fa_unresolved = fa_timeout + fa_infrastructure
        fa_verdict = "PASS" if cert_fa == 0 and fa_unresolved == 0 and n_sound == 32 else ("UNRESOLVED" if cert_fa == 0 and fa_unresolved > 0 else "NOT_CONFIRMED")
        verdict = "CONFIRMED" if fa_verdict == "PASS" and recall_verdict == "PASS" else ("UNRESOLVED" if "UNRESOLVED" in (fa_verdict, recall_verdict) else "NOT_CONFIRMED")
        pooled[model] = {
            "cert_fa": cert_fa,
            "n_sound": n_sound,
            "cert_fa_cp95": [float(cp.low), float(cp.high)] if cp else None,
            "prob_fa": prob_fa,
            "fa_timeout_unresolved": fa_timeout,
            "fa_infrastructure_error": fa_infrastructure,
            "n_sound_lean_invocations_mapped": sum(source["n_sound_lean_invocations_mapped"] for source in sources),
            "exp70_verified_recall": verified_recall,
            "exp70_recall_threshold": 9,
            "exp70_recall_timeout_or_infrastructure_unresolved": unresolved_recall,
            "fa_verdict": fa_verdict,
            "recall_verdict": recall_verdict,
            "h73b_verdict": verdict,
        }
        h73b_models[model] = verdict
    hypotheses = {
        "h73b": {
            "per_model": h73b_models,
            "pooled": pooled,
            "overall": "CONFIRMED" if all(value == "CONFIRMED" for value in h73b_models.values()) and control_summary["all_pass"] else ("UNRESOLVED" if "UNRESOLVED" in h73b_models.values() or not control_summary["all_pass"] else "NOT_CONFIRMED"),
            "rule": "Per model: certified false alarms 0/32 with no unresolved sound-check timeout or infrastructure error and Exp70 verified recall >=9/16; timeout or infrastructure uncertainty remains unresolved",
        },
        "h73c": {"by_source": {}, "across_source_rule": "not_preregistered"},
    }
    for source in ("exp70", "exp71"):
        rows = {model: part_b[model]["by_source"][source] for model in MODELS}
        significant_rps = [model for model in MODELS if rows[model]["holm_rps_vs_blind"] < 0.05]
        significant_ce = [model for model in MODELS if rows[model]["holm_ce6_vs_blind"] < 0.05]
        hypotheses["h73c"]["by_source"][source] = {
            "significant_rps_models": significant_rps,
            "significant_ce6_models": significant_ce,
            "verdict": "CONFOUNDED_PROMPT_CONTRAST" if source == "exp71" else ("NO_SIGNIFICANT_SCORE_EFFECT" if not significant_rps and not significant_ce else "SOURCE_SPECIFIC_SIGNIFICANT_EFFECT"),
            "prompt_comparison": "Exp73 asks SOUND only with a witness; Exp71 M1 asks SOUND AND COMPLETE" if source == "exp71" else "Exp73 and Exp70 both ask SOUND; Exp73 additionally requests a witness",
        }
    return part_b, {"pooled_h73b": pooled, "hypotheses": hypotheses}


def compute_h73a(part_a: dict, posthoc: dict) -> dict:
    posthoc_suites = {suite["suite"]: suite for suite in posthoc["suites"]}
    suites = []
    for suite in part_a["suites"]:
        if suite["status"] != "ok":
            continue
        post = posthoc_suites[suite["suite"]]
        roles = post["reference_roles"]
        median_model = next(model for model, role in roles.items() if role == "median")
        worst_model = next(model for model, role in roles.items() if role == "worst")
        ensemble_records = {}
        for ensemble in ("ens_logodds", "ens_linear"):
            rows = {row["model"]: row for row in suite["contrasts"][ensemble]}
            worst = rows[worst_model]
            median = rows[median_model]
            ensemble_records[ensemble] = {
                "worst_model": worst_model,
                "median_model": median_model,
                "beats_worst_rps_holm_m6": worst["drps"] < 0 and worst["holm_m6_rps"] < 0.05,
                "beats_worst_ce6_holm_m6": worst["dce6"] < 0 and worst["holm_m6_ce6"] < 0.05,
                "median_drps_descriptive": median["drps"],
                "median_dce6_descriptive": median["dce6"],
                "median_rps_point_not_worse": median["drps"] <= 0,
                "catastrophic_ce": suite["scores"][ensemble]["catastrophic_ce"],
            }
        suites.append({"suite": suite["suite"], "ensembles": ensemble_records})
    primary_failures = []
    for suite in suites:
        primary = suite["ensembles"]["ens_logodds"]
        components = [
            key for key in ("beats_worst_rps_holm_m6", "beats_worst_ce6_holm_m6")
            if not primary[key]
        ]
        if primary["catastrophic_ce"]:
            components.append("catastrophic_ce")
        if components:
            primary_failures.append(f"{suite['suite']}: " + ", ".join(components))
    return {
        "verdict": "NO_UNIFORM_DOMINANCE_CLAIM",
        "primary_ensemble": "ens_logodds",
        "secondary_ensemble": "ens_linear",
        "primary_failure_components": primary_failures,
        "median_match_rule": "Not operationalized in PREREG.md or AMENDMENT_01.md; point contrasts are descriptive and no margin is invented",
        "holm_m6_scope": "Two ensembles times three models within each suite, separately for RPS and clipped CE(1e-6); not across five suites",
        "suites": suites,
    }


def fmt_interval(values: list[float] | None, signed: bool = True) -> str:
    if values is None:
        return "n/a"
    formatter = fmt_signed if signed else fmt_num
    return f"[{formatter(values[0])}, {formatter(values[1])}]"


def render_results(summary: dict, posthoc: dict, validation: dict | None) -> str:
    part_a = summary["part_a"]
    part_b = summary["part_b"]
    hypotheses = summary["hypotheses"]
    verification = summary["verification"]
    receipt_summary = verification["receipt_summary"]
    controls = receipt_summary["controls"]
    run_utc = summary["verification_run_utc"]
    val_status = "PASS" if validation and validation.get("verdict") == "PASS" else "PENDING"
    md = [
        "# Experiment 73 Results — Cross-Family Ensembles and Receipt-Producing Lean 4.22 Witness Audit",
        "",
        f"- **Status:** DONE (deterministic analysis completed {run_utc}); **Last updated:** {run_utc}",
        f"- **Lean Version:** `{summary['lean_version']}` | **Verification Status:** `{verification['status']}` | **Independent Receipt Replay:** `{val_status}`",
        "- **Compute & Spend:** `$0.00` extra spend and **zero new LLM calls**. Existing forecasts: `claude-opus-5-5` (Claude Code CLI high), `gpt-6-astra` (Codex CLI high), and `gemini-4-neon-high` (Antigravity CLI `agy`). The Exp 09 generator blinding key remains sealed outside public Git.",
        "- **Review Status:** Cross-cutting Carbon light QA returned `ACCEPT-WITH-FIXES` for Exp 68–72, navigation and Part A, but **NO-GO** for the old Part B Lean-certification claim. This sequential typed rerun supplies the required receipts and controls; no second model review was run. See the [post-run erratum](AMENDMENT_01_POSTRUN_ERRATUM_12-23-2026.md) and [per-witness receipts](results/witness_verification_receipts73.json).",
        "",
        "| Phase | Status |",
        "|---|---|",
        "| Part A frozen-forecast analysis | DONE |",
        "| Trusted positive/negative and parser controls | DONE |",
        "| Sequential deduplicated Part B verification | DONE |",
        f"| Independent receipt validation and Lean replay | {val_status} |",
        "",
        "## Hypothesis Verdicts",
        "",
        f"- **H73a (ensemble dominance/protection): `NO_UNIFORM_DOMINANCE_CLAIM`.** Primary log-odds failure components: {('; '.join(hypotheses['h73a']['primary_failure_components']) or 'none')}. The median ‘match’ rule was not operationalized, so this report does not invent a margin or an across-suite selection rule.",
        f"- **H73b (certified false alarms and Exp 70 recall): `{hypotheses['h73b']['overall']}`.** Per model: " + ", ".join(f"`{model}` `{hypotheses['h73b']['per_model'][model]}`" for model in MODELS) + ". Threshold: certified FA `0/32` with no unresolved sound-check timeout or infrastructure error and Exp 70 verified recall at least `9/16`.",
        f"- **H73c (witness-requesting score effect): source-specific only.** Exp 70: `{hypotheses['h73c']['by_source']['exp70']['verdict']}`; Exp 71: `{hypotheses['h73c']['by_source']['exp71']['verdict']}`. No across-source pass rule was preregistered.",
        "",
        "## 1. Part A — Frozen Forecasts, Primary Log-Odds and Secondary Linear Pools",
        "",
        "| Suite | Tasks | Arm | RPS | Clipped CE (1e-6) | Catastrophic CE (>1) |",
        "|---|---:|---|---:|---:|---|",
    ]
    for suite in part_a["suites"]:
        if suite["status"] != "ok":
            md.append(f"| `{suite['suite']}` | {suite['n_complete_tasks']}/{suite['n_total_tasks']} | n/a | n/a | n/a | n/a |")
            continue
        for arm in (*MODELS, "ens_logodds", "ens_linear"):
            score = suite["scores"][arm]
            md.append(f"| `{suite['suite']}` | {suite['n_complete_tasks']}/{suite['n_total_tasks']} | `{arm}` | {fmt_num(score['rps'])} | {fmt_num(score['ce6'])} | {str(score['catastrophic_ce']).lower()} |")
    md += [
        "",
        "### Paired ensemble-minus-individual contrasts",
        "",
        "Intervals are post-hoc 95% percentile intervals from `B=10,000` unstratified paired task resamples (seed `2026122373`). Holm `m=3` adjusts across three models within one ensemble; `m=6` adjusts across both ensembles and three models **within each suite**, separately for RPS and CE. Best/median/worst labels come from observed individual mean RPS and are descriptive, not a new selection rule.",
        "",
        "| Suite | Ensemble | Reference (RPS role) | ΔRPS [post-hoc 95%] | Holm m=3 / m=6 RPS | ΔCE [post-hoc 95%] | Holm m=3 / m=6 CE |",
        "|---|---|---|---:|---:|---:|---:|",
    ]
    posthoc_suites = {suite["suite"]: suite for suite in posthoc["suites"]}
    for suite in part_a["suites"]:
        if suite["status"] != "ok":
            continue
        post = posthoc_suites[suite["suite"]]
        roles = post["reference_roles"]
        for ensemble in ("ens_logodds", "ens_linear"):
            for row in suite["contrasts"][ensemble]:
                model = row["model"]
                rps_post = next(item for item in post["contrasts"] if item["ensemble"] == ensemble and item["reference_model"] == model and item["metric"] == "RPS")
                ce_post = next(item for item in post["contrasts"] if item["ensemble"] == ensemble and item["reference_model"] == model and item["metric"] == "CE")
                if abs(rps_post["estimate"] - row["drps"]) > 1e-12 or abs(ce_post["estimate"] - row["dce6"]) > 1e-12:
                    raise RuntimeError(f"Part A point-estimate mismatch: {suite['suite']} {ensemble} {model}")
                md.append(
                    f"| `{suite['suite']}` | `{ensemble}` | `{model}` ({roles[model]}) | {fmt_signed(row['drps'])} {fmt_interval(rps_post['percentile95_ci'])} | "
                    f"{fmt_num(row['holm_m3_rps'])} / {fmt_num(row['holm_m6_rps'])} | {fmt_signed(row['dce6'])} {fmt_interval(ce_post['percentile95_ci'])} | "
                    f"{fmt_num(row['holm_m3_ce6'])} / {fmt_num(row['holm_m6_ce6'])} |"
                )
    md += [
        "",
        "**Interpretation:** there is no uniform ensemble dominance. In particular, primary log-odds pooling on Exp 71 M1 has clipped CE above the frozen catastrophic threshold and does not uniformly improve on the median model. Exp 70’s tiny positive log-odds-versus-median RPS contrast is not practical dominance.",
        "",
        "## 2. Verification Design and Trusted Controls",
        "",
        f"- Responses: **{receipt_summary['response_audit']['n_valid_total']}/192 valid**; flagged witness rows: **{receipt_summary['unique_audit']['n_flagged_rows']}/192**; sound rows: **{receipt_summary['unique_audit']['n_sound_rows']}/192**. Deduplication produced **{receipt_summary['n_unique_invocations']}** unique source/witness checks, mapped back to every request and model.",
        f"- Lean invocations mapped to sound (`y=1`) requests: **{receipt_summary['n_sound_requests_with_lean_invocation_mapped']}/{receipt_summary['n_sound_requests']}**; unique sound-check Lean invocations: **{receipt_summary['n_sound_unique_lean_invocations']}**.",
        f"- Execution was sequential with timeouts Exp 70 `{wv.EXP70_TIMEOUT_SEC}s` and Exp 71 `{wv.EXP71_TIMEOUT_SEC}s`. `timeout_unresolved` is distinct from `compile_rejected` and `verified`; parse and source failures closed before certification.",
        "- Every witness argument was parsed as exactly one typed data literal per binder. Strings and characters are scanned as literals, so keywords or comment markers inside them are data; commands, tactics, arbitrary identifiers, arity mismatches and unsupported expressions fail closed.",
        "- Exp 71 generated sources contain only the pre-marker proof prefix and the required target `Post_prop` definition. `exp71_unsound_false`, `exp71_equiv`, `exp71_incomplete_implies` and suffix `#print` commands are excluded; `main_correctness_thm` or `correctness_thm` is retained when present.",
        "",
        "| Control family | Positive expected `verified` | Negative expected `compile_rejected` | Pre-negative expected `compile_rejected` | Parser controls |",
        "|---|---:|---:|---:|---:|",
        f"| All trusted Lean differentials | {controls['n_positive_verified']}/{controls['n_positive']} | {controls['n_negative_compile_rejected']}/{controls['n_negative']} | {controls['n_pre_negative_compile_rejected']}/{controls['n_pre_negative']} | {controls['n_parser_pass']}/{controls['n_parser_controls']} pass |",
        "",
        "Exp 70 controls were hand-derived from frozen `S_A`/`S_B` cells. Exp 71 positive witnesses came from frozen `exp71_unsound_false` let-bindings, with matching `gold_equiv_rewrite` negatives. Two additional Pre-negative controls require rejection for a parenthesized negative integer and an empty string. The frozen security-102 `0 0` control explicitly exercises numeric `Bool` elaboration without normalizing it to `false`. No prediction row selected a control. Full sources, snippets, hashes, outputs and timings are in the receipt JSON.",
        "",
        "## 3. Part B — Certification Outcomes",
        "",
        "| Source | Model | Valid | Prob FA (`y=1`) | Certified FA [CP95] | Prob Det (`y=0`) | Verified recall | Compile/axiom rejected | Parse rejected | Timeout unresolved | Witness RPS | Witness CE |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for source in ("exp70", "exp71"):
        for model in MODELS:
            stat = part_b[model]["by_source"][source]
            cp = fmt_interval(stat["cert_fa_cp95"], signed=False)
            md.append(
                f"| `{source}` | `{model}` | {stat['n_valid']}/{stat['n_expected']} | {stat['prob_fa']}/{stat['n_sound']} | "
                f"{stat['cert_fa']}/{stat['n_sound']} {cp} | {stat['prob_det']}/{stat['n_unsound']} | {stat['cert_witness_recall']}/{stat['n_unsound']} | "
                f"{stat['det_compile_or_axiom_rejected']} | {stat['det_sanitized_rejected']} | {stat['det_timeout_unresolved']} | {fmt_num(stat['rps_witness'])} | {fmt_num(stat['ce6_witness'])} |"
            )
    md += [
        "",
        "‘Compile/axiom rejected’ means the proposed witness was not certified; it does not prove the specification sound. Parse-rejected and infrastructure-error counts are reported separately in the JSON. Timeout-unresolved rows are never counted as either verified or rejected.",
        "",
        "### Pooled H73b components",
        "",
        "| Model | Certified FA pooled | Exact CP95 | Prob FA pooled | Sound Lean invocations mapped | Exp 70 verified recall | Exp 70 unresolved | H73b |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for model in MODELS:
        pooled = hypotheses["h73b"]["pooled"][model]
        md.append(
            f"| `{model}` | {pooled['cert_fa']}/{pooled['n_sound']} | {fmt_interval(pooled['cert_fa_cp95'], signed=False)} | {pooled['prob_fa']}/{pooled['n_sound']} | "
            f"{pooled['n_sound_lean_invocations_mapped']}/{pooled['n_sound']} | {pooled['exp70_verified_recall']}/16 (threshold 9) | {pooled['exp70_recall_timeout_or_infrastructure_unresolved']} | `{pooled['h73b_verdict']}` |"
        )
    md += [
        "",
        "### H73c paired witness-minus-blind contrasts",
        "",
        "Intervals are post-hoc 95% unstratified paired task-bootstrap intervals; exact two-sided sign-flip p-values use the frozen `|diff| > 1e-12` rule and Holm `m=3` across models within each source.",
        "",
        "| Source | Model | Paired tasks | ΔRPS [post-hoc 95%] | Holm p RPS | ΔCE [post-hoc 95%] | Holm p CE | Interpretation |",
        "|---|---|---:|---:|---:|---:|---:|---|",
    ]
    for source in ("exp70", "exp71"):
        for model in MODELS:
            stat = part_b[model]["by_source"][source]
            interpretation = hypotheses["h73c"]["by_source"][source]["verdict"]
            md.append(
                f"| `{source}` | `{model}` | {stat['n_paired_tasks']} | {fmt_signed(stat['drps_vs_blind'])} {fmt_interval(stat['drps_vs_blind_posthoc95'])} | {fmt_num(stat['holm_rps_vs_blind'])} | "
                f"{fmt_signed(stat['dce6_vs_blind'])} {fmt_interval(stat['dce6_vs_blind_posthoc95'])} | {fmt_num(stat['holm_ce6_vs_blind'])} | `{interpretation}` |"
            )
    md += [
        "",
        "**H73c confound:** Exp 71 blind M1 asks **SOUND AND COMPLETE**, whereas the Exp 73 witness prompt asks **SOUND** only. The large Exp 71 differences therefore combine dropping completeness with requesting a witness and cannot isolate a witness-requesting effect. Exp 70 asks SOUND in both conditions and shows no Holm-significant RPS or CE effect.",
        "",
        "## 4. Caveats, Provenance and Reproducibility",
        "",
        "- Exact Clopper–Pearson intervals use the displayed denominators; with pooled `0/32`, the 95% interval is approximately `[0.000, 0.109]`. Per-source `0/16` intervals are wider, approximately `[0.000, 0.206]`.",
        "- Post-hoc intervals are descriptive, unstratified task bootstraps, not preregistered confirmatory inference. Small task counts (`12–24` in Part A and `16` per source in Part B) limit precision.",
        "- The previous committed Part B recall counts were not replayable and are superseded only by the new receipt-backed states. The frozen amendment was not rewritten; old and new hashes are recorded in the post-run erratum.",
        f"- Receipt phase: `{verification['receipt_phase']}`; all unique checks resolved: `{receipt_summary['all_unique_checks_resolved']}`. Independent validation verdict: `{val_status}`. Strict JSON, source hashes, allowed axioms `{sorted(wv.ALLOWED_AXIOMS)}`, and Lean `4.22.0` are required by the validator.",
        "",
        f"**TLDR-end:** [trustworthy-theorem-judges: Experiment 73 deterministic verification] Part A shows no uniform ensemble dominance; H73b is `{hypotheses['h73b']['overall']}` from sequential typed receipts; H73c remains source-specific and Exp 71 is prompt-confounded; independent replay is `{val_status}`.",
    ]
    return "\n".join(md) + "\n"


def current_validation(summary: dict) -> dict | None:
    if not VALIDATION_PATH.exists():
        return None
    validation = json.loads(VALIDATION_PATH.read_text())
    expected = summary["verification"]["receipt_sha256"]
    return validation if validation.get("receipt_sha256") == expected else None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--controls-only", action="store_true")
    parser.add_argument("--render-only", action="store_true")
    args = parser.parse_args()
    RES.mkdir(parents=True, exist_ok=True)
    if args.render_only:
        summary = json.loads((RES / "summary73.json").read_text())
        posthoc = json.loads((RES / "partA_posthoc_intervals73.json").read_text())
        validation = current_validation(summary)
        (E73 / "results.md").write_text(render_results(summary, posthoc, validation))
        print("RENDERED results.md from existing summary and validation")
        return

    wv.init_lean_env()
    print(wv.LEAN_VERSION, flush=True)
    if args.controls_only:
        controls, scopes, parser_controls, control_summary = run_controls()
        summary = {
            "response_audit": {"n_valid_total": 0},
            "unique_audit": {"n_flagged_rows": 0, "n_sound_rows": 0},
            "n_request_receipts": 0,
            "n_flagged_request_receipts": 0,
            "n_unique_invocations": 0,
            "unique_status_counts": {},
            "request_status_counts": {},
            "n_sound_requests": 0,
            "n_sound_requests_with_lean_invocation_mapped": 0,
            "n_sound_unique_lean_invocations": 0,
            "controls": control_summary,
            "all_unique_checks_resolved": False,
        }
        write_receipt_document(RECEIPT_PATH, "controls_only", scopes, parser_controls, controls, [], [], summary)
        print(f"CONTROLS_ONLY {control_summary}", flush=True)
        if not control_summary["all_pass"]:
            raise SystemExit(1)
        return

    part_a = run_part_a()
    posthoc_intervals73.main()
    posthoc = json.loads((RES / "partA_posthoc_intervals73.json").read_text())
    reqs = build_queue()
    responses, response_audit = load_responses73(reqs)
    unique, unique_audit = collect_unique(responses)
    bank70_list = json.loads((wv.E70 / "results/bank70_m1l.json").read_text())
    bank71_list = json.loads((wv.E71 / "results/bank71.json").read_text())
    bank70 = {cell["id"]: cell for cell in bank70_list}
    bank71 = {cell["id"]: cell for cell in bank71_list}

    controls, scopes, parser_controls, control_summary = run_controls()
    print(f"CONTROLS {control_summary}", flush=True)
    if not control_summary["all_pass"]:
        summary = receipt_summary([], [], control_summary, response_audit, unique_audit)
        write_receipt_document(RECEIPT_PATH, "controls_failed", scopes, parser_controls, controls, [], [], summary)
        raise RuntimeError("Trusted controls failed; model witnesses were not verified")

    unique_receipts, unique_scopes = verify_panel(unique, bank70, bank71)
    for scope in unique_scopes.values():
        register_scope(scopes, scope)
    request_results = build_request_results(responses, unique_receipts, bank70, bank71)
    r_summary = receipt_summary(unique_receipts, request_results, control_summary, response_audit, unique_audit)
    write_receipt_document(RECEIPT_PATH, "complete", scopes, parser_controls, controls, unique_receipts, request_results, r_summary)

    part_b, extra = compute_part_b(reqs, responses, request_results, control_summary)
    hypotheses = extra["hypotheses"]
    hypotheses["h73a"] = compute_h73a(part_a, posthoc)
    all_resolved = r_summary["all_unique_checks_resolved"] and control_summary["all_pass"]
    verification = {
        "status": "COMPLETE_RESOLVED" if all_resolved else "INCOMPLETE_UNRESOLVED",
        "receipt_phase": "complete",
        "receipt_path": "results/witness_verification_receipts73.json",
        "receipt_sha256": hashlib.sha256(RECEIPT_PATH.read_bytes()).hexdigest(),
        "receipt_summary": r_summary,
        "sequential": True,
        "new_llm_calls": 0,
    }
    summary = {
        "lean_version": wv.LEAN_VERSION,
        "verification_run_utc": utc_now(),
        "bank70_sha256": hashlib.sha256((wv.E70 / "results/bank70_m1l.json").read_bytes()).hexdigest(),
        "bank71_sha256": hashlib.sha256((wv.E71 / "results/bank71.json").read_bytes()).hexdigest(),
        "part_a": part_a,
        "part_b": part_b,
        "hypotheses": hypotheses,
        "verification": verification,
    }
    (RES / "summary73.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")
    validation = current_validation(summary)
    (E73 / "results.md").write_text(render_results(summary, posthoc, validation))
    print(f"WROTE summary73.json, results.md and {RECEIPT_PATH.name}", flush=True)
    print(f"VERIFICATION_STATUS {verification['status']} H73B {hypotheses['h73b']['overall']}", flush=True)


if __name__ == "__main__":
    main()
