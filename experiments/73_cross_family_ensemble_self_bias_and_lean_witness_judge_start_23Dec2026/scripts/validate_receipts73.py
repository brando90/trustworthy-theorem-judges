#!/usr/bin/env python3
"""Independent static and Lean-replay validation for Experiment 73 receipts."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import binomtest

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
E70 = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026"
E71 = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026"
MATHLIB_PROJ = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
RECEIPT_PATH = RES / "witness_verification_receipts73.json"
JSONL_PATH = RES / "witness_verification_receipts73.jsonl"
SUMMARY_PATH = RES / "summary73.json"
OUTPUT_PATH = RES / "witness_receipt_validation73.json"
MODELS = ["claude-opus-5-5", "gpt-6-astra", "gemini-4-neon-high"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SUMMARY_REL = "experiments/73_cross_family_ensemble_self_bias_and_lean_witness_judge_start_23Dec2026/results/summary73.json"


def strict_load(path: Path) -> dict:
    def reject(value: str):
        raise ValueError(f"non-finite JSON constant: {value}")
    return json.loads(path.read_text(), parse_constant=reject)


def sha_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def sha_text(value: str) -> str:
    return sha_bytes(value.encode())


def utc_now() -> str:
    return datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds")


def check(condition: bool, message: str, failures: list[str]) -> None:
    if not condition:
        failures.append(message)


def close(actual, expected, tolerance=1e-12) -> bool:
    if actual is None or expected is None:
        return actual is expected
    return math.isclose(float(actual), float(expected), rel_tol=tolerance, abs_tol=tolerance)


def validate_source_hashes(receipt: dict, failures: list[str]) -> int:
    count = 0

    def visit(node) -> None:
        nonlocal count
        if isinstance(node, dict):
            if "path" in node and "sha256" in node:
                relative = node["path"]
                path = ROOT / relative
                check(path.exists(), f"missing hashed source: {relative}", failures)
                if path.exists():
                    actual = sha_bytes(path.read_bytes())
                    check(actual == node["sha256"], f"source hash mismatch: {relative}", failures)
                    count += 1
            for value in node.values():
                visit(value)
        elif isinstance(node, list):
            for value in node:
                visit(value)

    visit(receipt["source_hashes"])
    return count


def validate_no_private_paths(receipt: dict, failures: list[str]) -> None:
    def visit(node, path: str) -> None:
        if isinstance(node, dict):
            for key, value in node.items():
                visit(value, f"{path}.{key}")
        elif isinstance(node, list):
            for index, value in enumerate(node):
                visit(value, f"{path}[{index}]")
        elif isinstance(node, str):
            if "/Users/" in node or "/var/folders/" in node or "\\Users\\" in node:
                failures.append(f"private absolute path at {path}")

    visit(receipt, "receipt")


def expected_theorem(record: dict, scope: dict) -> str:
    if record["source_exp"] == "exp70":
        return "witness_disproof"
    ending = scope["namespace_end"].strip()
    namespace = ending[4:].strip() if ending.startswith("end ") else ""
    return f"{namespace}.exp73_witness_disproof" if namespace else "exp73_witness_disproof"


def validate_records(receipt: dict, failures: list[str]) -> dict:
    scopes = {scope["source_scope_key"]: scope for scope in receipt["source_scopes"]}
    records = receipt["controls"] + receipt["unique_invocations"]
    check(len(receipt["controls"]) == 66, f"expected 66 Lean controls, got {len(receipt['controls'])}", failures)
    check(len(receipt["unique_invocations"]) == 33, f"expected 33 unique checks, got {len(receipt['unique_invocations'])}", failures)
    check(len(receipt["request_results"]) == 192, f"expected 192 request results, got {len(receipt['request_results'])}", failures)
    check(len(receipt["parser_controls"]) == 13, f"expected 13 parser controls, got {len(receipt['parser_controls'])}", failures)
    check(all(row["control_pass"] for row in receipt["parser_controls"]), "parser control failure", failures)
    check(sum(row.get("control_role") == "positive" and row["status"] == "verified" for row in receipt["controls"]) == 32, "positive controls are not 32/32 verified", failures)
    check(sum(row.get("control_role") == "negative" and row["status"] == "compile_rejected" for row in receipt["controls"]) == 32, "negative controls are not 32/32 compile-rejected", failures)
    check(sum(row.get("control_role") == "pre_negative" and row["status"] == "compile_rejected" for row in receipt["controls"]) == 2, "Pre-negative controls are not 2/2 compile-rejected", failures)
    check(all(row["control_pass"] for row in receipt["controls"]), "trusted Lean control failure", failures)

    required = {
        "req_id", "source_exp", "source_id", "witness_lean", "status", "returncode", "elapsed_sec",
        "base_proof_sha256", "snippet_sha256", "reported_theorem", "reported_axioms", "stderr_excerpt",
    }
    reconstructed: dict[str, tuple[str, list[dict]]] = {}
    groups: dict[str, list[dict]] = defaultdict(list)
    for record in records:
        label = record.get("control_id") or record.get("invocation_id") or record["req_id"]
        missing = required - set(record)
        check(not missing, f"{label}: missing receipt fields {sorted(missing)}", failures)
        check(record["source_exp"] in ("exp70", "exp71"), f"{label}: invalid source_exp", failures)
        check(record["elapsed_sec"] >= 0, f"{label}: negative elapsed time", failures)
        check(record["timeout_sec"] == (60 if record["source_exp"] == "exp70" else 180), f"{label}: wrong timeout", failures)
        status = record["status"]
        if status == "verified":
            check(record["returncode"] == 0 and record["verified"] is True, f"{label}: invalid verified markers", failures)
            check(record["reported_axioms"] is not None and set(record["reported_axioms"]).issubset(ALLOWED_AXIOMS), f"{label}: disallowed or missing axioms", failures)
            check("sorryax" not in " ".join(record["reported_axioms"] or []).lower(), f"{label}: sorryAx reported", failures)
        elif status == "compile_rejected":
            check(record["returncode"] not in (None, 0) and record["verified"] is False, f"{label}: invalid compile-rejected markers", failures)
        elif status == "timeout_unresolved":
            check(record["returncode"] is None and record["verified"] is False, f"{label}: timeout was resolved", failures)
        elif status == "axiom_rejected":
            check(record["returncode"] == 0 and not set(record["reported_axioms"] or []).issubset(ALLOWED_AXIOMS), f"{label}: invalid axiom-rejected markers", failures)
        else:
            check(record["verified"] is False, f"{label}: non-verified status has verified=true", failures)
        scope_key = record.get("source_scope_key")
        if not scope_key:
            check(status in ("sanitized_rejected", "source_rejected"), f"{label}: missing source scope for {status}", failures)
            continue
        check(scope_key in scopes, f"{label}: unknown source scope {scope_key}", failures)
        if scope_key not in scopes:
            continue
        scope = scopes[scope_key]
        check(sha_text(scope["base_scope_lean"]) == scope["base_scope_sha256"], f"{label}: base scope hash mismatch", failures)
        check(record["base_scope_sha256"] == scope["base_scope_sha256"], f"{label}: record/scope base hash mismatch", failures)
        check(record["base_proof_sha256"] == scope["base_proof_sha256"], f"{label}: record/scope proof hash mismatch", failures)
        check(record["namespace_end"] == scope["namespace_end"], f"{label}: namespace ending mismatch", failures)
        check(sha_text(record["snippet_lean"]) == record["snippet_sha256"], f"{label}: snippet hash mismatch", failures)
        full_source = scope["base_scope_lean"] + record["snippet_lean"] + record["namespace_end"]
        check(sha_text(full_source) == record["full_source_sha256"], f"{label}: full source hash mismatch", failures)
        check(len(record["typed_arguments"]) == len(record["binder_types"]), f"{label}: typed argument arity mismatch", failures)
        if record["source_exp"] == "exp71":
            for declaration in ("exp71_unsound_false", "exp71_equiv", "exp71_incomplete_implies"):
                check(not re.search(rf"theorem\s+{declaration}\b", full_source), f"{label}: excluded declaration {declaration} present", failures)
            target = "Post_prop_rewrite" if scope["variant"] == "gold_equiv_rewrite" else "Post_prop_unsound"
            check(re.search(rf"def\s+{target}\b", full_source) is not None, f"{label}: target definition missing", failures)
            check(record["snippet_lean"].count("#print axioms exp73_witness_disproof") == 1, f"{label}: target axiom print count is not one", failures)
        if status == "verified":
            check(record["reported_theorem"] == expected_theorem(record, scope), f"{label}: wrong reported theorem {record['reported_theorem']}", failures)
        groups[record["full_source_sha256"]].append(record)
        reconstructed[record["full_source_sha256"]] = (full_source, groups[record["full_source_sha256"]])
    for digest, group in groups.items():
        check(len({record["status"] for record in group}) == 1, f"identical source {digest} has inconsistent statuses", failures)

    jsonl_records = [json.loads(line) for line in JSONL_PATH.read_text().splitlines() if line.strip()]
    check(len(jsonl_records) == 99, f"expected 99 append-only receipts, got {len(jsonl_records)}", failures)
    def identity(row):
        return row.get("invocation_id"), row.get("full_source_sha256"), row.get("status")
    check(Counter(identity(row) for row in jsonl_records) == Counter(identity(row) for row in records), "append-only JSONL and final receipt records differ", failures)
    return {
        "records": records,
        "reconstructed": reconstructed,
        "n_source_scopes": len(scopes),
        "n_append_only_receipts": len(jsonl_records),
    }


def load_raw_predictions(failures: list[str]) -> dict[tuple[str, str], dict]:
    rows: dict[tuple[str, str], dict] = {}
    for model in MODELS:
        path = RES / f"preds73_{model}.jsonl"
        for line in path.read_text().splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            if row.get("status") != "ok" or row.get("model") != model:
                continue
            key = (model, row["req_id"])
            check(key not in rows, f"duplicate raw response: {key}", failures)
            rows[key] = row
    check(len(rows) == 192, f"expected 192 raw responses, got {len(rows)}", failures)
    return rows


def validate_request_mapping(receipt: dict, raw: dict[tuple[str, str], dict], failures: list[str]) -> None:
    requests = receipt["request_results"]
    request_map: dict[tuple[str, str], dict] = {}
    for row in requests:
        key = (row["model"], row["req_id"])
        check(key not in request_map, f"duplicate request result: {key}", failures)
        request_map[key] = row
    check(set(request_map) == set(raw), "request-result and raw-request keys differ", failures)
    unique = receipt["unique_invocations"]
    check(len({tuple(row["dedup_key"][key] for key in ("source_exp", "source_id", "witness_key")) for row in unique}) == 33, "dedup keys are not unique", failures)
    mappings = [mapping for row in unique for mapping in row["model_source_map"]]
    check(len(mappings) == 96, f"expected 96 eligible model mappings, got {len(mappings)}", failures)
    mapping_keys = [(mapping["model"], mapping["req_id"]) for mapping in mappings]
    check(len(set(mapping_keys)) == 96, "eligible model mappings are not unique", failures)
    for row in unique:
        for mapping in row["model_source_map"]:
            key = (mapping["model"], mapping["req_id"])
            source = raw.get(key)
            check(source is not None, f"mapping has no raw row: {key}", failures)
            if source:
                check(source["source_id"] == row["source_id"] and source["witness_lean"] == row["witness_lean"], f"mapping witness mismatch: {key}", failures)
                check(source["p"] < 0.5 and bool(source["witness_lean"]), f"ineligible mapping: {key}", failures)
                linked = request_map.get(key)
                check(linked is not None and linked.get("invocation_id") == row["invocation_id"] and linked["status"] == row["status"], f"request link mismatch: {key}", failures)
    for key, source in raw.items():
        linked = request_map.get(key)
        if not linked:
            continue
        eligible = source["p"] < 0.5 and bool(source.get("witness_lean"))
        if eligible:
            check(linked.get("shared_unique_receipt") is True, f"eligible row lacks shared receipt: {key}", failures)
        else:
            check(linked["status"].startswith("not_invoked") and linked["lean_invoked"] is False, f"ineligible row invoked Lean: {key}", failures)
    sound = [(key, row) for key, row in raw.items() if row["y"] == 1]
    mapped = sum(bool(request_map[key]["lean_invoked"]) for key, row in sound)
    check(len(sound) == 96, f"expected 96 sound rows, got {len(sound)}", failures)
    check(mapped == receipt["summary"]["n_sound_requests_with_lean_invocation_mapped"], "sound invocation summary mismatch", failures)


def clip_ce(p: float, y: int) -> float:
    probability = min(1.0 - 1e-6, max(1e-6, p))
    return -(math.log(probability) if y == 1 else math.log(1.0 - probability))


def exact_signflip(diffs: list[float]) -> float:
    values = [value for value in diffs if abs(value) > 1e-12]
    if not values:
        return 1.0
    observed = abs(sum(values))
    extreme = 0
    for signs in itertools.product((-1.0, 1.0), repeat=len(values)):
        if abs(sum(sign * value for sign, value in zip(signs, values))) >= observed - 1e-12:
            extreme += 1
    return min(1.0, extreme / (2 ** len(values)))


def holm(pvalues: list[float]) -> list[float]:
    order = sorted(range(len(pvalues)), key=lambda index: pvalues[index])
    adjusted = [0.0] * len(pvalues)
    running = 0.0
    for rank, index in enumerate(order):
        running = max(running, min(1.0, (len(pvalues) - rank) * pvalues[index]))
        adjusted[index] = running
    return adjusted


def blind_maps() -> tuple[dict[str, dict[str, float]], dict[str, dict[str, float]]]:
    number = re.compile(r'"p_sound"\s*:\s*([0-9]+(?:\.[0-9]*)?(?:[eE][+-]?[0-9]+)?)')
    blind70: dict[str, dict[str, float]] = {model: {} for model in MODELS}
    blind71: dict[str, dict[str, float]] = {model: {} for model in MODELS}
    for model in MODELS:
        for line in (E70 / f"results/preds70_{model}.jsonl").read_text().splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            if row.get("model") != model or row.get("arm") != "default_m1l":
                continue
            value = None
            if row.get("status") == "ok" and row.get("p") is not None:
                value = float(row["p"])
            elif row.get("status") == "malformed" and row.get("meta", {}).get("rc") == 0 and not row.get("meta", {}).get("is_error") and not row.get("meta", {}).get("tool_used"):
                match = number.search(row.get("raw", ""))
                if match:
                    value = float(match.group(1))
            if value is not None:
                blind70[model].setdefault(row["req_id"].split("__", 1)[1], value)
        for line in (E71 / f"results/preds71_{model}.jsonl").read_text().splitlines():
            if not line.strip():
                continue
            row = json.loads(line)
            if row.get("model") == model and row.get("mode") == "M1" and row.get("status") == "ok" and row.get("p") is not None:
                blind71[model].setdefault(row["item_id"], float(row["p"]))
    return blind70, blind71


def validate_statistics(receipt: dict, summary: dict, raw: dict[tuple[str, str], dict], baseline_commit: str | None, failures: list[str]) -> dict:
    request_map = {(row["model"], row["req_id"]): row for row in receipt["request_results"]}
    blind70, blind71 = blind_maps()
    compared = 0
    exact_compared = 0
    for model_index, model in enumerate(MODELS):
        for source_index, source in enumerate(("exp70", "exp71")):
            rows = [row for (row_model, _), row in raw.items() if row_model == model and row["source_exp"] == source]
            positive = [row for row in rows if row["y"] == 1]
            negative = [row for row in rows if row["y"] == 0]
            stat = summary["part_b"][model]["by_source"][source]
            pos_receipts = [request_map[(model, row["req_id"])] for row in positive]
            neg_receipts = [request_map[(model, row["req_id"])] for row in negative]
            expected = {
                "n_valid": len(rows),
                "n_sound": len(positive),
                "n_unsound": len(negative),
                "prob_fa": sum(row["p"] < 0.5 for row in positive),
                "cert_fa": sum(row["status"] == "verified" for row in pos_receipts),
                "fa_timeout_unresolved": sum(row["status"] == "timeout_unresolved" for row in pos_receipts),
                "fa_infrastructure_error": sum(row["status"] in ("receipt_invalid", "source_rejected") for row in pos_receipts),
                "prob_det": sum(row["p"] < 0.5 for row in negative),
                "cert_witness_recall": sum(row["status"] == "verified" for row in neg_receipts),
                "det_timeout_unresolved": sum(row["status"] == "timeout_unresolved" for row in neg_receipts),
                "det_compile_or_axiom_rejected": sum(row["status"] in ("compile_rejected", "axiom_rejected") for row in neg_receipts),
                "det_sanitized_rejected": sum(row["status"] == "sanitized_rejected" for row in neg_receipts),
                "det_infrastructure_error": sum(row["status"] in ("receipt_invalid", "source_rejected") for row in neg_receipts),
                "n_sound_lean_invocations_mapped": sum(bool(row["lean_invoked"]) for row in pos_receipts),
            }
            for field, value in expected.items():
                check(stat[field] == value, f"{model}/{source}/{field}: {stat[field]} != {value}", failures)
                compared += 1
            check(close(stat["rps_witness"], float(np.mean([(row["p"] - row["y"]) ** 2 for row in rows]))), f"{model}/{source}: RPS mismatch", failures)
            check(close(stat["ce6_witness"], float(np.mean([clip_ce(row["p"], row["y"]) for row in rows]))), f"{model}/{source}: CE mismatch", failures)
            cp = binomtest(stat["cert_fa"], len(positive)).proportion_ci(0.95, method="exact")
            check(close(stat["cert_fa_cp95"][0], cp.low) and close(stat["cert_fa_cp95"][1], cp.high), f"{model}/{source}: CP interval mismatch", failures)
            blind = blind70[model] if source == "exp70" else blind71[model]
            diffs_rps, diffs_ce = [], []
            for task_id in sorted({row["task_id"] for row in rows}):
                task_rows = [row for row in rows if row["task_id"] == task_id and row["source_id"] in blind]
                if len(task_rows) == 2:
                    diffs_rps.append(float(np.mean([(row["p"] - row["y"]) ** 2 - (blind[row["source_id"]] - row["y"]) ** 2 for row in task_rows])))
                    diffs_ce.append(float(np.mean([clip_ce(row["p"], row["y"]) - clip_ce(blind[row["source_id"]], row["y"]) for row in task_rows])))
            check(stat["n_paired_tasks"] == len(diffs_rps), f"{model}/{source}: paired task count mismatch", failures)
            check(close(stat["drps_vs_blind"], float(np.mean(diffs_rps))), f"{model}/{source}: delta RPS mismatch", failures)
            check(close(stat["dce6_vs_blind"], float(np.mean(diffs_ce))), f"{model}/{source}: delta CE mismatch", failures)
            check(close(stat["p_rps_vs_blind"], exact_signflip(diffs_rps)), f"{model}/{source}: exact RPS p mismatch", failures)
            check(close(stat["p_ce6_vs_blind"], exact_signflip(diffs_ce)), f"{model}/{source}: exact CE p mismatch", failures)
            exact_compared += 2
            seed = 2026122373 + 100 * source_index + model_index
            indices = np.random.default_rng(seed).integers(0, len(diffs_rps), size=(10000, len(diffs_rps)))
            for field, values in (("drps_vs_blind_posthoc95", diffs_rps), ("dce6_vs_blind_posthoc95", diffs_ce)):
                draws = np.asarray(values)[indices].mean(axis=1)
                interval = [float(np.quantile(draws, 0.025)), float(np.quantile(draws, 0.975))]
                check(all(close(a, b) for a, b in zip(stat[field], interval)), f"{model}/{source}: {field} mismatch", failures)
        pooled = summary["hypotheses"]["h73b"]["pooled"][model]
        sources = [summary["part_b"][model]["by_source"][source] for source in ("exp70", "exp71")]
        cert_fa = sum(source["cert_fa"] for source in sources)
        n_sound = sum(source["n_sound"] for source in sources)
        check(pooled["cert_fa"] == cert_fa and pooled["n_sound"] == n_sound, f"{model}: pooled FA denominator mismatch", failures)
        cp = binomtest(cert_fa, n_sound).proportion_ci(0.95, method="exact")
        check(close(pooled["cert_fa_cp95"][0], cp.low) and close(pooled["cert_fa_cp95"][1], cp.high), f"{model}: pooled CP mismatch", failures)
    for source in ("exp70", "exp71"):
        for metric, field in (("rps", "p_rps_vs_blind"), ("ce6", "p_ce6_vs_blind")):
            adjusted = holm([summary["part_b"][model]["by_source"][source][field] for model in MODELS])
            for model, expected in zip(MODELS, adjusted):
                actual = summary["part_b"][model]["by_source"][source][f"holm_{metric}_vs_blind"]
                check(close(actual, expected), f"{model}/{source}: Holm {metric} mismatch", failures)

    baseline_fields = 0
    if baseline_commit:
        result = subprocess.run(["git", "-C", str(ROOT), "show", f"{baseline_commit}:{SUMMARY_REL}"], capture_output=True, text=True, check=True)
        baseline = json.loads(result.stdout)
        fields = (
            "attempts_logged", "n_expected", "n_valid", "n_missing", "n_sound", "n_unsound", "n_schema_inconsistent",
            "prob_fa", "prob_det", "rps_witness", "ce6_witness", "n_paired_tasks", "drps_vs_blind",
            "p_rps_vs_blind", "dce6_vs_blind", "p_ce6_vs_blind", "holm_rps_vs_blind", "holm_ce6_vs_blind",
        )
        for model in MODELS:
            for field in ("attempts_logged", "n_expected", "n_valid", "n_missing"):
                check(summary["part_b"][model][field] == baseline["part_b"][model][field], f"baseline {model}/{field} changed", failures)
                baseline_fields += 1
            for source in ("exp70", "exp71"):
                for field in fields[4:]:
                    check(close(summary["part_b"][model]["by_source"][source][field], baseline["part_b"][model]["by_source"][source][field]), f"baseline {model}/{source}/{field} changed", failures)
                    baseline_fields += 1
    return {"stat_fields_compared": compared, "exact_signflip_tests": exact_compared, "baseline_fields_compared": baseline_fields}


def init_lean() -> tuple[str, dict[str, str]]:
    version = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
    if "4.22.0" not in version:
        raise RuntimeError(f"Expected Lean 4.22.0, got {version}")
    lean_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=str(MATHLIB_PROJ), capture_output=True, text=True, check=True).stdout.strip()
    environment = dict(os.environ)
    environment["LEAN_PATH"] = lean_path
    return version, environment


def independent_lean_status(source: str, source_exp: str, timeout_sec: int, environment: dict[str, str]) -> dict:
    started = time.monotonic()
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", prefix="exp73_validate_", delete=False) as handle:
        handle.write(source)
        path = Path(handle.name)
    try:
        try:
            result = subprocess.run(["lean", str(path)], env=environment if source_exp == "exp71" else None, capture_output=True, text=True, timeout=timeout_sec)
        except subprocess.TimeoutExpired:
            return {"status": "timeout_unresolved", "returncode": None, "elapsed_sec": time.monotonic() - started, "theorem": None, "axioms": None}
        if result.returncode != 0:
            return {"status": "compile_rejected", "returncode": result.returncode, "elapsed_sec": time.monotonic() - started, "theorem": None, "axioms": None}
        reports = []
        for line in result.stdout.splitlines():
            line = line.strip()
            match_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
            match_some = re.match(r"^'([^']+)' depends on axioms: \[(.*?)\]$", line)
            if match_none:
                name, axioms = match_none.group(1), []
            elif match_some:
                name = match_some.group(1)
                axioms = [value.strip() for value in match_some.group(2).split(",") if value.strip()]
            else:
                continue
            if name == "witness_disproof" or name == "exp73_witness_disproof" or name.endswith(".exp73_witness_disproof"):
                reports.append((name, axioms))
        combined = result.stdout + result.stderr
        if "sorryax" in combined.lower() or "declaration uses 'sorry'" in combined.lower():
            status = "receipt_invalid"
        elif len(reports) != 1:
            status = "receipt_invalid"
        elif not set(reports[0][1]).issubset(ALLOWED_AXIOMS):
            status = "axiom_rejected"
        else:
            status = "verified"
        theorem, axioms = reports[0] if len(reports) == 1 else (None, None)
        return {"status": status, "returncode": result.returncode, "elapsed_sec": time.monotonic() - started, "theorem": theorem, "axioms": axioms}
    finally:
        path.unlink(missing_ok=True)


def replay_lean(record_info: dict, failures: list[str]) -> dict:
    version, environment = init_lean()
    mismatches = []
    groups = record_info["reconstructed"]
    mapped = 0
    for index, (digest, (source, records)) in enumerate(sorted(groups.items()), 1):
        expected_statuses = {record["status"] for record in records}
        if len(expected_statuses) != 1:
            continue
        expected = next(iter(expected_statuses))
        if expected in ("sanitized_rejected", "source_rejected"):
            continue
        timeout = records[0]["timeout_sec"]
        source_exp = records[0]["source_exp"]
        actual = independent_lean_status(source, source_exp, timeout, environment)
        mapped += len(records)
        for record in records:
            if actual["status"] != record["status"]:
                mismatches.append(f"{record.get('control_id') or record['req_id']}: replay {actual['status']} != receipt {record['status']}")
            if record["status"] == "verified" and actual["status"] == "verified":
                if actual["theorem"] != record["reported_theorem"] or set(actual["axioms"] or []) != set(record["reported_axioms"] or []):
                    mismatches.append(f"{record.get('control_id') or record['req_id']}: axiom report mismatch")
        print(f"REPLAY {index}/{len(groups)} {digest[:12]} expected={expected} actual={actual['status']} mapped={mapped}", flush=True)
    failures.extend(mismatches)
    return {"lean_version": version, "unique_sources": len(groups), "receipts_mapped": mapped, "status_or_axiom_mismatches": mismatches}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay-lean", action="store_true")
    parser.add_argument("--baseline-commit", default="df211d7a")
    args = parser.parse_args()
    started = time.monotonic()
    failures: list[str] = []
    receipt = strict_load(RECEIPT_PATH)
    summary = strict_load(SUMMARY_PATH)
    check(receipt["phase"] == "complete", f"receipt phase is {receipt['phase']}", failures)
    check(summary["verification"]["receipt_sha256"] == sha_bytes(RECEIPT_PATH.read_bytes()), "summary/receipt hash mismatch", failures)
    check("4.22.0" in receipt["lean_version"], "wrong Lean version", failures)
    check(receipt["policy"]["sequential"] is True and receipt["policy"]["new_llm_calls"] == 0, "execution policy mismatch", failures)
    validate_no_private_paths(receipt, failures)
    hashed_sources = validate_source_hashes(receipt, failures)
    record_info = validate_records(receipt, failures)
    raw = load_raw_predictions(failures)
    validate_request_mapping(receipt, raw, failures)
    statistics = validate_statistics(receipt, summary, raw, args.baseline_commit, failures)
    replay = {"requested": bool(args.replay_lean), "unique_sources": 0, "receipts_mapped": 0, "status_or_axiom_mismatches": []}
    if not failures and args.replay_lean:
        replay = replay_lean(record_info, failures)
        replay["requested"] = True
    verdict = "PASS" if not failures and args.replay_lean else ("PASS_STATIC" if not failures else "FAIL")
    output = {
        "schema_version": "1.0",
        "created_utc": utc_now(),
        "verdict": verdict,
        "receipt_sha256": sha_bytes(RECEIPT_PATH.read_bytes()),
        "summary_sha256": sha_bytes(SUMMARY_PATH.read_bytes()),
        "baseline_commit": args.baseline_commit,
        "hashed_sources_checked": hashed_sources,
        "source_scopes_checked": record_info["n_source_scopes"],
        "append_only_receipts_checked": record_info["n_append_only_receipts"],
        "statistics": statistics,
        "replay": replay,
        "elapsed_sec": round(time.monotonic() - started, 6),
        "failures": failures,
    }
    OUTPUT_PATH.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n")
    print(json.dumps(output, indent=2), flush=True)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
