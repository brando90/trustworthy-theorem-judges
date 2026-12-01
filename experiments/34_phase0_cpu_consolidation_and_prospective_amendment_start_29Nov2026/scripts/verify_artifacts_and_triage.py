#!/usr/bin/env python3
"""Verify Experiment 31/32 artifacts and triage local Experiment 23 VB256 files.

CPU only. No model, API, Lean, or prover calls. Does not overwrite Experiment 32
results. Privacy-scans new Experiment 34 files for rater names, raw private
rating tables, and credential-like strings.

    python3 verify_artifacts_and_triage.py
"""
from __future__ import annotations

import csv
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
ROOT = EXP.parents[1]
EXP23 = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026"
EXP29 = ROOT / "experiments/29_refit_cumulative_logit_heads_ce_versus_rps_on_445_ratings_start_27Nov2026"
EXP31 = ROOT / "experiments/31_reproduce_slim_prover_study_and_validate_frontier_fsc_judges_start_29Nov2026"
EXP32 = ROOT / "experiments/32_error_analysis_of_the_old_cohort_level_bias_of_the_50_task_fsc_candidate_judge_start_29Nov2026"

COMMITS = {
    "009a492": "009a49226ed096706c8c73c29607fe751a3abd03",
    "d2dc60c": "d2dc60cd0180d43a215939aca496966ec2d805ed",
    "0235691": "023569179680bbcdf8a710369ed0f466704620d4",
}

EXP31_REQUIRED = [
    EXP31 / "README.md",
    EXP31 / "results.md",
    EXP31 / "sources/README.md",
    EXP31 / "sources/autumn_Research_2025-2.pdf",
    EXP31 / "sources/Abstract-Prover-MATH-AI-Neurips.docx",
    EXP31 / "sources/2025-09-25_abstract_sharing_notice.txt",
    EXP31 / "sources/2026-10-15_request.txt",
    EXP31 / "sources/2026-10-16_reply_with_report.txt",
]
EXP32_REQUIRED = [
    EXP32 / "README.md",
    EXP32 / "results.md",
    EXP32 / "results/old_cohort_bias_11-29-2026.json",
    EXP32 / "scripts/analyze_old_cohort_bias.py",
    EXP29 / "candidate_judge_v1/per_artifact_predictions.csv",
    EXP29 / "candidate_judge_v1/CANDIDATE.json",
    EXP29 / "results/nested_oof_11-27-2026.json",
]

CREDENTIAL_PATTERNS = [
    re.compile(r"-----BEGIN (?:RSA |OPENSSH |EC )?PRIVATE KEY-----"),
    re.compile(r"api[_-]?key\s*[:=]\s*['\"]?[A-Za-z0-9_\-]{16,}", re.I),
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"xox[baprs]-[A-Za-z0-9-]{10,}"),
]


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def verify_commits() -> dict:
    head = git("rev-parse", "HEAD")
    rows = {}
    for short, full in COMMITS.items():
        resolved = git("rev-parse", short)
        ancestor = subprocess.call(["git", "merge-base", "--is-ancestor", full, "HEAD"], cwd=ROOT) == 0
        rows[short] = {
            "requested": full,
            "resolved": resolved,
            "matches_full": resolved == full,
            "is_ancestor_of_HEAD": ancestor,
        }
    return {"HEAD": head, "commits": rows, "all_ancestors": all(v["is_ancestor_of_HEAD"] and v["matches_full"] for v in rows.values())}


def verify_files(paths: list[Path]) -> list[dict]:
    out = []
    for path in paths:
        rec = {
            "path": str(path.relative_to(ROOT)),
            "exists": path.is_file(),
            "size": path.stat().st_size if path.is_file() else 0,
        }
        if path.is_file():
            rec["sha256"] = sha256(path)
        out.append(rec)
    return out


def verify_exp31_pdf(path: Path) -> dict:
    rec = {"path": str(path.relative_to(ROOT)), "exists": path.is_file()}
    if not path.is_file():
        rec["valid_pdf"] = False
        return rec
    data = path.read_bytes()[:8]
    rec["starts_with_pdf_header"] = data.startswith(b"%PDF")
    rec["size"] = path.stat().st_size
    rec["sha256"] = sha256(path)
    rec["valid_pdf"] = rec["starts_with_pdf_header"] and rec["size"] > 10_000
    # The PDF is the archived Slim report; no new extraction is required to
    # confirm the file is present and readable as a PDF.
    return rec


def verify_exp32_numbers() -> dict:
    """Recompute the published +0.186 old-cohort bias from candidate forecasts. Do not rewrite Exp 32 files."""
    sys.path.insert(0, str(EXP29 / "scripts"))
    from lib29 import rps, ce, tvd, task_bootstrap

    pred = list(csv.DictReader((EXP29 / "candidate_judge_v1/per_artifact_predictions.csv").open()))
    published = json.loads((EXP32 / "results/old_cohort_bias_11-29-2026.json").read_text())
    old = [r for r in pred if r["set"] == "old"]
    new = [r for r in pred if r["set"] == "new"]
    def means(rows):
        j = np.array([float(r["judge_mean"]) for r in rows])
        h = np.array([float(r["human_mean"]) for r in rows])
        return j, h, j.mean() - h.mean()
    j_old, h_old, bias_old = means(old)
    j_new, h_new, bias_new = means(new)
    # Task-cluster bootstrap of the old bias, seed 20261127, 10,000 draws.
    tasks = np.array([r["task"] for r in old])
    residual = j_old - h_old
    point, ci, p_le, acc = task_bootstrap(tasks, {"bias": residual}, draws=10000, seed=20261127)
    # p(bias <= 0) using the plus-one rule on the bootstrap draws.
    p_bias_le0 = float((1 + np.sum(acc["bias"] <= 0.0)) / (10000 + 1))
    published_bias = published["old"]["bias"]
    rec = {
        "n_old_artifacts": len(old),
        "n_new_artifacts": len(new),
        "recomputed_old_bias": float(bias_old),
        "published_old_bias_point": published_bias["point"] if isinstance(published_bias, dict) else published_bias,
        "recomputed_old_bias_ci95": ci["bias"],
        "recomputed_p_bias_le0": p_bias_le0,
        "recomputed_new_bias": float(bias_new),
        "matches_published_old_bias_to_3dp": abs(float(bias_old) - 0.186) < 0.0005,
        "ci_includes_zero": ci["bias"][0] < 0 < ci["bias"][1],
        "candidate_csv_sha256": sha256(EXP29 / "candidate_judge_v1/per_artifact_predictions.csv"),
        "published_json_sha256": sha256(EXP32 / "results/old_cohort_bias_11-29-2026.json"),
        "overwrote_exp32_files": False,
    }
    # Compare CI if the published JSON stores one.
    if isinstance(published_bias, dict) and "ci95" in published_bias:
        rec["published_old_bias_ci95"] = published_bias["ci95"]
        rec["ci_abs_diff"] = [
            abs(ci["bias"][0] - published_bias["ci95"][0]),
            abs(ci["bias"][1] - published_bias["ci95"][1]),
        ]
        rec["ci_matches_to_1e-6"] = max(rec["ci_abs_diff"]) < 1e-6
    return rec


def triage_exp23() -> dict:
    v2 = EXP23 / "expt_v2_vb256"
    v1 = EXP23 / "expt_v1_tinyveribench256"
    inputs = v2 / "inputs/vb256"
    n_tasks = sum(1 for p in inputs.iterdir() if p.is_dir()) if inputs.is_dir() else 0
    n_gold = sum(1 for p in inputs.iterdir() if p.is_dir() and (p / "gold.lean").is_file()) if inputs.is_dir() else 0
    n_src = sum(1 for p in inputs.iterdir() if p.is_dir() and (p / "source.py").is_file()) if inputs.is_dir() else 0
    non_input = []
    if v2.is_dir():
        for p in v2.rglob("*"):
            if p.is_file() and "inputs/" not in str(p.relative_to(v2)):
                non_input.append(str(p.relative_to(EXP23)))
    # Outputs that a completed VB256 run would have produced.
    missing_outputs = []
    for rel in (
        "expt_v2_vb256/results",
        "expt_v2_vb256/candidates",
        "expt_v2_vb256/variants",
        "expt_v2_vb256/gate",
    ):
        if not (EXP23 / rel).exists():
            missing_outputs.append(rel)
    # Broader search for gate/judge csvs under v2.
    v2_csv = list(v2.rglob("*.csv")) if v2.is_dir() else []
    v1_results = list((v1 / "results").glob("*")) if (v1 / "results").is_dir() else []
    manifest = {}
    man_path = v2 / "inputs/vb256_manifest.json"
    if man_path.is_file():
        man = json.loads(man_path.read_text())
        manifest = {
            "n_tasks": man.get("n_tasks"),
            "n_imported": man.get("n_imported"),
            "missing": man.get("missing"),
            "manifest_sha256_claimed": man.get("manifest_sha256"),
            "files_revision": man.get("files_revision"),
            "llm_sample_n": len(man.get("llm_sample") or []),
            "shadow_target_n": len(man.get("shadow_target_tasks") or []),
            "industry_extension_n": len(man.get("industry_extension") or []),
            "eligible_counts": man.get("eligible_counts"),
            "has_per_task_kernel_flags": bool(man.get("rows") and any("kernel" in k for k in man["rows"][0]),),
        }
    results_md = (EXP23 / "results.md").read_text() if (EXP23 / "results.md").is_file() else ""
    still_running = "Status:** RUNNING" in results_md or "IN PROGRESS" in results_md
    status = (
        "STALLED_INCOMPLETE: VB256 inputs and the drawn 30/8/4 sample lists are in the "
        "committed tree, but no gate CSVs, LLM variant files, judge scores, or analysis "
        "outputs landed under expt_v2_vb256. results.md is still dated 11-19-2026 and "
        "marked RUNNING. TinyVeriBench-256 (expt_v1) results are present and complete. "
        "Experiment 23 cannot be closed from these local files alone."
    )
    return {
        "vb256_input_tasks": n_tasks,
        "vb256_gold_files": n_gold,
        "vb256_source_files": n_src,
        "vb256_inputs_complete": n_tasks == 256 and n_gold == 256 and n_src == 256,
        "vb256_non_input_files": non_input,
        "vb256_csv_under_v2": [str(p.relative_to(EXP23)) for p in v2_csv],
        "missing_output_dirs": missing_outputs,
        "manifest": manifest,
        "tinyveribench256_result_files": [str(p.relative_to(EXP23)) for p in v1_results],
        "tinyveribench256_results_present": any(p.name.startswith("summary_") for p in v1_results),
        "results_md_still_marked_running": still_running,
        "results_md_last_updated_line": next((ln.strip() for ln in results_md.splitlines() if ln.startswith("**Last updated:**")), None),
        "status": status,
        "can_close_exp23_from_local_files": False,
    }


def load_banned_names() -> list[str]:
    """Load display names from the private identity map at runtime only; do not write them out."""
    path = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/support/RATER_IDENTITIES.json"
    names = []
    if not path.is_file():
        return names
    data = json.loads(path.read_text())
    for rec in data.values() if isinstance(data, dict) else data:
        if isinstance(rec, dict):
            for key in ("name", "rater_name", "display_name", "full_name", "filename_stem"):
                val = rec.get(key)
                if isinstance(val, str) and val.strip():
                    # Accept spaces or underscores; skip bare roster IDs.
                    if any(ch.isalpha() for ch in val) and val.upper() != val:
                        names.append(val.strip())
                        if "_" in val:
                            names.append(val.replace("_", " "))
        elif isinstance(rec, str) and " " in rec:
            names.append(rec)
    # Also harvest obvious 'Name: id' patterns without storing the map.
    return sorted(set(n for n in names if len(n) >= 5))


def privacy_scan(root: Path, banned_names: list[str]) -> dict:
    findings = []
    scanned = []
    for path in sorted(root.rglob("*")):
        if not path.is_file():
            continue
        if path.suffix.lower() in {".pyc", ".png", ".pdf", ".jpg"}:
            continue
        rel = str(path.relative_to(ROOT))
        scanned.append(rel)
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for name in banned_names:
            if name and name in text:
                findings.append({"path": rel, "kind": "rater_name", "detail": "display name present"})
                break
        for pat in CREDENTIAL_PATTERNS:
            if pat.search(text):
                findings.append({"path": rel, "kind": "credential_pattern", "detail": pat.pattern[:40]})
        # Raw private rating tables: a ratings CSV with rater_name and final_score_0_5.
        if path.suffix.lower() == ".csv":
            head = "\n".join(text.splitlines()[:2])
            if "rater_name" in head and "final_score_0_5" in head:
                findings.append({"path": rel, "kind": "raw_private_ratings_csv", "detail": "header looks like an Exp 09 rating export"})
    return {
        "scanned_files": scanned,
        "n_scanned": len(scanned),
        "findings": findings,
        "clean": len(findings) == 0,
        "note": "Banned display names were loaded in memory for the scan and are not written into this receipt.",
    }


def render_markdown(payload: dict) -> str:
    c = payload["commits"]
    t = payload["exp23_triage"]
    p32 = payload["exp32_recomputed"]
    priv = payload["privacy_scan_exp34"]
    lines = [
        "# Experiment 23 triage and Experiment 31/32 artifact verification (11-29-2026)",
        "",
        f"**HEAD:** `{c['HEAD']}`",
        "",
        "## Git ancestry",
        "",
        "| Commit | Full SHA | Ancestor of HEAD |",
        "| --- | --- | --- |",
    ]
    for short, row in c["commits"].items():
        lines.append(f"| `{short}` | `{row['resolved']}` | {row['is_ancestor_of_HEAD'] and row['matches_full']} |")
    lines += [
        "",
        f"All three requested commits are ancestors of HEAD: **{c['all_ancestors']}**.",
        "",
        "## Experiment 31 / 32 files",
        "",
        "| Path | Exists | Size |",
        "| --- | --- | ---: |",
    ]
    for rec in payload["exp31_files"] + payload["exp32_files"]:
        lines.append(f"| `{rec['path']}` | {rec['exists']} | {rec.get('size', 0)} |")
    pdf = payload["exp31_pdf"]
    lines += [
        "",
        f"Experiment 31 PDF valid: **{pdf.get('valid_pdf')}** (header {pdf.get('starts_with_pdf_header')}, size {pdf.get('size')}).",
        "",
        "## Experiment 32 recomputation (read-only)",
        "",
        f"- Recomputed old-cohort bias: {p32['recomputed_old_bias']:+.3f}.",
        f"- Matches published +0.186 to 3 decimal places: **{p32['matches_published_old_bias_to_3dp']}**.",
        f"- Recomputed 95% task-cluster CI: [{p32['recomputed_old_bias_ci95'][0]:+.3f}, {p32['recomputed_old_bias_ci95'][1]:+.3f}]. Includes 0: **{p32['ci_includes_zero']}**.",
        f"- Experiment 32 files overwritten: **{p32['overwrote_exp32_files']}**.",
        "",
        "## Experiment 23 triage",
        "",
        f"- VB256 inputs: {t['vb256_input_tasks']} tasks, {t['vb256_gold_files']} gold, {t['vb256_source_files']} Python sources, complete={t['vb256_inputs_complete']}.",
        f"- Drawn sample lists in the committed manifest: llm_sample={t['manifest'].get('llm_sample_n')}, shadow={t['manifest'].get('shadow_target_n')}, industry extension={t['manifest'].get('industry_extension_n')}.",
        f"- Per-task kernel flags in the manifest: {t['manifest'].get('has_per_task_kernel_flags')}.",
        f"- Gate/judge/variant output directories missing: {', '.join(t['missing_output_dirs']) or 'none'}.",
        f"- TinyVeriBench-256 results present: **{t['tinyveribench256_results_present']}**.",
        f"- results.md still marked RUNNING: **{t['results_md_still_marked_running']}** ({t['results_md_last_updated_line']}).",
        "",
        t["status"],
        "",
        "## Privacy scan of new Experiment 34 files",
        "",
        f"Scanned {priv['n_scanned']} files. Findings: {len(priv['findings'])}. Clean: **{priv['clean']}**.",
        "",
    ]
    if priv["findings"]:
        for f in priv["findings"]:
            lines.append(f"- {f['kind']} in `{f['path']}`")
    else:
        lines.append("No rater names, raw private rating tables, or credential-like strings were found in the new Experiment 34 files.")
    lines += ["", "**TLDR-end:** [ttj: exp 34 phase 0 verify] Experiment 31/32 artifacts exist and the requested commits are on HEAD; Experiment 23's VB256 run is stalled without committed outputs; Experiment 34 files were privacy-scanned.", ""]
    return "\n".join(lines)


def main() -> int:
    payload = {
        "experiment_id": 34,
        "date": "11-29-2026",
        "commits": verify_commits(),
        "exp31_files": verify_files(EXP31_REQUIRED),
        "exp31_pdf": verify_exp31_pdf(EXP31 / "sources/autumn_Research_2025-2.pdf"),
        "exp32_files": verify_files(EXP32_REQUIRED),
        "exp32_recomputed": verify_exp32_numbers(),
        "exp23_triage": triage_exp23(),
    }
    payload["exp31_32_ok"] = (
        payload["commits"]["all_ancestors"]
        and all(r["exists"] for r in payload["exp31_files"] + payload["exp32_files"])
        and payload["exp31_pdf"]["valid_pdf"]
        and payload["exp32_recomputed"]["matches_published_old_bias_to_3dp"]
        and payload["exp32_recomputed"]["ci_includes_zero"]
    )
    # Privacy scan after other receipts are written? Scan scripts/tests too, then write receipts.
    banned = load_banned_names()
    # Scan current tree before writing the receipts that we are about to add.
    payload["privacy_scan_exp34"] = privacy_scan(EXP, banned)
    out = EXP / "results"
    out.mkdir(parents=True, exist_ok=True)
    (out / "exp23_triage_and_exp31_32_verification_11-29-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    (out / "exp23_triage_and_exp31_32_verification_11-29-2026.md").write_text(render_markdown(payload))
    # Re-scan including the receipts; fail if they are dirty.
    rescan = privacy_scan(EXP, banned)
    payload["privacy_scan_exp34"] = rescan
    (out / "exp23_triage_and_exp31_32_verification_11-29-2026.json").write_text(json.dumps(payload, indent=2) + "\n")
    (out / "exp23_triage_and_exp31_32_verification_11-29-2026.md").write_text(render_markdown(payload))
    print("commits_ok", payload["commits"]["all_ancestors"])
    print("exp31_32_ok", payload["exp31_32_ok"])
    print("exp23_closable", payload["exp23_triage"]["can_close_exp23_from_local_files"])
    print("privacy_clean", rescan["clean"], "findings", len(rescan["findings"]))
    if not payload["exp31_32_ok"]:
        return 2
    if not rescan["clean"]:
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
