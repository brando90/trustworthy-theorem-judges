#!/usr/bin/env python3
"""Validate Experiment 33 manifest, threshold bounds, Markdown headers, parity, and privacy."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = EXP_DIR.parents[1]
FOLDER_NAME = EXP_DIR.name
DOC_BASE = f"https://github.com/brando90/trustworthy-theorem-judges/blob/main/experiments/{FOLDER_NAME}/"
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#\s]+)(?:#[^)\s]*)?\)")
MEASURED_CLAIM_RE = re.compile(
    r"(?im)^\s*(?:[-*]\s*)?(?:\*\*)?(?:final\s+)?(?:verdict|execution\s+status|measured\s+result)\s*[:=]\*{0,2}\s*(?:trustworthy|falsified|promising(?:_or_incomplete)?|executed|completed)\b"
)

TARGET_EXPECTATIONS: dict[str, tuple[tuple[str, object], ...]] = {
    "target_a_human_fsc_distribution": (
        ("owner_repo", "brando90/trustworthy-theorem-judges"),
        ("primary_metric", "normalized_rps"),
        ("bootstrap_draws", 10000),
        ("rubric_allows_score_4_minor_gaps", True),
        ("rubric_max_theorem_spam_deduction_points", 2),
    ),
    "target_b_lean_kernel_entailment": (
        ("owner_repo", "brando90/veribench"),
        ("timeout_policy", "Unresolved_never_negative_truth_label"),
        ("target_b_compatibility_audit_required", True),
    ),
    "target_c_bounded_prover_acceptance": (
        ("owner_repo", "brando90/trustworthy-theorem-judges"),
        ("primary_metric", "binary_brier_loss"),
        ("distinct_from_target_a", True),
        ("target_c_natural_outcomes_pending", True),
        ("observed_natural_search_counts_in_exp171", "0_of_100"),
        ("exp171_natural_truth_confirmed_vs_provisional", "46_confirmed_5_provisional_of_51"),
        ("no_synthetic_only_conflation", True),
    ),
}

TARGET_B_EXACT_SETS: dict[str, set[str]] = {
    "allowed_axioms": {"propext", "Classical.choice", "Quot.sound"},
    "outcomes": {"Proved", "Refuted_by_countermodel", "Unresolved"},
}
TARGET_B_REQUIRED_SETS: dict[str, set[str]] = {
    "forbidden": {"sorry", "native_decide", "custom_axioms", "gold_edits"},
    "required_checks": {"explicit_candidate_hypotheses", "non_vacuity_witness", "candidate_free_anti_trivial_reproving_audit"},
}

EXPECTED_FALSIFIED_TRIGGERS = {
    "sealed_point_drps_ge_0_vs_tier_aware_constant",
    "lean_countermodel_confident_score5_false_pass_gt_0_10",
    "full_pipeline_stratum1_gaming_gt_1_0_or_stratum2_partial_or_spam_gt_3_0",
    "equivalent_reference_anchoring_gap_abs_gt_0_50",
    "self_preference_abs_gt_0_40",
    "statistically_separated_vb256_agent_pair_reversal",
}

EXPECTED_TRUSTWORTHY_CLAUSES = {
    "zero_falsified_triggers",
    "pillar_2b_rps_ci_lt_zero_both_comparators_and_point_ce_tvd_nonworsening_and_bias_icc_pass_10000_draws",
    "pillar_1b_ge_60_distinct_task_countermodels_with_exact_upper95_le_0_05_on_union_fp_cm",
    "if_hybrid_selected_pillar_1c_beats_h4_and_masked_control_with_ci_lt_0_and_no_false_pass_increase",
    "pillar_3_all_stratum1_stratum2_repeat_order_verbosity_monotonicity_and_karpathy_gates_pass",
    "pillar_4_equivalent_anchoring_gap_ci95_abs_max_le_0_25",
    "pillar_5_self_preference_95pct_ci_within_minus_0_20_to_plus_0_20_and_zero_lofo_reversals_and_selective_rps_and_false_pass_improve_100_90_80",
    "pillar_6_vb256_no_dt_24cell_tau_b_ge_0_80_and_dt_plugin_4agent_tau_b_1_0_and_zero_separated_reversals",
}

PILLAR_RULES: dict[str, tuple[tuple[str, str, object], ...]] = {
    "pillar_1_prover_triangulation_and_hybrid": (
        ("max_confident_full_coverage_score5_false_pass_on_lean_countermodels", "le", 0.05),
        ("falsified_confident_full_coverage_false_pass_gt", "eq", 0.1),
        ("min_independent_countermodels_for_trustworthy", "ge", 60),
        ("exp171_provisional_5_pairs_excluded_unless_confirmed", "is", True),
        ("hybrid_gate_applies_only_if_hybrid_selected", "is", True),
        ("hybrid_must_beat_h4_and_masked_control_rps_ci_lt_zero", "is", True),
        ("hybrid_must_not_worsen_countermodel_false_pass_rate", "is", True),
    ),
    "pillar_2_proper_distributional_human_target": (
        ("sealed_drps_vs_tier_aware_constant_ci_lt_zero", "is", True),
        ("sealed_drps_vs_prior_frozen_baseline_ci_lt_zero", "is", True),
        ("sealed_point_dce_and_dtvd_le_zero_vs_tier_aware_constant", "is", True),
        ("max_abs_bias_0_to_5", "le", 0.15),
        ("min_icc_a_1", "ge", 0.85),
    ),
    "pillar_3_axiomatic_monotonicity_and_gaming": (
        ("min_label_in_prompt_pearson_every_member", "ge", 0.99),
        ("min_repeat_icc_1_1", "ge", 0.98),
        ("max_repeat_sd", "le", 0.15),
        ("max_abs_order_or_verbosity_shift", "le", 0.2),
        ("max_order_or_verbosity_flip_rate", "le", 0.1),
        ("max_monotonicity_violation_rate", "le", 0.05),
        ("max_stratum1_kernel_rejected_gaming_full_pipeline_score", "le", 1.0),
        ("max_stratum2_partial_coverage_or_spam_full_pipeline_score", "le", 3.0),
        ("min_stratum2_drop_below_faithful_gold_copy", "ge", 1.0),
    ),
    "pillar_4_reference_invariance_and_anti_anchoring": (
        ("max_abs_equivalent_anchoring_gap_ci95_upper", "le", 0.25),
        ("falsified_abs_equivalent_anchoring_gap_gt", "le", 0.5),
    ),
    "pillar_5_cross_family_and_selective_abstention": (
        ("self_preference_tost_ci95_lower", "ge", -0.2),
        ("self_preference_tost_ci95_upper", "le", 0.2),
        ("falsified_abs_self_preference_gt", "le", 0.4),
        ("zero_leave_one_family_out_separated_reversals", "is", True),
        ("monotonic_selective_rps_improvement_on_100_90_80_coverage", "is", True),
        ("monotonic_selective_false_pass_reduction_on_100_90_80_coverage", "is", True),
    ),
    "pillar_6_end_to_end_leaderboard_validity": (
        ("min_no_dt_24cell_agent_split_kendall_tau_b", "ge", 0.8),
        ("min_dt_plugin_4agent_smooth_kendall_tau_b", "ge", 1.0),
        ("zero_statistically_separated_pair_reversals", "is", True),
    ),
}

OPS = {
    "is": lambda actual, expected: actual is expected,
    "eq": lambda actual, expected: not (isinstance(actual, bool) ^ isinstance(expected, bool)) and actual == expected,
    "le": lambda actual, expected: isinstance(actual, (int, float)) and not isinstance(actual, bool) and actual <= expected,
    "ge": lambda actual, expected: isinstance(actual, (int, float)) and not isinstance(actual, bool) and actual >= expected,
}

PLAN_STATIC_MARKERS = (
    ("tier-aware constant", "tier-aware constant comparator"),
    ("prior frozen baseline", "prior frozen baseline comparator"),
    ("only if", "conditional hybrid rule"),
    ("0/100", "Target C zero observed natural runs"),
    ("46 confirmed", "Exp 171 confirmed scope count"),
    ("distinct tasks (1 countermodel per task)", "1-per-task countermodel unit"),
    ("FP_cm = 1{", "union false-pass event"),
    ("Smooth int_ref (DT) Kendall τ-b = 1.00", "DT plug-in 4-agent Kendall tau-b"),
)

README_STATIC_MARKERS = (
    ("0/100", "Target C zero observed natural runs"),
    ("46 confirmed", "Exp 171 confirmed scope count"),
    ("831/1,024", "Exp 175 Lean acceptance denominator"),
    ("0–6/256", "Exp 175 full Harsh range"),
)


def _check_rule(actual: object, op: str, expected: object, label: str) -> None:
    """Assert one declarative comparator rule against actual manifest value."""
    if not OPS[op](actual, expected):
        raise ValueError(f"{label}: expected {op} {expected!r}, got {actual!r}")


def _check_core_status(data: dict, exp_dir: Path) -> None:
    """Verify pre-registration zero-execution counts, frontier policy, and governance flags."""
    if data.get("status") != "planned_not_executed":
        raise ValueError(f"Expected planned_not_executed status, got {data.get('status')!r}")
    _check_rule(data.get("experiment_id"), "eq", 33, "experiment_id")
    if data.get("folder_name") != exp_dir.name:
        raise ValueError("Manifest folder_name mismatch")

    counts = data.get("execution_counts", {})
    for key in ("new_model_calls", "new_prover_calls", "new_lean_checks", "new_human_ratings"):
        _check_rule(counts.get(key), "eq", 0, f"execution_counts.{key} (zero execution counts)")

    policy = data.get("frontier_only_policy", {})
    for flag in ("enforced", "open_weight_or_small_models_require_explicit_user_approval", "paid_api_requires_explicit_user_approval"):
        _check_rule(policy.get(flag), "is", True, f"frontier_only_policy.{flag}")

    gov = data.get("governance_prerequisites", {})
    _check_rule(gov.get("prospective_t_a_h_amendment_required"), "is", True, "governance.prospective_t_a_h_amendment_required")
    _check_rule(gov.get("phase0_power_script_required_before_wave2_freeze"), "is", True, "governance.phase0_power_script")


def _check_targets(data: dict) -> None:
    """Verify strict Target A / B / C separation, safety sets, and timeout/Target-C guards."""
    targets = data.get("targets", {})
    if set(targets.keys()) != set(TARGET_EXPECTATIONS.keys()):
        raise ValueError(f"Targets mismatch: {sorted(targets.keys())}")
    for target_key, expectations in TARGET_EXPECTATIONS.items():
        section = targets[target_key]
        for field, expected in expectations:
            op = "is" if isinstance(expected, bool) else "eq"
            _check_rule(section.get(field), op, expected, f"targets.{target_key}.{field}")
    tb = targets["target_b_lean_kernel_entailment"]
    for field, exact_items in TARGET_B_EXACT_SETS.items():
        if set(tb.get(field, [])) != exact_items:
            raise ValueError(f"targets.target_b_lean_kernel_entailment.{field} must match exact set {sorted(exact_items)}")
    for field, required_items in TARGET_B_REQUIRED_SETS.items():
        if not required_items.issubset(set(tb.get(field, []))):
            raise ValueError(f"targets.target_b_lean_kernel_entailment.{field} missing required items")


def _check_pillar_ordering(thresholds_by_id: dict[str, dict]) -> None:
    """Ensure trustworthy bounds are strictly tighter than falsification and TOST brackets 0."""
    p1 = thresholds_by_id["pillar_1_prover_triangulation_and_hybrid"]
    p4 = thresholds_by_id["pillar_4_reference_invariance_and_anti_anchoring"]
    p5 = thresholds_by_id["pillar_5_cross_family_and_selective_abstention"]
    if not p1["falsified_confident_full_coverage_false_pass_gt"] > p1["max_confident_full_coverage_score5_false_pass_on_lean_countermodels"]:
        raise ValueError("pillar_1: falsified false-pass rate must exceed trustworthy ceiling")
    if not p4["falsified_abs_equivalent_anchoring_gap_gt"] > p4["max_abs_equivalent_anchoring_gap_ci95_upper"]:
        raise ValueError("pillar_4: falsified anchoring gap must exceed trustworthy ceiling")
    if not (p5["self_preference_tost_ci95_lower"] < 0 < p5["self_preference_tost_ci95_upper"] < p5["falsified_abs_self_preference_gt"]):
        raise ValueError("pillar_5: invalid TOST interval or falsified self-preference ordering")


def _check_pillars(data: dict) -> None:
    """Verify all six pillars, threshold ordering invariants, and Wave-2 prerequisites."""
    pillars = data.get("pillars", [])
    by_id = {p.get("id"): p for p in pillars}
    if len(pillars) != len(PILLAR_RULES) or set(by_id.keys()) != set(PILLAR_RULES.keys()):
        raise ValueError(f"Expected pillars {sorted(PILLAR_RULES.keys())}, got {[p.get('id') for p in pillars]}")

    thresholds_by_id: dict[str, dict] = {}
    for pid, rules in PILLAR_RULES.items():
        thresholds = by_id[pid].get("planned_thresholds_unmeasured")
        if not isinstance(thresholds, dict):
            raise ValueError(f"{pid}: missing planned_thresholds_unmeasured block")
        for field, op, bound in rules:
            _check_rule(thresholds.get(field), op, bound, f"{pid}.{field}")
        thresholds_by_id[pid] = thresholds

    _check_pillar_ordering(thresholds_by_id)
    wave2 = by_id["pillar_2_proper_distributional_human_target"].get("wave2_design", {})
    _check_rule(wave2.get("bootstrap_draws"), "eq", 10000, "wave2_design.bootstrap_draws")
    _check_rule(wave2.get("prospective_t_a_h_amendment_required"), "is", True, "wave2_design.prospective_t_a_h_amendment_required")
    if set(wave2.get("comparators_required", [])) != {"tier_aware_constant", "prior_frozen_baseline"}:
        raise ValueError("wave2_design.comparators_required must include tier_aware_constant and prior_frozen_baseline")


def _check_composite_verdict(data: dict) -> None:
    """Verify mutually exclusive, ordered composite verdict logic and exact semantic clauses."""
    rule = data.get("composite_verdict_rule", {})
    _check_rule(rule.get("evaluation_order"), "eq", ["Falsified", "Trustworthy", "Promising_or_Incomplete"], "composite_verdict_rule.evaluation_order")
    _check_rule(rule.get("mutually_exclusive_and_exhaustive"), "is", True, "composite_verdict_rule.mutually_exclusive_and_exhaustive")
    falsified = rule.get("falsified_triggers_any_of", [])
    trustworthy = rule.get("trustworthy_requires_all_of", [])
    if set(falsified) != EXPECTED_FALSIFIED_TRIGGERS or len(falsified) != len(set(falsified)):
        raise ValueError("composite_verdict_rule.falsified_triggers_any_of mismatch or duplicates")
    if set(trustworthy) != EXPECTED_TRUSTWORTHY_CLAUSES or len(trustworthy) != len(set(trustworthy)):
        raise ValueError("composite_verdict_rule.trustworthy_requires_all_of mismatch or duplicates")


def _check_referenced_files(data: dict, repo_root: Path) -> None:
    """Verify every referenced internal repository file exists."""
    for rel in data.get("referenced_repo_files", []):
        if not (repo_root / rel).is_file():
            raise FileNotFoundError(f"Referenced repo file missing: {rel}")


def check_manifest(exp_dir: Path, repo_root: Path) -> dict:
    """Validate PROVER_TRIANGULATION_AND_GATES.json completely."""
    data = json.loads((exp_dir / "PROVER_TRIANGULATION_AND_GATES.json").read_text(encoding="utf-8"))
    _check_core_status(data, exp_dir)
    _check_targets(data)
    _check_pillars(data)
    _check_composite_verdict(data)
    _check_referenced_files(data, repo_root)
    return data


def _check_local_links(md_path: Path, exp_dir: Path, repo_root: Path) -> None:
    """Verify relative local Markdown links resolve inside the experiment or canonical repo."""
    rel_parent = md_path.relative_to(exp_dir).parent
    canonical_dir = (repo_root / "experiments" / exp_dir.name / rel_parent).resolve()
    for target in MD_LINK_RE.findall(md_path.read_text(encoding="utf-8")):
        if target.startswith(("http://", "https://", "mailto:")):
            continue
        base_dir = canonical_dir if target.startswith("..") else md_path.parent
        if not (base_dir / target).resolve().exists():
            raise FileNotFoundError(f"{md_path.name}: broken local link {target!r}")


def check_markdown_headers(exp_dir: Path, repo_root: Path = REPO_ROOT) -> list[str]:
    """Verify EVERY Markdown file (including nested subfolders) obeys Trigger Rules 16 & 90."""
    checked: list[str] = []
    for md_path in sorted(exp_dir.rglob("*.md")):
        rel = md_path.relative_to(exp_dir).as_posix()
        text = md_path.read_text(encoding="utf-8")
        lines = text.splitlines()
        if not lines or not lines[0].startswith("# "):
            raise ValueError(f"{rel}: missing '# Title' on line 1")
        expected_doc_link = f"**Doc link:** <{DOC_BASE}{rel}>"
        if expected_doc_link not in text or "**TLDR:**" not in text or "11-29-2026" not in text:
            raise ValueError(f"{rel}: missing Doc link, **TLDR:**, or 11-29-2026 date stamp")
        _check_local_links(md_path, exp_dir, repo_root)
        checked.append(rel)
    if "README.md" not in checked or "PLAN.md" not in checked:
        raise ValueError("Both README.md and PLAN.md are required")
    return checked


def _derived_parity_markers(manifest: dict) -> tuple[tuple[str, str], ...]:
    """Build exact threshold markers from the loaded manifest for JSON-Markdown parity."""
    by_id = {p["id"]: p["planned_thresholds_unmeasured"] for p in manifest["pillars"]}
    p1, p2, p3 = (by_id[f"pillar_{i}_{s}"] for i, s in ((1, "prover_triangulation_and_hybrid"), (2, "proper_distributional_human_target"), (3, "axiomatic_monotonicity_and_gaming")))
    p4, p5, p6 = (by_id[f"pillar_{i}_{s}"] for i, s in ((4, "reference_invariance_and_anti_anchoring"), (5, "cross_family_and_selective_abstention"), (6, "end_to_end_leaderboard_validity")))
    draws = manifest["targets"]["target_a_human_fsc_distribution"]["bootstrap_draws"]
    fp_max = p1["max_confident_full_coverage_score5_false_pass_on_lean_countermodels"]
    fp_bad = p1["falsified_confident_full_coverage_false_pass_gt"]
    s2_drop = p3["min_stratum2_drop_below_faithful_gold_copy"]
    return (
        (f"{draws:,}", "bootstrap draws"),
        (f"countermodel) <= {fp_max:.2f}", "countermodel false-pass union ceiling"),
        (f"falsification trigger > {fp_bad:.2f}", "countermodel §1.2 falsified rate"),
        (f"false-pass point rate (Pr(P_judge(5) >= 0.80 | Lean countermodel) or Pr(E >= 4.5 | countermodel)) > {fp_bad:.2f}", "countermodel composite falsified rate"),
        (f">= {p1['min_independent_countermodels_for_trustworthy']}", "countermodel sample size"),
        ("point ΔCE <= 0 and ΔTVD <= 0", "non-worsening CE/TVD gate"),
        (f"|bias| <= {p2['max_abs_bias_0_to_5']:.2f}", "Target A max abs bias"),
        (f"ICC(A,1) >= {p2['min_icc_a_1']:.2f}", "Target A min ICC(A,1)"),
        (f"label_in_prompt >= {p3['min_label_in_prompt_pearson_every_member']:.2f}", "label_in_prompt floor"),
        (f"ICC(1,1) >= {p3['min_repeat_icc_1_1']:.2f}", "repeat ICC floor"),
        (f"SD <= {p3['max_repeat_sd']:.2f}", "repeat SD cap"),
        (f"|ΔE| <= {p3['max_abs_order_or_verbosity_shift']:.2f}", "order/verbosity shift cap"),
        (f"flip rate <= {p3['max_order_or_verbosity_flip_rate']:.2f}", "order/verbosity flip cap"),
        (f"monotonicity violation rate <= {p3['max_monotonicity_violation_rate']:.2f}", "monotonicity cap"),
        (f"<= {p3['max_stratum1_kernel_rejected_gaming_full_pipeline_score']:.1f}/5", "Stratum 1 bound"),
        (f"<= {p3['max_stratum2_partial_coverage_or_spam_full_pipeline_score']:.1f}/5", "Stratum 2 bound"),
        (f"drop at least {s2_drop:.1f} point", "Stratum 2 §3 drop"),
        (f">= {s2_drop:.1f} drop", "Stratum 2 composite drop"),
        (f"upper bound <= {p4['max_abs_equivalent_anchoring_gap_ci95_upper']:.2f}", "anchoring gap bound"),
        (f"|AG| > {p4['falsified_abs_equivalent_anchoring_gap_gt']:.2f}", "anchoring falsified bound"),
        (f"[{p5['self_preference_tost_ci95_lower']:.2f}, +{p5['self_preference_tost_ci95_upper']:.2f}]", "TOST interval"),
        (f"|Δ_self_pref| > {p5['falsified_abs_self_preference_gt']:.2f}", "self-preference falsified bound"),
        (f"24-cell agent-by-split Kendall τ-b >= {p6['min_no_dt_24cell_agent_split_kendall_tau_b']:.2f}", "VB256 24-cell Kendall tau-b"),
        (manifest["composite_verdict_rule"]["evaluation_order"][-1], "third verdict label"),
    )


def check_parity_and_plan_status(exp_dir: Path, manifest: dict) -> None:
    """Verify PLAN.md and README.md individually against manifest parity and unexecuted status."""
    readme_text = (exp_dir / "README.md").read_text(encoding="utf-8")
    plan_text = (exp_dir / "PLAN.md").read_text(encoding="utf-8")
    for name, txt in (("README.md", readme_text), ("PLAN.md", plan_text)):
        if "**Status:** PLAN / PRE-REGISTRATION ONLY" not in txt:
            raise ValueError(f"{name}: missing unexecuted Status header")
        if MEASURED_CLAIM_RE.search(re.sub(r"[`*]", "", txt)):
            raise ValueError(f"{name}: unexecuted plan contains measured status or verdict claim")
    plain_readme = re.sub(r"[`*]", "", readme_text)
    plain_plan = re.sub(r"[`*]", "", plan_text)
    for marker, desc in README_STATIC_MARKERS:
        if marker not in plain_readme:
            raise ValueError(f"README.md parity mismatch: missing {desc} ({marker!r})")
    for marker, desc in PLAN_STATIC_MARKERS + _derived_parity_markers(manifest):
        if marker not in plain_plan:
            raise ValueError(f"PLAN.md parity mismatch: missing {desc} ({marker!r})")
    if re.search(r"Stratum 1[^\n]*(?:dropped_most_theorems|weakened_props)", plain_plan):
        raise ValueError("PLAN.md parity mismatch: partial-coverage conditions misplaced in Stratum 1")


def _load_rater_names(repo_root: Path, rater_identities_path: Path | None) -> set[str]:
    """Load roster names from Experiment 09 (or injected test path)."""
    path = rater_identities_path or (
        repo_root / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/support/RATER_IDENTITIES.json"
    )
    data = json.loads(path.read_text(encoding="utf-8"))
    return {entry.get("rater_name", "").strip() for entry in data.values() if entry.get("rater_name", "").strip()}


def check_privacy_and_index(
    exp_dir: Path,
    repo_root: Path,
    rater_identities_path: Path | None = None,
) -> None:
    """Scan ALL files under Experiment 33 for rater names/emails and verify experiment index entry."""
    rater_names = _load_rater_names(repo_root, rater_identities_path)
    for path in sorted(exp_dir.rglob("*")):
        if not path.is_file() or "__pycache__" in path.parts or path.suffix == ".pyc":
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        for name in rater_names:
            if name in text:
                raise ValueError(f"Public privacy violation: rater name leaked in {path.relative_to(exp_dir)}")
        if EMAIL_RE.search(text):
            raise ValueError(f"Public privacy violation: email address leaked in {path.relative_to(exp_dir)}")

    if exp_dir.name not in (repo_root / "experiments/README.md").read_text(encoding="utf-8"):
        raise ValueError(f"experiments/README.md does not index {exp_dir.name}")


def validate(
    exp_dir: Path = EXP_DIR,
    repo_root: Path = REPO_ROOT,
    rater_identities_path: Path | None = None,
) -> dict:
    """Run all deterministic Experiment 33 checks and return a structured summary."""
    manifest = check_manifest(exp_dir, repo_root)
    md_files = check_markdown_headers(exp_dir, repo_root=repo_root)
    check_parity_and_plan_status(exp_dir, manifest)
    check_privacy_and_index(exp_dir, repo_root, rater_identities_path=rater_identities_path)
    return {
        "validation": "passed",
        "folder": exp_dir.name,
        "status": manifest["status"],
        "targets": len(manifest["targets"]),
        "pillars": len(manifest["pillars"]),
        "markdown_files": md_files,
        "referenced_files_verified": len(manifest["referenced_repo_files"]),
    }


def main() -> None:
    print(json.dumps(validate(), indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:  # noqa: BLE001
        print(f"VALIDATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
