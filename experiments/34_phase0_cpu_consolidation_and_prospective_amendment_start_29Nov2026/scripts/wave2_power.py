#!/usr/bin/env python3
"""Reproducible Phase 0 Wave-2 sample-size / task-count power script.

CPU only. No model, API, or prover calls. Seeded and deterministic.

This script reproduces two already-published planning calculations and places
them side by side, because they answer different questions:

1. Experiment 30 interval-width extrapolation: hold the 20-task paired RPS
   point estimate fixed and shrink only the upper distance as 1/sqrt(m).
   The first integer m at which the extrapolated upper bound is negative is 23.
   That is a planning figure, not a measured interval and not 80% power.

2. Experiment 15 asymptotic sizing: implied unit-level standard deviations
   from saved 95% intervals, then task-family counts for a chosen half-width
   or for 80% power at a two-sided 5% level. The middle case is 13 / 49 / 234
   families to detect the archived gaps 0.0242 / 0.0123 / 0.0056, and
   37 [3-155] families for a +/-0.01 half-width.

The script also reports 80% power task counts under those explicit cluster
variance assumptions for the Experiment 30 paired RPS contrast, so Wave-2
sizing is not guessed from heuristics.

    python3 wave2_power.py
    python3 wave2_power.py --output-dir /path/to/results
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
ROOT = EXP.parents[1]
DEFAULT_OUT = EXP / "results"

SEED = 20261129
Z_95_TWO_SIDED = 1.959963984540054  # standard normal 0.975 quantile
Z_80_POWER = 0.8416212335729143     # standard normal 0.80 quantile

# Experiment 30 published 20-task paired RPS (F8 minus set-aware constant),
# 10,000-draw task bootstrap, seed 20261127. From
# experiments/30_.../results/analysis_11-27-2026.json -> task_extrapolation.full
EXP30_POINT = -0.03513280111655181
EXP30_LO = -0.07636605984710658
EXP30_HI = 0.0020095251131641207
EXP30_N_TASKS = 20
EXP30_P_GE0 = 0.0326967303269673
EXP30_CROSSING_PUBLISHED = 23

# Experiment 15 published table (METHODS_AND_ALLOCATION.md), also stored in
# results/costed_allocation.json. Gaps are absolute paired RPS differences
# from the archived learning-curve study.
EXP15_GAPS = {
    "observed_gap_at_4_training_tasks": 0.024234,
    "observed_gap_at_12_training_tasks": 0.012299,
    "observed_gap_at_20_training_tasks": 0.005626,
}
EXP15_HALF_WIDTHS = (0.02, 0.01, 0.005)
# Rounded prose in Experiment 15 / Experiment 33: 0.024 / 0.012 / 0.006 and 13/49/234.
EXP15_PROSE_GAPS = (0.024, 0.012, 0.006)
EXP15_PROSE_POWER_MIDDLE = (13, 49, 234)
EXP15_PROSE_HALFWIDTH_001 = (37, 3, 155)  # middle, low, high


def implied_sd(low: float, high: float, units: int) -> float:
    """Unit-level SD implied by a 95% interval for a mean over `units` units."""
    if units <= 0:
        raise ValueError("units must be positive")
    return (high - low) / (2.0 * Z_95_TWO_SIDED) * math.sqrt(units)


def units_for_half_width(sd: float, half_width: float) -> int:
    if half_width <= 0:
        raise ValueError("half_width must be positive")
    return math.ceil((Z_95_TWO_SIDED * sd / half_width) ** 2)


def units_for_power(sd: float, difference: float) -> int:
    """Task families for 80% power at a two-sided 5% level (normal approximation)."""
    if difference == 0:
        raise ValueError("difference must be nonzero")
    return math.ceil(((Z_95_TWO_SIDED + Z_80_POWER) * sd / abs(difference)) ** 2)


def half_width_at(sd: float, units: int) -> float:
    return Z_95_TWO_SIDED * sd / math.sqrt(units)


def exp30_upper(m: int, point: float = EXP30_POINT, hi: float = EXP30_HI, n0: int = EXP30_N_TASKS) -> float:
    """Hold the point estimate fixed; scale only the upper distance by sqrt(n0 / m)."""
    if m <= 0:
        raise ValueError("m must be positive")
    return point + (hi - point) * math.sqrt(n0 / m)


def first_crossing_m(point: float = EXP30_POINT, hi: float = EXP30_HI, n0: int = EXP30_N_TASKS, m_max: int = 200) -> int:
    """Smallest integer m >= 1 at which the extrapolated upper bound is strictly negative."""
    for m in range(1, m_max + 1):
        if exp30_upper(m, point, hi, n0) < 0:
            return m
    raise RuntimeError(f"extrapolated upper bound stays non-negative through m={m_max}")


def exp30_block() -> dict:
    crossing = first_crossing_m()
    curve = []
    for m in range(20, 41):
        upper = exp30_upper(m)
        curve.append({
            "n_tasks": m,
            "extrapolated_upper": upper,
            "label": "EXTRAPOLATION. Planning only. Not a measured human interval.",
        })
    implied = implied_sd(EXP30_LO, EXP30_HI, EXP30_N_TASKS)
    return {
        "description": (
            "Experiment 30 interval-width extrapolation for the 20-task F8 minus "
            "set-aware-constant paired RPS. The point estimate is held fixed; only "
            "the distance from that point to the upper 95% endpoint scales as 1/sqrt(m). "
            "This is not 80% power and not a certification that m new tasks would pass."
        ),
        "source": "experiments/30_rank_next_human_ratings_by_judge_ensemble_uncertainty_and_power_curve_for_the_held_out_rps_gain_start_27Nov2026/results/analysis_11-27-2026.json",
        "seed_of_source_interval": 20261127,
        "bootstrap_draws_of_source_interval": 10000,
        "n_tasks_source": EXP30_N_TASKS,
        "paired_rps_point": EXP30_POINT,
        "paired_rps_ci95": [EXP30_LO, EXP30_HI],
        "p_ge0_plus1": EXP30_P_GE0,
        "formula": "upper(m) = point + (hi - point) * sqrt(20 / m)",
        "upper_at_22": exp30_upper(22),
        "upper_at_23": exp30_upper(23),
        "crossing_task_count": crossing,
        "published_crossing_task_count": EXP30_CROSSING_PUBLISHED,
        "matches_published_crossing": crossing == EXP30_CROSSING_PUBLISHED,
        "curve_20_to_40": curve,
        "implied_task_sd_from_20_task_interval": implied,
        "power_80_for_this_point_effect": units_for_power(implied, EXP30_POINT),
        "half_width_at_23": half_width_at(implied, 23),
        "half_width_at_37": half_width_at(implied, 37),
        "half_width_at_51": half_width_at(implied, 51),
        "assumption": (
            "New tasks would have the same mean paired RPS as these 20. Only the "
            "task-bootstrap upper distance shrinks as 1/sqrt(m)."
        ),
    }


def load_exp15_recompute() -> dict:
    """Recompute Experiment 15 sizing from the archived source JSONs when present."""
    scripts = ROOT / "experiments/15_estimate_required_tasks_solver_configurations_and_human_raters_start_04Nov2026/scripts"
    sys.path.insert(0, str(scripts))
    import costed_allocation as ca  # noqa: E402

    computed = ca.compute()
    return computed


def exp15_block(recomputed: dict | None) -> dict:
    # Prefer live recompute when the archive files are present; always pin the
    # published table so a missing archive cannot silently change the prose checks.
    if recomputed is None:
        sds = {
            "low": 0.008247,
            "middle": 0.030659,
            "high": 0.063474,
        }
        source_note = "Pinned from experiments/15_.../results/costed_allocation.json because a live recompute was not supplied."
        gaps = dict(EXP15_GAPS)
    else:
        sd_map = recomputed["paired_rps_contrast_sd"]
        sds = {
            "low": sd_map["one_fit_fixed_about_9_test_families"]["implied_sd"],
            "middle": sd_map["averaged_forecasts_25_tasks"]["implied_sd"],
            "high": sd_map["refit_and_reselect_about_9_test_families"]["implied_sd"],
        }
        gaps = dict(recomputed["observed_absolute_differences"])
        source_note = "Recomputed from the Experiment 15 archive sources via costed_allocation.compute()."

    cases = {}
    for name, sd in sds.items():
        cases[name] = {
            "implied_sd": sd,
            "units_for_half_width": {f"{w:g}": units_for_half_width(sd, w) for w in EXP15_HALF_WIDTHS},
            "units_for_80_percent_power": {k: units_for_power(sd, d) for k, d in gaps.items()},
            "half_width_at_25": half_width_at(sd, 25),
        }

    middle_power = [
        cases["middle"]["units_for_80_percent_power"]["observed_gap_at_4_training_tasks"],
        cases["middle"]["units_for_80_percent_power"]["observed_gap_at_12_training_tasks"],
        cases["middle"]["units_for_80_percent_power"]["observed_gap_at_20_training_tasks"],
    ]
    halfwidth_001 = (
        cases["middle"]["units_for_half_width"]["0.01"],
        cases["low"]["units_for_half_width"]["0.01"],
        cases["high"]["units_for_half_width"]["0.01"],
    )
    return {
        "description": (
            "Experiment 15 approach A: implied task-family standard deviation from a "
            "saved 95% interval, then n = ceil(((1.96+0.84) s / delta)^2) for 80% power "
            "at a two-sided 5% level, and n = ceil((1.96 s / w)^2) for half-width w. "
            "Low / middle / high are one-fit-fixed, split-averaged, and refit-and-reselect "
            "variability cases. The gaps are archived CE-vs-Pearson (method 2 vs 4) "
            "paired RPS differences, not the Experiment 30 judge-versus-constant contrast."
        ),
        "source_note": source_note,
        "z_95_two_sided": Z_95_TWO_SIDED,
        "z_80_power": Z_80_POWER,
        "gaps": gaps,
        "prose_gaps_rounded": list(EXP15_PROSE_GAPS),
        "cases": cases,
        "middle_80_percent_power_counts": middle_power,
        "published_middle_80_percent_power_counts": list(EXP15_PROSE_POWER_MIDDLE),
        "matches_published_middle_80_percent_power": middle_power == list(EXP15_PROSE_POWER_MIDDLE),
        "halfwidth_0.01_middle_low_high": list(halfwidth_001),
        "published_halfwidth_0.01_middle_low_high": list(EXP15_PROSE_HALFWIDTH_001),
        "matches_published_halfwidth_0.01": list(halfwidth_001) == list(EXP15_PROSE_HALFWIDTH_001),
    }


def wave2_planning(exp30: dict, exp15: dict) -> dict:
    """Explicit Wave-2 planning summary. Does not invent a single required n."""
    s30 = exp30["implied_task_sd_from_20_task_interval"]
    s_mid = exp15["cases"]["middle"]["implied_sd"]
    s_high = exp15["cases"]["high"]["implied_sd"]
    effects = {
        "exp30_f8_vs_constant_point_0.0351": abs(EXP30_POINT),
        "exp15_gap_at_4_tasks_0.0242": exp15["gaps"]["observed_gap_at_4_training_tasks"],
        "exp15_gap_at_12_tasks_0.0123": exp15["gaps"]["observed_gap_at_12_training_tasks"],
        "exp15_gap_at_20_tasks_0.0056": exp15["gaps"]["observed_gap_at_20_training_tasks"],
        "small_0.010": 0.010,
        "small_0.005": 0.005,
    }
    table = []
    for label, delta in effects.items():
        table.append({
            "effect": label,
            "delta": delta,
            "n80_using_exp30_implied_sd": units_for_power(s30, delta),
            "n80_using_exp15_middle_sd": units_for_power(s_mid, delta),
            "n80_using_exp15_high_sd": units_for_power(s_high, delta),
        })
    return {
        "seed": SEED,
        "primary_wave2_contrasts": (
            "Sealed Wave-2 must beat both the tier-aware constant and the frozen prior "
            "baseline (candidate-fsc-v1) on normalized RPS with 95% task-cluster CI < 0, "
            "and must not worsen point CE or TVD versus the constant. See Experiment 33 PLAN.md §2.2."
        ),
        "do_not_confuse": [
            "Experiment 30's m=23 is the first integer where a point-fixed 1/sqrt(m) upper-bound extrapolation crosses 0. It is not an 80% power calculation.",
            "Experiment 15's 13/49/234 counts are 80% power for archived method-2-versus-method-4 gaps under the middle variability case. Experiment 33 says not to power Wave-2 solely around the -0.005 CE-vs-Pearson residual.",
            "80% power to detect the Experiment 30 point effect (~0.035) under the SD implied by that same 20-task interval is larger than 23, because the observed interval still includes 0.",
            "The effect of a new architecture versus candidate-fsc-v1 is unknown and may be much smaller than 0.035. A count powered only for the constant bar can be underpowered for the prior-baseline bar.",
        ],
        "planning_floor_from_exp30_extrapolation": exp30["crossing_task_count"],
        "n80_for_exp30_point_effect_using_exp30_sd": units_for_power(s30, EXP30_POINT),
        "n80_table": table,
        "recommendation": (
            "Treat m=23 as a published extrapolation floor for the constant-bar upper bound, "
            "not as a certified Wave-2 size. For an 80% power target against a constant-sized "
            f"effect of {abs(EXP30_POINT):.4f} under the Experiment 30 implied SD, plan "
            f"{units_for_power(s30, EXP30_POINT)} sealed task families. If the scientifically "
            "relevant contrast is a small increment over candidate-fsc-v1, use the Experiment 15 "
            "middle/high rows (49-234 or more). Freeze the exact Wave-2 n in the Experiment 02 "
            "amendment only after this script's assumptions are accepted; do not guess."
        ),
    }


def render_markdown(payload: dict) -> str:
    e30 = payload["experiment_30_extrapolation"]
    lo, hi = e30["paired_rps_ci95"]
    e15 = payload["experiment_15_sizing"]
    plan = payload["wave2_planning"]
    lines = [
        "# Phase 0 Wave-2 power and sample-size curve (11-29-2026)",
        "",
        "**Status:** CPU only. $0. No model, API, or prover calls. Deterministic reproduction of Experiment 30 and Experiment 15, plus an explicit 80% power table under those variance assumptions.",
        "",
        "**TLDR:** Experiment 30's point-fixed extrapolation still crosses zero at **m = 23** (upper bound +0.0003 at 22 tasks, -0.0005 at 23). Experiment 15's middle-case 80% power counts still are **13 / 49 / 234** for gaps 0.0242 / 0.0123 / 0.0056, and **37 [3-155]** for a +/-0.01 half-width. These are different questions. 80% power to detect the Experiment 30 point effect of 0.0351, using the SD implied by that 20-task interval, is "
        f"**{plan['n80_for_exp30_point_effect_using_exp30_sd']}** task families, larger than 23, because the measured interval still includes 0.",
        "",
        "## Experiment 30 extrapolation",
        "",
        f"- Source interval: paired RPS {e30['paired_rps_point']:.6f} [{lo:.6f}, {hi:.6f}] on {e30['n_tasks_source']} tasks.",
        f"- Formula: `{e30['formula']}`.",
        f"- Upper bound at 22: {e30['upper_at_22']:+.4f}.",
        f"- Upper bound at 23: {e30['upper_at_23']:+.4f}.",
        f"- Crossing: **m = {e30['crossing_task_count']}** (matches published {e30['published_crossing_task_count']}: {e30['matches_published_crossing']}).",
        f"- Implied task-level SD from that interval: {e30['implied_task_sd_from_20_task_interval']:.6f}.",
        f"- 80% power for this same point effect under that SD: {e30['power_80_for_this_point_effect']} families.",
        "",
        "| Tasks m | Extrapolated upper bound |",
        "| ---: | ---: |",
    ]
    for row in e30["curve_20_to_40"]:
        lines.append(f"| {row['n_tasks']} | {row['extrapolated_upper']:+.4f} |")
    lines += [
        "",
        "## Experiment 15 sizing",
        "",
        e15["description"],
        "",
        f"Live recompute / pin: {e15['source_note']}",
        "",
        f"Middle-case 80% power counts: **{' / '.join(str(x) for x in e15['middle_80_percent_power_counts'])}** "
        f"(published {e15['published_middle_80_percent_power_counts']}; match={e15['matches_published_middle_80_percent_power']}).",
        "",
        f"+/-0.01 half-width families, middle [low-high]: **{e15['halfwidth_0.01_middle_low_high'][0]} "
        f"[{e15['halfwidth_0.01_middle_low_high'][1]}-{e15['halfwidth_0.01_middle_low_high'][2]}]** "
        f"(published {e15['published_halfwidth_0.01_middle_low_high']}; match={e15['matches_published_halfwidth_0.01']}).",
        "",
        "| Variability case | Implied SD | Families for +/-0.02 | +/-0.01 | +/-0.005 | 80% power at 0.0242 / 0.0123 / 0.0056 |",
        "| --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for name in ("low", "middle", "high"):
        c = e15["cases"][name]
        hw = c["units_for_half_width"]
        pw = c["units_for_80_percent_power"]
        lines.append(
            f"| {name} | {c['implied_sd']:.4f} | {hw['0.02']} | {hw['0.01']} | {hw['0.005']} | "
            f"{pw['observed_gap_at_4_training_tasks']} / {pw['observed_gap_at_12_training_tasks']} / {pw['observed_gap_at_20_training_tasks']} |"
        )
    lines += [
        "",
        "## Wave-2 planning (do not guess a single n)",
        "",
        plan["primary_wave2_contrasts"],
        "",
    ]
    for note in plan["do_not_confuse"]:
        lines.append(f"- {note}")
    lines += [
        "",
        f"Planning floor from the Experiment 30 extrapolation: **{plan['planning_floor_from_exp30_extrapolation']}** sealed task families.",
        f"80% power for a 0.0351 constant-bar effect under the Experiment 30 implied SD: **{plan['n80_for_exp30_point_effect_using_exp30_sd']}**.",
        "",
        "| Effect | Delta | n80 (Exp 30 SD) | n80 (Exp 15 middle SD) | n80 (Exp 15 high SD) |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    for row in plan["n80_table"]:
        lines.append(
            f"| {row['effect']} | {row['delta']:.4f} | {row['n80_using_exp30_implied_sd']} | "
            f"{row['n80_using_exp15_middle_sd']} | {row['n80_using_exp15_high_sd']} |"
        )
    lines += [
        "",
        plan["recommendation"],
        "",
        f"Script seed (reserved for any stochastic extension; this run is closed-form): {SEED}.",
        "",
        "**TLDR-end:** [ttj: exp 34 phase 0 power] The Experiment 30 extrapolation still crosses at 23 tasks; the Experiment 15 middle 80% power table still reads 13/49/234 and 37 [3-155]; 80% power for the 0.0351 constant-bar effect under the Experiment 30 interval SD is larger than 23.",
        "",
    ]
    return "\n".join(lines)


def compute(recompute_exp15: bool = True) -> dict:
    recomputed = None
    if recompute_exp15:
        try:
            recomputed = load_exp15_recompute()
        except Exception as exc:  # noqa: BLE001 — report and fall back to pins
            recomputed = None
            fallback_error = f"{type(exc).__name__}: {exc}"
        else:
            fallback_error = None
    else:
        fallback_error = "live recompute disabled"
    exp30 = exp30_block()
    exp15 = exp15_block(recomputed)
    payload = {
        "experiment_id": 34,
        "date": "11-29-2026",
        "status": "phase0_cpu_only",
        "new_model_calls": 0,
        "new_prover_calls": 0,
        "new_api_calls": 0,
        "seed": SEED,
        "experiment_30_extrapolation": exp30,
        "experiment_15_sizing": exp15,
        "wave2_planning": wave2_planning(exp30, exp15),
        "exp15_live_recompute": recomputed is not None,
        "exp15_recompute_error": fallback_error,
    }
    if not exp30["matches_published_crossing"]:
        raise RuntimeError("Experiment 30 crossing does not match the published m=23")
    if not exp15["matches_published_middle_80_percent_power"]:
        raise RuntimeError("Experiment 15 middle 80% power counts do not match 13/49/234")
    if not exp15["matches_published_halfwidth_0.01"]:
        raise RuntimeError("Experiment 15 +/-0.01 counts do not match 37 [3-155]")
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--no-recompute-exp15", action="store_true")
    args = parser.parse_args(argv)
    payload = compute(recompute_exp15=not args.no_recompute_exp15)
    out_dir = args.output_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "wave2_power_11-29-2026.json"
    md_path = out_dir / "wave2_power_11-29-2026.md"
    json_path.write_text(json.dumps(payload, indent=2) + "\n")
    md_path.write_text(render_markdown(payload))
    print(f"wrote {json_path}")
    print(f"wrote {md_path}")
    print(
        "crossing", payload["experiment_30_extrapolation"]["crossing_task_count"],
        "exp15_middle", payload["experiment_15_sizing"]["middle_80_percent_power_counts"],
        "n80_exp30_effect", payload["wave2_planning"]["n80_for_exp30_point_effect_using_exp30_sd"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
