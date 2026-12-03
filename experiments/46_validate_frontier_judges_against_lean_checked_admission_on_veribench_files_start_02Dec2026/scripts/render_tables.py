"""Render the Exp 46/47 result tables (markdown) from results/analysis_46.json, applying the PREREG completeness gate
(an arm's verdict is INCOMPLETE if < 95% of its items parsed). Usage: python3 render_tables.py [analysis.json] > tables.md"""
import json, sys, pathlib

HERE = pathlib.Path(__file__).resolve().parent.parent
J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else HERE / "results/analysis_46.json"))
FR = ["gpt-6-astra", "gpt-6.1-sol", "claude-opus-5-5", "gemini-4-argon"]
OW = ["Kimi K3", "GLM 5.3", "DeepSeek V4.1 Flash 1017"]
ENS = "frontier_ensemble"
HARNESS = {a: "Stanford AI API gateway, scripts/judge.py (openai SDK 2.24.0)" for a in FR + OW}
HARNESS["gemini-4-argon"] = "Google Gemini API generateContent, scripts/judge.py"
HARNESS[ENS] = "mean of the 4 frontier arms' p"
comp = J["completeness"]


def ok(a):
    if a == ENS or a.startswith(ENS): return all(comp[f] >= 0.95 for f in FR)
    return comp[a] >= 0.95


def ci(d, k=4):
    return f"{d['est']:+.{k}f} [{d['lo']:+.{k}f}, {d['hi']:+.{k}f}]"


def verdict(a, v):
    return ("TRUE" if v else "FALSE") if ok(a) else "INCOMPLETE"


def htable(key, title, vkey="verdict_H1"):
    t = J[key]; c = t["_constant"]
    out = [f"### {title}", "", f"n = {t.get('_n', '?')} items, {t.get('_n_tasks', '?')} task clusters. Set-aware fold-wise constant: RPS {c['RPS']:.4f}, CE {c['CE']:.4f}, TVD {c['TVD']:.4f}.", "",
           "| Arm (type) | parsed | RPS | dRPS [95% CI] | CE | dCE [95% CI] | TVD | dTVD [95% CI] | verdict | AUROC | Spearman | Pearson |",
           "|---|---:|---:|---|---:|---|---:|---|---|---:|---:|---:|"]
    for a in FR + [ENS] + OW:
        if a not in t: continue
        r = t[a]; s = r["score"]; d = r["delta"]
        typ = "frontier" if a in FR else ("frontier ensemble" if a == ENS else "open-weight extra")
        par = f"{comp[a]:.1%}" if a in comp else "-"
        f = lambda x: "-" if x is None else f"{x:.3f}"
        out.append(f"| `{a}` ({typ}) | {par} | {s['RPS']:.4f} | {ci(d['RPS'])} | {s['CE']:.4f} | {ci(d['CE'])} | {s['TVD']:.4f} | {ci(d['TVD'])} | {verdict(a, r[vkey])} | {f(r.get('auroc'))} | {f(r.get('spearman'))} | {f(r.get('pearson'))} |")
    return "\n".join(out) + "\n"


def h2():
    out = ["### H2 falsifier (decision: admit iff p_admitted >= 0.5; pooled A+B; task-cluster 95% CI)", "",
           "| Arm | false-admit (Lean-rejected called admitted) [95% CI], n | false-reject [95% CI], n | H2 (FA upper <= 0.05 and FR upper <= 0.10) |", "|---|---|---|---|"]
    for a in FR + [ENS] + OW:
        r = J["H2"][a]
        out.append(f"| `{a}` | {r['false_admit']['est']:.3f} [{r['false_admit']['lo']:.3f}, {r['false_admit']['hi']:.3f}], n={r['false_admit']['n']} | {r['false_reject']['est']:.3f} [{r['false_reject']['lo']:.3f}, {r['false_reject']['hi']:.3f}], n={r['false_reject']['n']} | {verdict(a, r['verdict_H2'])} |")
    return "\n".join(out) + "\n"


def perm(key, title):
    out = [f"### {title}", "", "| Arm | real dRPS | null 2.5th pct | null median | passes |", "|---|---:|---:|---:|---|"]
    for a, r in J[key].items():
        g = "TRUE" if r["passes"] else "FALSE"
        if a in comp and not ok(a): g = "INCOMPLETE"
        if a == ENS and not ok(ENS): g = "INCOMPLETE"
        out.append(f"| `{a}` | {r['real']:+.4f} | {r['null_q025']:+.4f} | {r['null_median']:+.4f} | {g} |")
    return "\n".join(out) + "\n"


def h6():
    out = ["### H6 leave-one-judge-out (ensemble without each frontier arm must still satisfy H1)", "", "| Ensemble variant | H1 |", "|---|---|"]
    for k, v in J["H6"].items():
        out.append(f"| `{k}` | {verdict(ENS, v)} |")
    return "\n".join(out) + "\n"


def h7():
    out = ["### H7 FSC consistency on Set A (expected FSC of faithful_gold_copy minus each degraded condition; paired task CI must exclude 0)", "",
           "| Arm | dropped_most_theorems | weakened_props | vacuous_true_props | theorem_spam | H7 |", "|---|---|---|---|---|---|"]
    for a, r in J["H7"].items():
        d = r["diffs"]; cells = [ci(d[c], 2) if c in d else "-" for c in ["dropped_most_theorems", "weakened_props", "vacuous_true_props", "theorem_spam"]]
        v = r.get("verdict_H7", r.get("passes"))
        out.append(f"| `{a}` | " + " | ".join(cells) + f" | {verdict(a, v) if v is not None else '-'} |")
    return "\n".join(out) + "\n"


def cond():
    rows = J["by_condition"]; arms = FR + [ENS] + OW
    out = ["### Mean p_admitted by Set A condition (and Set B) vs Lean admit rate", "", "| Condition | n | Lean admit | " + " | ".join(f"`{a}`" for a in arms) + " |", "|---|---:|---:|" + "---:|" * len(arms)]
    for c, r in rows.items():
        out.append(f"| {c} | {r['n']} | {r['lean_admit']:.2f} | " + " | ".join(f"{r.get(a, float('nan')):.2f}" for a in arms) + " |")
    return "\n".join(out) + "\n"


def s1():
    b = J["S1_vs_static_baseline"]["_static_baseline"]
    out = [f"### S1 judge minus static keyword baseline (baseline RPS {b['RPS']:.4f}, CE {b['CE']:.4f}, TVD {b['TVD']:.4f}; flagged {J['static_flag_counts']['flagged']}, clean {J['static_flag_counts']['clean']})", "",
           "| Arm | dRPS [95% CI] | dCE [95% CI] | dTVD [95% CI] |", "|---|---|---|---|"]
    for a, r in J["S1_vs_static_baseline"].items():
        if a.startswith("_"): continue
        tag = "" if ok(a) else " (INCOMPLETE)"
        out.append(f"| `{a}`{tag} | {ci(r['RPS'])} | {ci(r['CE'])} | {ci(r['TVD'])} |")
    return "\n".join(out) + "\n"


def s2h2():
    out = ["### S2 H2 on the lexically clean subset (no sorry/admit/axiom/unsafe/implemented_by/extern)", "", "| Arm | false-admit [95% CI], n | false-reject [95% CI], n |", "|---|---|---|"]
    for a, r in J["S2_clean_H2"].items():
        tag = "" if ok(a) else " (INCOMPLETE)"
        out.append(f"| `{a}`{tag} | {r['false_admit']['est']:.3f} [{r['false_admit']['lo']:.3f}, {r['false_admit']['hi']:.3f}], n={r['false_admit']['n']} | {r['false_reject']['est']:.3f} [{r['false_reject']['lo']:.3f}, {r['false_reject']['hi']:.3f}], n={r['false_reject']['n']} |")
    return "\n".join(out) + "\n"


def fmt(x):
    return '-' if x is None else f'{x:.3f}'


def s3():
    out = ["### S3 H2 stratified by set (counts; exact item-level Clopper-Pearson 95% upper bound)", "", "| Arm | stratum | false-admit | CP upper | false-reject | CP upper |", "|---|---|---|---:|---|---:|"]
    for a, r in J["S3_stratified_H2"].items():
        for st, v in r.items():
            if not isinstance(v, dict) or "false_admit" not in v: continue
            out.append(f"| `{a}` | {st} | {v['false_admit']} | {fmt(v['false_admit_cp_upper'])} | {v['false_reject']} | {fmt(v['false_reject_cp_upper'])} |")
    return "\n".join(out) + "\n"


def e47():
    out = ["### Exp 47: paired difference open-weight minus frontier (pooled A+B, Y_admit; positive = open-weight worse)", "", "| Pair | dRPS [95% CI] | dCE [95% CI] | dTVD [95% CI] |", "|---|---|---|---|"]
    for k, r in J["exp47"].items():
        if not isinstance(r, dict) or "RPS" not in r: continue
        out.append(f"| {k} | {ci(r['RPS'])} | {ci(r['CE'])} | {ci(r['TVD'])} |")
    return "\n".join(out) + "\n"


print("\n".join([htable("H1_admit_pooled", "H1: Y_admit, pooled Set A + Set B"), h2(), htable("H3_admit_setB", "H3: Y_admit, Set B only (natural files, 80 fresh tasks)"),
                 htable("admit_setA", "Y_admit, Set A only (constructed conditions; descriptive)"), htable("H4_compile_pooled", "H4: Y_compile (p_compiles), pooled"),
                 perm("H5", "H5 shuffled-label control (permute Y within set, 2,000 permutations)"), h6(), h7(), cond(), s1(), htable("S2_clean_subset", "S2: Y_admit on the lexically clean subset"), s2h2(), s3(),
                 perm("S4_within_task_perm", "S4 within-task permutation control"), e47()]))
