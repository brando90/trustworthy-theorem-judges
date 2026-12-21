#!/usr/bin/env python3
"""Exp 63 Round-1 Cue Gate (58 scorers, fail-closed) + Proper-Score & Exact-Stats Analyzer.
Mandatory metrics order:
  1. RPS (binary Brier score) and clipped CE (eps=1e-6) FIRST
  2. 10-bin ECE (descriptive only, explicitly labeled)
  3. Strict 4-edge crossed-win (exact Clopper-Pearson 95% CI, null=1/6) + tie-credited 4-edge crossed-win (bootstrap 95% CI, null=0.50)
  4. AUROC, Spearman rho, Pearson r
  5. Paired M1L - M0L deltas, per-tier (T1_chain, T2_quad, T3_state) breakdown, and Holm-adjusted pairwise model contrasts.
"""
from __future__ import annotations
import argparse, hashlib, json, re, sys
from pathlib import Path
import numpy as np
from scipy.stats import beta as beta_dist, spearmanr, pearsonr
from sklearn.ensemble import RandomForestClassifier
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression

E = Path(__file__).resolve().parents[1]
B, SEED, CAP, EPS = 10000, 20261221, 0.65, 1e-6
TIERS = ("T1_chain", "T2_quad", "T3_state")
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∃|∧|∨|≠|==|[^\sA-Za-z_0-9]")
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> list[float]:
    lo = 0.0 if k == 0 else float(beta_dist.ppf(alpha / 2, k, n - k + 1))
    hi = 1.0 if k == n else float(beta_dist.ppf(1 - alpha / 2, k + 1, n - k))
    return [lo, hi]


def first_two_differing_constants(P: str, S: str) -> float:
    np_nums = [int(x) for x in NUM.findall(P)]
    ns_nums = [int(x) for x in NUM.findall(S)]
    p_pair = next(((np_nums[i] < np_nums[i + 1]) for i in range(len(np_nums) - 1) if np_nums[i] != np_nums[i + 1]), None)
    s_pair = next(((ns_nums[i] < ns_nums[i + 1]) for i in range(len(ns_nums) - 1) if ns_nums[i] != ns_nums[i + 1]), None)
    if p_pair is None or s_pair is None:
        return 0.0
    return 1.0 if (p_pair == s_pair) else 0.0


def op_order_align(P: str, S: str) -> float:
    p_tight_first = None
    if "Nat × Int" in P:
        p_tight_first = True
    elif "Int × Nat" in P:
        p_tight_first = False
    else:
        fm = re.findall(r"Fin\s+(\d+)", P)
        if len(fm) >= 2 and int(fm[0]) != int(fm[1]):
            p_tight_first = (int(fm[0]) < int(fm[1]))
    parts = S.split("∧")
    s_weak_first = None
    if len(parts) >= 2:
        has_w0 = any(op in parts[0] for op in ("≤", "^", "%", "/"))
        has_w1 = any(op in parts[1] for op in ("≤", "^", "%", "/"))
        if has_w0 != has_w1:
            s_weak_first = has_w0
    if p_tight_first is None or s_weak_first is None:
        return 0.0
    return 1.0 if (p_tight_first == s_weak_first) else 0.0


def feats(it: dict) -> dict[str, float]:
    P, S = it["program_text"], it["spec_text"]
    tp, ts = TOK.findall(P), TOK.findall(S)
    sp_set, ss_set = set(tp), set(ts)
    np_nums = [int(x) for x in NUM.findall(P)]
    ns_nums = [int(x) for x in NUM.findall(S)]
    cp, cs = set(P), set(S)
    s_forall_first = 1.0 if (S.find("∀") < S.find("∃")) else 0.0
    return dict(
        tok_jaccard=len(sp_set & ss_set) / max(1, len(sp_set | ss_set)),
        char_jaccard=len(cp & cs) / max(1, len(cp | cs)),
        prog_len=float(len(P)), spec_len=float(len(S)),
        prog_tok_len=float(len(tp)), spec_tok_len=float(len(ts)),
        lit_overlap=float(len(set(np_nums) & set(ns_nums))),
        lit_sum_p=float(sum(np_nums)), lit_sum_s=float(sum(ns_nums)),
        lean_arrow_s=float(ts.count("→")), lean_forall_s=float(ts.count("∀")),
        lean_mod_p=float(tp.count("%")), lean_mod_s=float(ts.count("%")),
        lean_zero_p=float(np_nums.count(0)), lean_zero_s=float(ns_nums.count(0)),
        lean_le_p=float(tp.count("≤") + tp.count("<=") + tp.count("<")),
        lean_le_s=float(ts.count("≤") + ts.count("<=") + ts.count("<")),
        num_order_align=float(
            (1.0 if (len(np_nums) >= 2 and np_nums[-2] < np_nums[-1]) else 0.0)
            == (1.0 if (len(ns_nums) >= 2 and ns_nums[0] < ns_nums[-1]) else 0.0)
        ),
        first_two_differing_constants=first_two_differing_constants(P, S),
        op_order_align=op_order_align(P, S),
        # New Exp 63 probes (Plan QA fixes):
        spec_const_in_prog=float(sum(1 for x in ns_nums if x in set(np_nums))),
        let_depth=float(tp.count("let")),
        conjunct_order_align=s_forall_first,
    )


def tasks_of(items: list[dict]):
    T = sorted(set(i["task"] for i in items))
    return T, {t: [i for i in items if i["task"] == t] for t in T}


def crossed(cells: list[dict], s: dict[str, float]) -> tuple[float, float, float, int]:
    c = {(i["program"], i["spec"]): s.get(i["id"], np.nan) for i in cells}
    def w(pos, neg):
        x, y = c.get(pos, np.nan), c.get(neg, np.nan)
        if x is None or y is None or np.isnan(x) or np.isnan(y):
            return np.nan
        return 1.0 if x > y else 0.5 if x == y else 0.0
    edges = [
        w(("A", "S_A"), ("A", "S_B")), w(("B", "S_B"), ("B", "S_A")),
        w(("A", "S_A"), ("B", "S_A")), w(("B", "S_B"), ("A", "S_B")),
    ]
    if any(np.isnan(edges)):
        return (np.nan, np.nan, np.nan, 0)
    tie_cw = float(np.mean(edges))
    strict = 1 if all(e == 1.0 for e in edges) else 0
    return (tie_cw, float(np.mean(edges[:2])), float(np.mean(edges[2:])), strict)


def cmat(n: int, seed: int = SEED) -> np.ndarray:
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, n, size=(B, n))
    C = np.zeros((B, n), dtype=float)
    for b in range(B):
        np.add.at(C[b], idx[b], 1.0 / n)
    return C


def boot_mean(vals: list[float], C: np.ndarray) -> list[float]:
    v = np.asarray(vals, dtype=float)
    pt = float(np.mean(v))
    bs = C @ v
    lo, hi = np.percentile(bs, [2.5, 97.5])
    return [pt, float(lo), float(hi)]


def loto_predict(items: list[dict], T: list[str], kind: str) -> dict[str, float]:
    y = np.array([i["y"] for i in items], dtype=int)
    t_arr = np.array([i["task"] for i in items])
    texts = [i["program_text"] + "\n###SPEC###\n" + i["spec_text"] for i in items]
    p = np.full(len(items), 0.5, dtype=float)
    F_all = None
    if kind.startswith("struct_loto") or kind == "len_loto":
        fdicts = [feats(i) for i in items]
        keys = ["prog_len", "spec_len", "prog_tok_len", "spec_tok_len"] if kind == "len_loto" else sorted(fdicts[0].keys())
        F_all = np.array([[d[k] for k in keys] for d in fdicts], dtype=float)
    for t in T:
        tr = t_arr != t
        if kind == "tok_tfidf_loto":
            vec = TfidfVectorizer(token_pattern=TOK.pattern, ngram_range=(1, 2))
            Xtr, Xte = vec.fit_transform([texts[k] for k in range(len(items)) if tr[k]]), vec.transform([texts[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(max_iter=5000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        elif kind == "tok_tfidf_3gram_loto":
            vec = TfidfVectorizer(token_pattern=TOK.pattern, ngram_range=(1, 3))
            Xtr, Xte = vec.fit_transform([texts[k] for k in range(len(items)) if tr[k]]), vec.transform([texts[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(max_iter=5000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        elif kind == "char_ngram_loto":
            vec = TfidfVectorizer(analyzer="char_wb", ngram_range=(3, 5), max_features=2000)
            Xtr, Xte = vec.fit_transform([texts[k] for k in range(len(items)) if tr[k]]), vec.transform([texts[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(max_iter=5000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        elif kind == "struct_loto_rf":
            m = RandomForestClassifier(n_estimators=100, random_state=SEED, max_depth=4).fit(F_all[tr], y[tr])
            p[~tr] = m.predict_proba(F_all[~tr])[:, 1]
        else:
            mu, sd = F_all[tr].mean(0), F_all[tr].std(0) + 1e-9
            m = LogisticRegression(max_iter=5000).fit((F_all[tr] - mu) / sd, y[tr])
            p[~tr] = m.predict_proba((F_all[~tr] - mu) / sd)[:, 1]
    return {i["id"]: float(p[k]) for k, i in enumerate(items)}


def run_gate(items: list[dict]):
    assert len(items) == 144
    T, byt = tasks_of(items)
    assert len(T) == 36
    C = cmat(len(T))
    F = {i["id"]: feats(i) for i in items}
    scorers = {}
    for n in sorted(next(iter(F.values())).keys()):
        for sign in (1, -1):
            scorers[f'{n}{"+" if sign > 0 else "-"}'] = {k: sign * v[n] for k, v in F.items()}
    learned_kinds = ("tok_tfidf_loto", "tok_tfidf_3gram_loto", "char_ngram_loto", "len_loto", "struct_loto_logit", "struct_loto_rf")
    for k in learned_kinds:
        pred = loto_predict(items, T, k)
        scorers[k] = pred
        scorers[f"{k}_inv"] = {id_: -val for id_, val in pred.items()}

    assert len(scorers) == 58, f"Expected 58 scorers, got {len(scorers)}"
    rows = {n: boot_mean([crossed(byt[t], s)[0] for t in T], C) for n, s in scorers.items()}
    if any(not all(np.isfinite(v)) for v in rows.values()):
        raise RuntimeError("Non-finite gate scorer CI detected (fail-closed)!")
    failing = sorted(n for n, v in rows.items() if v[2] > CAP)
    worst_name = max(rows, key=lambda n: rows[n][2])

    by_tier = {}
    for fam in TIERS:
        Tf = [t for t in T if byt[t][0]["family"] == fam]
        Cf = cmat(len(Tf))
        frows = {n: boot_mean([crossed(byt[t], s)[0] for t in Tf], Cf) for n, s in scorers.items()}
        fw = max(frows, key=lambda n: frows[n][2])
        by_tier[fam] = dict(
            n_tasks=len(Tf), worst_scorer=fw, worst_ci=frows[fw],
            failing=[n for n, v in frows.items() if v[2] > CAP]
        )

    gate_pass = bool((not failing) and all(not by_tier[f]["failing"] for f in TIERS))
    out = dict(
        round=1, n_tasks=len(T), n_items=len(items), n_scorers=len(scorers), cap=CAP,
        bank_sha256=hashlib.sha256((E / "results/bank63_frozen.json").read_bytes()).hexdigest(),
        gate_pass=gate_pass,
        worst_scorer=worst_name, worst_ci=rows[worst_name], failing=failing,
        first_two_differing_constants={"+": rows["first_two_differing_constants+"], "-": rows["first_two_differing_constants-"]},
        num_order_align={"+": rows["num_order_align+"], "-": rows["num_order_align-"]},
        by_tier=by_tier,
        scorers=rows,
    )
    (E / "results/gate63_round1.json").write_text(json.dumps(out, indent=2))
    print(f"ROUND-1 CUE GATE: {'PASS' if gate_pass else 'FAIL'} | n_scorers={len(scorers)} | worst={worst_name} {rows[worst_name]} | failing={failing}")
    for fam in TIERS:
        print(f"  {fam}: worst={by_tier[fam]['worst_scorer']} {by_tier[fam]['worst_ci']} failing={by_tier[fam]['failing']}")
    if not gate_pass:
        sys.exit(2)


def ece10(y: np.ndarray, p: np.ndarray) -> float:
    bins = np.linspace(0.0, 1.0, 11)
    tot = 0.0
    for i in range(10):
        lo, hi = bins[i], bins[i + 1]
        m = (p >= lo) & (p <= hi if i == 9 else p < hi)
        if np.any(m):
            tot += float(np.mean(m)) * abs(float(np.mean(p[m])) - float(np.mean(y[m])))
    return tot


def auroc(y: np.ndarray, p: np.ndarray) -> float:
    pos, neg = p[y == 1], p[y == 0]
    if len(pos) == 0 or len(neg) == 0:
        return float("nan")
    diffs = pos[:, None] - neg[None, :]
    return float(np.mean((diffs > 0) + 0.5 * (diffs == 0)))


def score_arm(items: list[dict], preds: dict[str, float]) -> dict:
    T, byt = tasks_of(items)
    C = cmat(len(T))
    y = np.array([i["y"] for i in items], dtype=float)
    p = np.array([preds[i["id"]] for i in items], dtype=float)
    pc = np.clip(p, EPS, 1.0 - EPS)

    # Task-level arrays for task-clustered bootstrap
    t_rps, t_ce, t_tie_cw, t_strict = [], [], [], []
    for t in T:
        cs = byt[t]
        yt = np.array([c["y"] for c in cs], dtype=float)
        pt = np.array([preds[c["id"]] for c in cs], dtype=float)
        ptc = np.clip(pt, EPS, 1.0 - EPS)
        t_rps.append(float(np.mean((pt - yt) ** 2)))
        t_ce.append(float(np.mean(-(yt * np.log(ptc) + (1.0 - yt) * np.log(1.0 - ptc)))))
        tcw, _, _, st = crossed(cs, preds)
        t_tie_cw.append(tcw)
        t_strict.append(st)

    k_strict = int(sum(t_strict))
    rho = float(spearmanr(y, p).statistic) if np.std(p) > 0 else 0.0
    r_p = float(pearsonr(y, p).statistic) if np.std(p) > 0 else 0.0
    tail_mask = (y == 0) & (p > 0.95)
    ce_vec = -(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc))
    tail_ce_share = float(np.sum(ce_vec[tail_mask]) / max(1e-12, np.sum(ce_vec)))

    by_tier = {}
    for fam in TIERS:
        f_items = [i for i in items if i["family"] == fam]
        Tf, bytf = tasks_of(f_items)
        Cf = cmat(len(Tf))
        yf = np.array([i["y"] for i in f_items], dtype=float)
        pf = np.array([preds[i["id"]] for i in f_items], dtype=float)
        pfc = np.clip(pf, EPS, 1.0 - EPS)
        trps, tce, tcw_l, tst_l = [], [], [], []
        for t in Tf:
            cs = bytf[t]
            yt = np.array([c["y"] for c in cs], dtype=float)
            pt = np.array([preds[c["id"]] for c in cs], dtype=float)
            ptc = np.clip(pt, EPS, 1.0 - EPS)
            trps.append(float(np.mean((pt - yt) ** 2)))
            tce.append(float(np.mean(-(yt * np.log(ptc) + (1.0 - yt) * np.log(1.0 - ptc)))))
            tcw, _, _, st = crossed(cs, preds)
            tcw_l.append(tcw)
            tst_l.append(st)
        kf = int(sum(tst_l))
        by_tier[fam] = dict(
            n_tasks=len(Tf),
            rps=boot_mean(trps, Cf),
            ce_clipped=boot_mean(tce, Cf),
            ece_10bin=ece10(yf, pf),
            strict_cw_k=kf,
            strict_cw=kf / len(Tf),
            strict_cw_cp95=clopper_pearson(kf, len(Tf)),
            tie_cw=boot_mean(tcw_l, Cf),
            auroc=auroc(yf, pf),
            spearman=float(spearmanr(yf, pf).statistic) if np.std(pf) > 0 else 0.0,
            pearson=float(pearsonr(yf, pf).statistic) if np.std(pf) > 0 else 0.0,
        )

    return dict(
        n_tasks=len(T), n_items=len(items),
        rps=boot_mean(t_rps, C),
        ce_clipped=boot_mean(t_ce, C),
        ece_10bin=ece10(y, p),
        strict_cw_k=k_strict,
        strict_cw=k_strict / len(T),
        strict_cw_cp95=clopper_pearson(k_strict, len(T)),
        tie_cw=boot_mean(t_tie_cw, C),
        auroc=auroc(y, p),
        spearman=rho,
        pearson=r_p,
        tail_overconf_count=int(np.sum(tail_mask)),
        tail_overconf_ce_share=tail_ce_share,
        task_rps=t_rps,
        task_ce=t_ce,
        task_strict=t_strict,
        task_tie_cw=t_tie_cw,
        by_tier=by_tier,
    )


def analyze_all(models: list[str]):
    m1l_items = json.loads((E / "results/bank63_frozen.json").read_text())
    m0l_items = json.loads((E / "results/bank63_m0l.json").read_text())
    T, _ = tasks_of(m1l_items)
    C = cmat(len(T))
    summary = {"n_tasks": len(T), "n_items": len(m1l_items), "eps": EPS, "models": {}, "pairwise_m1l": {}, "pairwise_m0l": {}}
    for m in models:
        p1 = {r["id"]: float(r["p"]) for line in (E / f"results/preds63_m1l_{m}.jsonl").read_text().splitlines() if line.strip() for r in [json.loads(line)]}
        p0 = {r["id"]: float(r["p"]) for line in (E / f"results/preds63_m0l_{m}.jsonl").read_text().splitlines() if line.strip() for r in [json.loads(line)]}
        assert len(p1) == 144 and len(p0) == 144, f"{m}: expected 144/144, got {len(p1)}/{len(p0)}"
        s1 = score_arm(m1l_items, p1)
        s0 = score_arm(m0l_items, p0)
        d_rps = boot_mean([a - b for a, b in zip(s1["task_rps"], s0["task_rps"])], C)
        d_ce = boot_mean([a - b for a, b in zip(s1["task_ce"], s0["task_ce"])], C)
        d_cw = boot_mean([a - b for a, b in zip(s1["task_tie_cw"], s0["task_tie_cw"])], C)
        summary["models"][m] = dict(
            m1l=s1, m0l=s0,
            paired_m1l_minus_m0l=dict(delta_rps=d_rps, delta_ce=d_ce, delta_tie_cw=d_cw),
        )
    # Pairwise model contrasts (task-clustered bootstrap)
    for arm_key, out_key in (("m1l", "pairwise_m1l"), ("m0l", "pairwise_m0l")):
        for i in range(len(models)):
            for j in range(i + 1, len(models)):
                ma, mb = models[i], models[j]
                sa, sb = summary["models"][ma][arm_key], summary["models"][mb][arm_key]
                drps = boot_mean([a - b for a, b in zip(sa["task_rps"], sb["task_rps"])], C)
                dce = boot_mean([a - b for a, b in zip(sa["task_ce"], sb["task_ce"])], C)
                dstrict = boot_mean([a - b for a, b in zip(sa["task_strict"], sb["task_strict"])], C)
                # Two-sided bootstrap p-value for delta_ce
                bs_ce = C @ np.asarray([a - b for a, b in zip(sa["task_ce"], sb["task_ce"])])
                p_ce = float(2.0 * min(np.mean(bs_ce <= 0), np.mean(bs_ce >= 0)))
                ratio = max(sa["ce_clipped"][0], sb["ce_clipped"][0]) / max(1e-12, min(sa["ce_clipped"][0], sb["ce_clipped"][0]))
                summary[out_key][f"{ma}__vs__{mb}"] = dict(
                    delta_rps=drps, delta_ce=dce, delta_strict_cw=dstrict,
                    p_boot_ce=p_ce, ce_ratio=ratio,
                )
    (E / "results/summary63.json").write_text(json.dumps(summary, indent=2))
    print("Wrote results/summary63.json cleanly.")
    for m in models:
        s1 = summary["models"][m]["m1l"]
        s0 = summary["models"][m]["m0l"]
        print(
            f"[{m}] M1L: RPS={s1['rps'][0]:.4f} CE={s1['ce_clipped'][0]:.4f} ECE10={s1['ece_10bin']:.4f} "
            f"strict={s1['strict_cw_k']}/36 ({s1['strict_cw']:.3f}) rho={s1['spearman']:.3f} | "
            f"M0L: RPS={s0['rps'][0]:.4f} CE={s0['ce_clipped'][0]:.4f} strict={s0['strict_cw_k']}/36"
        )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gate", action="store_true")
    ap.add_argument("--score", action="store_true")
    ap.add_argument("--models", nargs="+", default=["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"])
    a = ap.parse_args()
    if a.gate:
        items = json.loads((E / "results/bank63_frozen.json").read_text())
        run_gate(items)
    if a.score:
        analyze_all(a.models)


if __name__ == "__main__":
    main()
