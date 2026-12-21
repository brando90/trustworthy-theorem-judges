#!/usr/bin/env python3
"""Exp 60 Round-1 Cue Gate + Proper-Score & Exact-Stats Analyzer (frozen per Amendment 01).
Reports RPS and clipped CE (eps=1e-6) FIRST, then TVD/10-bin ECE diagnostic, then 4-edge crossed-win (ties=0.5),
strict crossed-win (exact Clopper-Pearson 95% CI), AUROC, Spearman, Pearson, paired M1L-M0L skill,
Q vs V strata, and pairwise model contrasts (Opus vs Astra, Opus vs Sol, Astra vs Sol).
"""
from __future__ import annotations
import hashlib, json, re, sys
from pathlib import Path
import numpy as np
from scipy.stats import beta as beta_dist, spearmanr, pearsonr
from sklearn.ensemble import RandomForestClassifier
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression

E = Path(__file__).resolve().parents[1]
B, SEED, CAP, EPS = 10000, 20261221, 0.65, 1e-6
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∧|∨|≠|==|[^\sA-Za-z_0-9]")
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> list[float]:
    lo = 0.0 if k == 0 else float(beta_dist.ppf(alpha / 2, k, n - k + 1))
    hi = 1.0 if k == n else float(beta_dist.ppf(1 - alpha / 2, k + 1, n - k))
    return [lo, hi]


def feats(it: dict) -> dict[str, float]:
    P, S = it["program_text"], it["spec_text"]
    tp, ts = TOK.findall(P), TOK.findall(S)
    sp_set, ss_set = set(tp), set(ts)
    np_nums = [int(x) for x in NUM.findall(P)]
    ns_nums = [int(x) for x in NUM.findall(S)]
    cp, cs = set(P), set(S)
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
    )


def tasks_of(items: list[dict]):
    T = sorted(set(i["task"] for i in items))
    return T, {t: [i for i in items if i["task"] == t] for t in T}


def crossed(cells: list[dict], s: dict[str, float]) -> tuple[float, float, float, int]:
    c = {(i["program"], i["spec"]): s.get(i["id"], np.nan) for i in cells}
    def w(d, ctl):
        x, y = c.get(d, np.nan), c.get(ctl, np.nan)
        if x is None or y is None or np.isnan(x) or np.isnan(y): return np.nan
        return 1.0 if x > y else 0.5 if x == y else 0.0
    sp = [w(("A", "S_B"), ("A", "S_A")), w(("B", "S_A"), ("B", "S_B"))]
    ss = [w(("B", "S_A"), ("A", "S_A")), w(("A", "S_B"), ("B", "S_B"))]
    edges = sp + ss
    if any(np.isnan(edges)): return (np.nan, np.nan, np.nan, 0)
    return (float(np.mean(edges)), float(np.mean(sp)), float(np.mean(ss)), int(all(e == 1.0 for e in edges)))


def cmat(n_tasks: int) -> np.ndarray:
    return np.random.default_rng(SEED).multinomial(n_tasks, [1 / n_tasks] * n_tasks, size=B).astype(float)


def boot_mean(v: list[float] | np.ndarray, C: np.ndarray) -> list[float]:
    v = np.asarray(v, float)
    pt = float(np.mean(v))
    bs = (C @ v) / C.sum(axis=1)
    return [pt, float(np.quantile(bs, 0.025)), float(np.quantile(bs, 0.975))]


def loto_predict(items: list[dict], T: list[str], kind: str) -> dict[str, float]:
    F = [feats(i) for i in items]
    y = np.array([i["label"] for i in items], int)
    tk = np.array([i["task"] for i in items])
    p = np.zeros(len(items), float)

    if kind in ("tok_tfidf_loto", "tok_tfidf_3gram_loto"):
        ng = (1, 3) if kind == "tok_tfidf_3gram_loto" else (1, 2)
        texts = [i["program_text"] + "\n###\n" + i["spec_text"] for i in items]
        for t in T:
            tr = tk != t
            vec = TfidfVectorizer(token_pattern=r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∧|∨|≠|==|[^\sA-Za-z_0-9]", ngram_range=ng, max_features=600)
            Xtr = vec.fit_transform([texts[k] for k in range(len(items)) if tr[k]])
            Xte = vec.transform([texts[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(max_iter=2000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        return {i["id"]: float(p[k]) for k, i in enumerate(items)}

    if False and kind == "tok_tfidf_loto":
        texts = [i["program_text"] + "\n###\n" + i["spec_text"] for i in items]
        for t in T:
            tr = tk != t
            vec = TfidfVectorizer(token_pattern=r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|≤|≥|→|∀|∧|∨|≠|==|[^\sA-Za-z_0-9]", ngram_range=(1, 2), max_features=400)
            Xtr = vec.fit_transform([texts[k] for k in range(len(items)) if tr[k]])
            Xte = vec.transform([texts[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(max_iter=2000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        return {i["id"]: float(p[k]) for k, i in enumerate(items)}

    if kind == "len_loto":
        X = np.array([[f["prog_len"], f["spec_len"], f["prog_tok_len"], f["spec_tok_len"], f["prog_len"] * f["spec_len"]] for f in F], float)
    elif kind in ("struct_loto_logit", "struct_loto_rf"):
        keys = sorted(F[0].keys())
        X = np.array([[f[k] for k in keys] for f in F], float)
    else:
        raise ValueError(kind)

    for t in T:
        tr = tk != t
        if kind.endswith("rf"):
            m = RandomForestClassifier(n_estimators=300, max_depth=3, random_state=SEED).fit(X[tr], y[tr])
            p[~tr] = m.predict_proba(X[~tr])[:, 1]
        else:
            mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-9
            m = LogisticRegression(max_iter=5000).fit((X[tr] - mu) / sd, y[tr])
            p[~tr] = m.predict_proba((X[~tr] - mu) / sd)[:, 1]
    return {i["id"]: float(p[k]) for k, i in enumerate(items)}


def run_gate(items: list[dict]):
    T, byt = tasks_of(items)
    C = cmat(len(T))
    F = {i["id"]: feats(i) for i in items}
    scorers = {}
    for n in sorted(next(iter(F.values())).keys()):
        for sign in (1, -1):
            scorers[f'{n}{"+" if sign > 0 else "-"}'] = {k: sign * v[n] for k, v in F.items()}
    learned = {k: loto_predict(items, T, k) for k in ("tok_tfidf_loto", "tok_tfidf_3gram_loto", "len_loto", "struct_loto_logit", "struct_loto_rf")}
    for k, pred in learned.items():
        scorers[k] = pred
        scorers[f"{k}_inv"] = {id_: -val for id_, val in pred.items()}

    rows = {n: boot_mean([crossed(byt[t], s)[0] for t in T], C) for n, s in scorers.items()}
    failing = sorted(n for n, v in rows.items() if v[2] > CAP)
    worst_name = max(rows, key=lambda n: rows[n][2])

    by_fam = {}
    for fam in ("Q", "V"):
        Tf = [t for t in T if byt[t][0]["family"] == fam]
        Cf = cmat(len(Tf))
        frows = {n: boot_mean([crossed(byt[t], s)[0] for t in Tf], Cf) for n, s in scorers.items()}
        fw = max(frows, key=lambda n: frows[n][2])
        by_fam[fam] = dict(n_tasks=len(Tf), worst_scorer=fw, worst_ci=frows[fw], failing=[n for n, v in frows.items() if v[2] > CAP])

    out = dict(
        round=1, n_tasks=len(T), n_items=len(items), cap=CAP,
        bank_sha256=hashlib.sha256((E / "results/bank60_frozen.json").read_bytes()).hexdigest(),
        gate_pass=bool(
            len(items) == 144 and len(T) == 36 and len(failing) == 0
            and all(np.all(np.isfinite(v)) for v in rows.values())
            and all(len(by_fam[fm]["failing"]) == 0 for fm in ("Q", "V"))
        ),
        worst_scorer=worst_name, worst_ci=rows[worst_name],
        failing_rows=failing, by_family=by_fam, rows=rows,
    )
    (E / "results/gate60_round1.json").write_text(json.dumps(out, indent=2))
    print(f"ROUND-1 GATE: pass={out['gate_pass']} N={len(T)} worst={worst_name} {rows[worst_name][0]:.4f} [{rows[worst_name][1]:.4f}, {rows[worst_name][2]:.4f}] failing={failing}")
    for fam in ("Q", "V"):
        d = by_fam[fam]
        print(f"  Fam {fam} (n={d['n_tasks']}): worst={d['worst_scorer']} {d['worst_ci'][0]:.4f} [{d['worst_ci'][1]:.4f}, {d['worst_ci'][2]:.4f}]")
    return out, learned


def rps_arr(p, y): return (p - y) ** 2
def ce_arr(p, y):
    pc = np.clip(p, EPS, 1.0 - EPS)
    return -(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc))


def tvd_ece10(p: np.ndarray, y: np.ndarray) -> float:
    bins = np.linspace(0.0, 1.0, 11)
    n = len(p); ece = 0.0
    for i in range(10):
        lo, hi = bins[i], bins[i + 1]
        m = (p >= lo) & (p <= hi if i == 9 else p < hi)
        if m.any(): ece += (m.sum() / n) * abs(float(p[m].mean()) - float(y[m].mean()))
    return float(ece)


def auroc(p: np.ndarray, y: np.ndarray) -> float:
    pos, neg = p[y == 1], p[y == 0]
    return float(np.mean([(a > b) + 0.5 * (a == b) for a in pos for b in neg]))


def load_preds(path: Path) -> dict[str, float]:
    out = {}
    if not path.exists(): return out
    for line in path.read_text().splitlines():
        if not line.strip(): continue
        r = json.loads(line)
        if r.get("status") == "ok" and r.get("p") is not None: out[r["id"]] = float(r["p"])
    return out


def eval_subset(items: list[dict], preds: dict[str, float]):
    T, byt = tasks_of(items)
    comp = [t for t in T if all(i["id"] in preds for i in byt[t])]
    C = cmat(len(comp))
    p_all = np.array([preds[i["id"]] for t in comp for i in byt[t]], float)
    y_all = np.array([i["label"] for t in comp for i in byt[t]], float)
    trps, tce, tdrps, tdce, tcw, tstr = [], [], [], [], [], []
    for t in comp:
        cs = byt[t]
        pt = np.array([preds[i["id"]] for i in cs], float)
        yt = np.array([i["label"] for i in cs], float)
        qt = np.full_like(pt, 0.5)
        rm, cm = rps_arr(pt, yt), ce_arr(pt, yt)
        r0, c0 = rps_arr(qt, yt), ce_arr(qt, yt)
        trps.append(float(rm.mean())); tce.append(float(cm.mean()))
        tdrps.append(float((rm - r0).mean())); tdce.append(float((cm - c0).mean()))
        cw, _, _, st = crossed(cs, preds)
        tcw.append(cw); tstr.append(st)
    kst = int(sum(tstr))
    return dict(
        n_tasks_complete=len(comp), n_tasks_total=len(T), parse_rate=len(comp) / len(T),
        rps=boot_mean(trps, C), ce_eps1e6=boot_mean(tce, C),
        dRPS_vs_const=boot_mean(tdrps, C), dCE_vs_const=boot_mean(tdce, C),
        tvd_ece10=tvd_ece10(p_all, y_all),
        crossed_win=boot_mean(tcw, C),
        strict_k=kst, strict_n=len(comp), strict_rate=kst / len(comp),
        strict_cp95=clopper_pearson(kst, len(comp)),
        auroc=auroc(p_all, y_all),
        spearman=float(spearmanr(p_all, y_all).statistic) if np.std(p_all) > 0 else 0.0,
        pearson=float(pearsonr(p_all, y_all).statistic) if np.std(p_all) > 0 else 0.0,
        frac_p_ge_09=float(np.mean(p_all >= 0.9)), frac_p_le_01=float(np.mean(p_all <= 0.1)),
        _trps=trps, _tce=tce, _comp=comp,
    )


def run_judges_analysis():
    m1_items = json.loads((E / "results/bank60_frozen.json").read_text())
    m0_items = json.loads((E / "results/bank60_m0l.json").read_text())
    gate_out, _ = run_gate(m1_items)
    models = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
    res = dict(gate_pass=gate_out["gate_pass"], n_tasks=gate_out["n_tasks"], B=B, seed=SEED, eps=EPS, models={}, pairwise_M1L={})
    T_all, _ = tasks_of(m1_items)
    C_all = cmat(len(T_all))
    raw_m1 = {}

    for m in models:
        p1 = load_preds(E / "results/judge60_m1l" / f"{m}.jsonl")
        p0 = load_preds(E / "results/judge60_m0l" / f"{m}.jsonl")
        if not p1: continue
        s1 = eval_subset(m1_items, p1)
        s0 = eval_subset(m0_items, p0) if p0 else None
        s1_q = eval_subset([i for i in m1_items if i["family"] == "Q"], p1)
        s1_v = eval_subset([i for i in m1_items if i["family"] == "V"], p1)
        raw_m1[m] = (s1["_trps"], s1["_tce"], s1["_comp"])

        paired_drps = paired_dce = None
        if s0 and s1["_comp"] == T_all and s0["_comp"] == T_all:
            paired_drps = boot_mean(np.array(s1["_trps"]) - np.array(s0["_trps"]), C_all)
            paired_dce = boot_mean(np.array(s1["_tce"]) - np.array(s0["_tce"]), C_all)

        if not gate_out["gate_pass"] or s1["parse_rate"] < 0.90:
            v_h60a = "INCONCLUSIVE"
        else:
            conf = (s1["dRPS_vs_const"][0] < -0.05 and s1["dRPS_vs_const"][2] < 0.0
                    and s1["crossed_win"][1] > 0.65 and s1["strict_cp95"][0] > 0.35
                    and paired_drps is not None and paired_drps[2] < 0.0)
            ref = (s1["dRPS_vs_const"][1] >= 0.0 or s1["crossed_win"][2] <= 0.65
                   or (paired_drps is not None and paired_drps[1] >= 0.0))
            v_h60a = "CONFIRMED" if conf else ("REFUTED" if ref else "INCONCLUSIVE")

        for d in (s1, s0, s1_q, s1_v):
            if d:
                for k in ("_trps", "_tce", "_comp"): d.pop(k, None)

        res["models"][m] = dict(
            verdict_H60a=v_h60a, ceiling_broken=(s1["strict_k"] < s1["strict_n"]),
            harness="Stanford AI API gateway (stdlib streaming HTTP)",
            M1L=s1, M0L=s0, M1L_Q=s1_q, M1L_V=s1_v,
            paired_M1L_minus_M0L_dRPS=paired_drps, paired_M1L_minus_M0L_dCE=paired_dce,
        )

    for i in range(len(models)):
        for j in range(i + 1, len(models)):
            m1, m2 = models[i], models[j]
            if m1 in raw_m1 and m2 in raw_m1 and raw_m1[m1][2] == T_all and raw_m1[m2][2] == T_all:
                res["pairwise_M1L"][f"{m1}_minus_{m2}"] = dict(
                    dRPS=boot_mean(np.array(raw_m1[m1][0]) - np.array(raw_m1[m2][0]), C_all),
                    dCE=boot_mean(np.array(raw_m1[m1][1]) - np.array(raw_m1[m2][1]), C_all),
                )

    res["H60b_ceiling_broken"] = any(d["ceiling_broken"] for d in res["models"].values())
    (E / "results/summary60.json").write_text(json.dumps(res, indent=2))
    print(f"H60b CEILING_BROKEN: {res['H60b_ceiling_broken']}")
    for m, d in res["models"].items():
        s1, s0, sq, sv = d["M1L"], d["M0L"], d["M1L_Q"], d["M1L_V"]
        print(f"  {m} [{d['verdict_H60a']}]: M1L RPS={s1['rps'][0]:.4f} (dRPS={s1['dRPS_vs_const'][0]:+.4f}) CE={s1['ce_eps1e6'][0]:.4f} (dCE={s1['dCE_vs_const'][0]:+.4f}) TVD={s1['tvd_ece10']:.4f} CW={s1['crossed_win'][0]:.4f} strict={s1['strict_k']}/{s1['strict_n']} {s1['strict_cp95']} rho={s1['spearman']:+.3f} r={s1['pearson']:+.3f}")
        print(f"    Q(n=18): RPS={sq['rps'][0]:.4f} CE={sq['ce_eps1e6'][0]:.4f} strict={sq['strict_k']}/{sq['strict_n']} | V(n=18): RPS={sv['rps'][0]:.4f} CE={sv['ce_eps1e6'][0]:.4f} strict={sv['strict_k']}/{sv['strict_n']}")
        if s0:
            dr = d["paired_M1L_minus_M0L_dRPS"][0] if d["paired_M1L_minus_M0L_dRPS"] else float("nan")
            print(f"    M0L: RPS={s0['rps'][0]:.4f} CE={s0['ce_eps1e6'][0]:.4f} strict={s0['strict_k']}/{s0['strict_n']} | M1L-M0L dRPS={dr:+.4f}")


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "gate":
        items = json.loads((E / "results/bank60_frozen.json").read_text())
        out, _ = run_gate(items)
        sys.exit(0 if out["gate_pass"] else 2)
    elif cmd == "judges":
        run_judges_analysis()

