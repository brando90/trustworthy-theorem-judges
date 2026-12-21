#!/usr/bin/env python3
"""Exp 58 Round-1 Cue Gate + Proper-Score & Exact-Stats Analyzer (frozen per Amendment 01).
Reports RPS and clipped CE (eps=1e-6) FIRST, then TVD/10-bin ECE diagnostic, then crossed-win (ties=0.5),
strict crossed-win (exact Clopper-Pearson 95% CI), AUROC, Spearman, Pearson, and paired M1L-M0L skill.
"""
from __future__ import annotations
import hashlib, json, math, re, sys
from pathlib import Path
import numpy as np
from scipy.stats import beta as beta_dist, spearmanr, pearsonr
from sklearn.ensemble import RandomForestClassifier
from sklearn.feature_extraction.text import TfidfVectorizer
from sklearn.linear_model import LogisticRegression

E = Path(__file__).resolve().parents[1]
B, SEED, CAP, EPS = 10000, 20261220, 0.65, 1e-6
TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|\"(?:\\.|[^\"\\])*\"|'.'|<=|>=|==|&&|\|\||[^\sA-Za-z_0-9]")
NUM = re.compile(r"(?<![\w.])\d+(?![\w.])")
OPS = ["<", "<=", ">", ">=", "+", "-", "*", "/", "%", "min", "max", "foldl", "foldr", "take", "drop", "&&", "||", "if"]


def clopper_pearson(k: int, n: int, alpha: float = 0.05) -> list[float]:
    lo = 0.0 if k == 0 else float(beta_dist.ppf(alpha / 2, k, n - k + 1))
    hi = 1.0 if k == n else float(beta_dist.ppf(1 - alpha / 2, k + 1, n - k))
    return [lo, hi]


def numval(v: str) -> float:
    try: return float(v.strip().strip("()"))
    except ValueError: return 0.0


def rhs_all(it: dict) -> list[str]:
    return re.findall(r"^theorem obligation_\d+ : .+ = (.+?) := by sorry$", it["spec_text"], re.M)


def feats(it: dict) -> dict[str, float]:
    P, S, v = it["program_text"], it["spec_text"], it["disc_val_spec"]
    pl = [int(x) for x in NUM.findall(P)]
    pln = set(pl) | {x + 1 for x in pl} | {max(0, x - 1) for x in pl}
    vn = numval(v)
    shared = [numval(x) for k, x in enumerate(rhs_all(it)) if k + 1 != it["disc_obligation"]]
    tp, ts = set(TOK.findall(P)), set(TOK.findall(S))
    toks_p = TOK.findall(P)
    pad = (pl + [0] * 6)[:6]
    f = dict(
        g3a=float(len({int(x) for x in NUM.findall(v)} & pln)),
        g3a_exact=float(len(set(TOK.findall(v)) & tp)),
        g3f=0.0,
        g3b=len(tp & ts) / max(1, len(tp | ts)),
        g3c=-min([abs(vn - k) for k in pl] or [0.0]),
        g3e=float(sum(pl)) * vn,
        val=vn, val_last=float(int(abs(vn)) % 10), val_par=float(int(abs(vn)) % 2),
        val_len=float(len(v)), resid=vn - (float(np.mean(shared)) if shared else 0.0),
        spec_len=float(len(S)), prog_len=float(len(P)), prog_tok_len=float(len(toks_p)),
        lit_sum=float(sum(pl)), slot_k=float(it["disc_obligation"]),
    )
    for k, x in enumerate(pad):
        f[f"pl{k}"] = float(x); f[f"pl{k}_x_val"] = float(x) * vn
        f[f"pl{k}_x_last"] = float(x % 10) * f["val_last"]
        f[f"pl{k}_eq_last"] = float(x % 10 == f["val_last"])
    for idx, op in enumerate(OPS):
        cnt = float(toks_p.count(op))
        f[f"op{idx}"] = cnt
        f[f"op{idx}_x_val"] = cnt * vn
        f[f"op{idx}_x_par"] = cnt * f["val_par"]
        f[f"op{idx}_x_last"] = cnt * f["val_last"]
        f[f"op{idx}_x_slot"] = cnt * f["slot_k"]
    return f


ALIGN = ["g3a", "g3a_exact", "g3f", "g3b", "g3c", "g3e"]
CTX = ["val", "spec_len", "prog_len", "lit_sum"]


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
    strict = int(all(e == 1.0 for e in edges))
    return (float(np.mean(edges)), float(np.mean(sp)), float(np.mean(ss)), strict)


def cmat(n_tasks: int) -> np.ndarray:
    return np.random.default_rng(SEED).multinomial(n_tasks, [1 / n_tasks] * n_tasks, size=B).astype(float)


def boot_mean(v: list[float] | np.ndarray, C: np.ndarray) -> list[float]:
    v = np.asarray(v, float)
    pt = float(np.mean(v))
    bs = (C @ v) / C.sum(axis=1)
    return [pt, float(np.quantile(bs, 0.025)), float(np.quantile(bs, 0.975))]


def loto_predict(items: list[dict], T: list[str], kind: str) -> dict[str, float]:
    """Leave-one-task-out learned adversary; ALL scaling/vectorization fitted strictly inside each training fold."""
    F = [feats(i) for i in items]
    y = np.array([i["label"] for i in items], int)
    tk = np.array([i["task"] for i in items])
    p = np.zeros(len(items), float)

    if kind == "tok_tfidf_loto":
        texts = [i["program_text"] + "\n###\n" + i["spec_text"] for i in items]
        for t in T:
            tr = tk != t
            vec = TfidfVectorizer(token_pattern=r"[A-Za-z_][A-Za-z_0-9']*|\d+|<=|>=|==|&&|\|\||[^\sA-Za-z_0-9]", ngram_range=(1, 2), max_features=500)
            Xtr = vec.fit_transform([texts[k] for k in range(len(items)) if tr[k]])
            Xte = vec.transform([texts[k] for k in range(len(items)) if not tr[k]])
            m = LogisticRegression(C=1.0, max_iter=2000).fit(Xtr, y[tr])
            p[~tr] = m.predict_proba(Xte)[:, 1]
        return {i["id"]: float(p[k]) for k, i in enumerate(items)}

    if kind == "g3d_logit":
        X = np.array([[f[k] for k in ALIGN + CTX] + [f[a] * f[b] for a in ALIGN for b in CTX] for f in F], float)
    elif kind == "g3h_forest":
        keys = sorted(k for k in F[0] if k.startswith("pl") or k in ("val", "val_last", "val_par", "val_len", "resid")) + ALIGN
        X = np.array([[f[k] for k in keys] for f in F], float)
    elif kind in ("op_x_out_logit", "op_x_out_rf"):
        keys = sorted(k for k in F[0] if k.startswith("op") or k in ("val", "val_par", "val_last", "slot_k", "prog_tok_len"))
        X = np.array([[f[k] for k in keys] for f in F], float)
    elif kind == "len_loto":
        X = np.array([[f["prog_len"], f["spec_len"], f["val_len"], f["prog_tok_len"], f["prog_len"] * f["spec_len"]] for f in F], float)
    else:
        raise ValueError(kind)

    for t in T:
        tr = tk != t
        if kind.endswith("rf") or kind.endswith("forest"):
            m = RandomForestClassifier(n_estimators=300, max_depth=3, random_state=SEED).fit(X[tr], y[tr])
            p[~tr] = m.predict_proba(X[~tr])[:, 1]
        else:
            mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-9
            m = LogisticRegression(C=1.0, max_iter=5000).fit((X[tr] - mu) / sd, y[tr])
            p[~tr] = m.predict_proba((X[~tr] - mu) / sd)[:, 1]
    return {i["id"]: float(p[k]) for k, i in enumerate(items)}


def run_gate(items: list[dict]):
    T, byt = tasks_of(items)
    C = cmat(len(T))
    F = {i["id"]: feats(i) for i in items}
    names = ALIGN + ["val", "val_last", "val_par", "val_len", "resid", "spec_len", "prog_len", "prog_tok_len", "lit_sum", "slot_k"]
    scorers = {}
    for n in names:
        for sign in (1, -1):
            scorers[f'{n}{"+" if sign > 0 else "-"}'] = {k: sign * v[n] for k, v in F.items()}
    learned_kinds = ["g3d_logit", "g3h_forest", "op_x_out_logit", "op_x_out_rf", "tok_tfidf_loto", "len_loto"]
    learned = {k: loto_predict(items, T, k) for k in learned_kinds}
    for k, pred in learned.items():
        scorers[k] = pred
        scorers[f"{k}_inv"] = {id_: -val for id_, val in pred.items()}

    rows = {n: boot_mean([crossed(byt[t], s)[0] for t in T], C) for n, s in scorers.items()}
    failing = sorted(n for n, v in rows.items() if v[2] > CAP)
    worst_name = max(rows, key=lambda n: rows[n][2])
    out = dict(
        round=1, n_tasks=len(T), n_items=len(items), cap=CAP,
        bank_sha256=hashlib.sha256((E / "results/bank58_frozen.json").read_bytes()).hexdigest(),
        G1_pass=len(T) >= 32, G2_G3_pass=(len(failing) == 0),
        gate_pass=bool(len(T) >= 32 and len(failing) == 0),
        worst_scorer=worst_name, worst_ci=rows[worst_name],
        failing_rows=failing, rows=rows,
    )
    (E / "results/gate58_round1.json").write_text(json.dumps(out, indent=2))
    print(f"ROUND-1 GATE: pass={out['gate_pass']} N={len(T)} worst={worst_name} {rows[worst_name][0]:.4f} [{rows[worst_name][1]:.4f}, {rows[worst_name][2]:.4f}] failing={failing}")
    return out, learned


def rps_arr(p, y): return (p - y) ** 2
def ce_arr(p, y):
    pc = np.clip(p, EPS, 1.0 - EPS)
    return -(y * np.log(pc) + (1.0 - y) * np.log(1.0 - pc))


def tvd_ece10(p: np.ndarray, y: np.ndarray) -> float:
    bins = np.linspace(0.0, 1.0, 11)
    n = len(p)
    ece = 0.0
    for i in range(10):
        lo, hi = bins[i], bins[i + 1]
        m = (p >= lo) & (p <= hi if i == 9 else p < hi)
        if m.any():
            ece += (m.sum() / n) * abs(float(p[m].mean()) - float(y[m].mean()))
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
        if r.get("status") == "ok" and r.get("p") is not None:
            out[r["id"]] = float(r["p"])
    return out


def eval_arm(items: list[dict], preds: dict[str, float], C: np.ndarray, T: list[str], byt: dict[str, list[dict]]):
    comp = [t for t in T if all(i["id"] in preds for i in byt[t])]
    parse_rate = len(comp) / len(T)
    p_all = np.array([preds[i["id"]] for t in comp for i in byt[t]], float)
    y_all = np.array([i["label"] for t in comp for i in byt[t]], float)
    q0 = np.full_like(p_all, 0.5)

    # Task-level means for task-cluster bootstrap
    task_rps, task_ce, task_drps, task_dce, task_cw, task_strict = [], [], [], [], [], []
    for t in comp:
        cs = byt[t]
        pt = np.array([preds[i["id"]] for i in cs], float)
        yt = np.array([i["label"] for i in cs], float)
        qt = np.full_like(pt, 0.5)
        r_m, c_m = rps_arr(pt, yt), ce_arr(pt, yt)
        r_0, c_0 = rps_arr(qt, yt), ce_arr(qt, yt)
        task_rps.append(float(r_m.mean()))
        task_ce.append(float(c_m.mean()))
        task_drps.append(float((r_m - r_0).mean()))
        task_dce.append(float((c_m - c_0).mean()))
        cw, _, _, st = crossed(cs, preds)
        task_cw.append(cw); task_strict.append(st)

    C_use = cmat(len(comp)) if len(comp) != len(T) else C
    sp_r = float(spearmanr(p_all, y_all).statistic) if np.std(p_all) > 0 else 0.0
    pe_r = float(pearsonr(p_all, y_all).statistic) if np.std(p_all) > 0 else 0.0
    k_st = int(sum(task_strict))
    return dict(
        n_tasks_complete=len(comp), n_tasks_total=len(T), parse_rate=parse_rate,
        rps=boot_mean(task_rps, C_use),
        ce_eps1e6=boot_mean(task_ce, C_use),
        dRPS_vs_const=boot_mean(task_drps, C_use),
        dCE_vs_const=boot_mean(task_dce, C_use),
        tvd_ece10=tvd_ece10(p_all, y_all),
        crossed_win=boot_mean(task_cw, C_use),
        strict_crossed_win_k=k_st, strict_crossed_win_n=len(comp),
        strict_crossed_win_rate=k_st / len(comp),
        strict_crossed_win_cp95=clopper_pearson(k_st, len(comp)),
        auroc=auroc(p_all, y_all),
        spearman=sp_r, pearson=pe_r,
        frac_p_ge_09=float(np.mean(p_all >= 0.9)),
        frac_p_le_01=float(np.mean(p_all <= 0.1)),
        task_rps=task_rps, task_ce=task_ce, task_cw=task_cw, comp_tasks=comp,
    )


def run_judges_analysis():
    m1_items = json.loads((E / "results/bank58_frozen.json").read_text())
    m0_items = json.loads((E / "results/bank58_m0l.json").read_text())
    gate_out, learned = run_gate(m1_items)
    T, byt1 = tasks_of(m1_items)
    _, byt0 = tasks_of(m0_items)
    C = cmat(len(T))
    models = ["claude-opus-5-5", "gpt-6-astra", "gpt-6.1-sol"]
    res = dict(gate_pass=gate_out["gate_pass"], n_tasks=len(T), n_cells=len(m1_items), B=B, seed=SEED, eps=EPS, models={})

    # Precompute cue task crossed wins for paired judge - cue comparisons
    cue_cw = {k: [crossed(byt1[t], learned[k])[0] for t in T] for k in ("g3d_logit", "g3h_forest", "op_x_out_logit", "op_x_out_rf")}

    for m in models:
        p1 = load_preds(E / "results/judge58_m1l" / f"{m}.jsonl")
        p0 = load_preds(E / "results/judge58_m0l" / f"{m}.jsonl")
        if not p1: continue
        s1 = eval_arm(m1_items, p1, C, T, byt1)
        s0 = eval_arm(m0_items, p0, C, T, byt0) if p0 else None

        paired_m1_m0_drps = None
        paired_m1_m0_dce = None
        if s0 and s1["comp_tasks"] == T and s0["comp_tasks"] == T:
            paired_m1_m0_drps = boot_mean(np.array(s1["task_rps"]) - np.array(s0["task_rps"]), C)
            paired_m1_m0_dce = boot_mean(np.array(s1["task_ce"]) - np.array(s0["task_ce"]), C)

        paired_vs_cues = {}
        if s1["comp_tasks"] == T:
            for ck, cvals in cue_cw.items():
                paired_vs_cues[f"cw_minus_{ck}"] = boot_mean(np.array(s1["task_cw"]) - np.array(cvals), C)

        # Verdict per Amendment 01
        if not gate_out["gate_pass"] or s1["parse_rate"] < 0.90:
            verdict = "INCONCLUSIVE"
        else:
            confirmed = (
                s1["dRPS_vs_const"][0] < -0.05 and s1["dRPS_vs_const"][2] < 0.0
                and s1["dCE_vs_const"][0] < -0.10 and s1["dCE_vs_const"][2] < 0.0
                and s1["crossed_win"][1] > 0.65
                and s1["strict_crossed_win_cp95"][0] > 0.50
                and paired_m1_m0_drps is not None and paired_m1_m0_drps[2] < 0.0
                and all(v[1] > 0.0 for v in paired_vs_cues.values())
            )
            refuted = (
                s1["dRPS_vs_const"][1] >= 0.0
                or s1["crossed_win"][2] <= 0.65
                or (paired_m1_m0_drps is not None and paired_m1_m0_drps[1] >= 0.0)
            )
            verdict = "CONFIRMED" if confirmed else ("REFUTED" if refuted else "INCONCLUSIVE")

        # Strip raw per-task arrays from summary json
        for d in (s1, s0):
            if d:
                for k in ("task_rps", "task_ce", "task_cw", "comp_tasks"): d.pop(k, None)
        res["models"][m] = dict(
            verdict=verdict, harness="Stanford AI API gateway (stdlib streaming HTTP)",
            M1L=s1, M0L=s0,
            paired_M1L_minus_M0L_dRPS=paired_m1_m0_drps,
            paired_M1L_minus_M0L_dCE=paired_m1_m0_dce,
            paired_M1L_minus_cues=paired_vs_cues,
        )

    vs = [v["verdict"] for v in res["models"].values()]
    res["overall_verdict"] = "CONFIRMED" if (vs.count("CONFIRMED") >= 2 and vs.count("REFUTED") == 0) else ("REFUTED" if vs.count("REFUTED") >= 2 else "INCONCLUSIVE")
    (E / "results/summary58.json").write_text(json.dumps(res, indent=2))
    print("OVERALL VERDICT:", res["overall_verdict"])
    for m, d in res["models"].items():
        s1, s0 = d["M1L"], d["M0L"]
        print(f"  {m} [{d['verdict']}]: M1L RPS={s1['rps'][0]:.4f} (dRPS={s1['dRPS_vs_const'][0]:+.4f}) CE={s1['ce_eps1e6'][0]:.4f} (dCE={s1['dCE_vs_const'][0]:+.4f}) TVD={s1['tvd_ece10']:.4f} CW={s1['crossed_win'][0]:.4f} strict={s1['strict_crossed_win_k']}/{s1['strict_crossed_win_n']} {s1['strict_crossed_win_cp95']} rho={s1['spearman']:+.3f} r={s1['pearson']:+.3f}")
        if s0:
            print(f"    M0L RPS={s0['rps'][0]:.4f} CE={s0['ce_eps1e6'][0]:.4f} TVD={s0['tvd_ece10']:.4f} CW={s0['crossed_win'][0]:.4f} strict={s0['strict_crossed_win_k']}/{s0['strict_crossed_win_n']} | M1L-M0L dRPS={d['paired_M1L_minus_M0L_dRPS'][0]:+.4f}")


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "gate":
        items = json.loads((E / "results/bank58_frozen.json").read_text())
        out, _ = run_gate(items)
        sys.exit(0 if out["gate_pass"] else 2)
    elif cmd == "judges":
        run_judges_analysis()

