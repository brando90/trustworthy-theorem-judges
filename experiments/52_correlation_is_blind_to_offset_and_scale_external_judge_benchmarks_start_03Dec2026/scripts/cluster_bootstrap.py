"""TLDR: Exp 52 sensitivity — mean-bias 95% CIs from a cluster bootstrap over source items (SummEval source document, HANNA writing prompt, BiGGen instance), because many rows share a source; writes results/cluster_bootstrap.csv."""
import ast, json
from pathlib import Path
import numpy as np, pandas as pd

EXP = Path(__file__).resolve().parents[1]; DATA, RES = EXP / "data", EXP / "results"; B = 2000


def cboot(d, g, rng):
    codes, inv = np.unique(g, return_inverse=True); k = len(codes)
    s = np.bincount(inv, d, minlength=k); c = np.bincount(inv, minlength=k).astype(float)
    w = rng.multinomial(k, np.ones(k) / k, size=B)  # cluster resampling counts
    bm = (w @ s) / (w @ c)
    return k, np.percentile(bm, 2.5), np.percentile(bm, 97.5)


rng = np.random.default_rng(0); rows = []
for k, dim in dict(coh="coherence", con="consistency", flu="fluency", rel="relevance").items():
    R = json.loads((DATA / f"geval_gpt4_{k}_detailed.json").read_text()); h, j, g = [], [], []
    for r in R:
        sc = r["scores"] if isinstance(r["scores"], dict) else ast.literal_eval(r["scores"]); v = []
        for s in r["all_responses"]:
            try: v.append(float(str(s).strip().split()[0].strip(".")))
            except (ValueError, IndexError): pass
        if v: h.append(sc[dim]); j.append(np.mean(v)); g.append(r["doc_id"])
    d = np.array(j) - np.array(h); n, lo, hi = cboot(d, np.array(g), rng)
    rows.append(dict(benchmark="SummEval/G-Eval", dimension=dim, judge="GPT-4 (G-Eval, mean of 20)", clusters=n, bias=d.mean(), cluster_lo=lo, cluster_hi=hi))
df = pd.read_parquet(DATA / "biggen_human_eval.parquet")
def num(v):
    s = str(v).strip()
    if s.startswith("["): return float(np.mean([float(t) for t in s.strip("[]").split()]))
    try: return float(s)
    except ValueError: return np.nan
for col, name in {"gpt4_score": "GPT-4", "gpt4_04_turbo_score": "GPT-4-Turbo-04", "claude_score": "Claude (as released)", "prometheus_8x7b_score": "Prometheus-8x7B (mean of 5)", "prometheus_8x7b_bgb_score": "Prometheus-8x7B-BGB (mean of 5)"}.items():
    h = df.human_score.map(num); j = df[col].map(num); ok = h.notna() & j.notna() & (j > 0)
    d = (j - h)[ok].to_numpy(); n, lo, hi = cboot(d, df.id[ok].to_numpy(), rng)
    rows.append(dict(benchmark="BiGGen-Bench human_eval", dimension="overall (task rubric)", judge=name, clusters=n, bias=d.mean(), cluster_lo=lo, cluster_hi=hi))
H = pd.read_csv(DATA / "hanna_metric_scores_llm.csv")
L = lambda c: np.concatenate([np.array(ast.literal_eval(v), float) for v in H[c]])
for ab, full in dict(RE="Relevance", CH="Coherence", EM="Empathy", SU="Surprise", EG="Engagement", CX="Complexity").items():
    h = L(full); j = L(f"ChatGPT {ab} 1"); g = np.arange(len(h)) % 96; ok = ~np.isnan(h) & ~np.isnan(j)
    d = (j - h)[ok]; n, lo, hi = cboot(d, g[ok], rng)
    rows.append(dict(benchmark="HANNA", dimension=full.lower(), judge="ChatGPT prompt 1", clusters=n, bias=d.mean(), cluster_lo=lo, cluster_hi=hi))
out = pd.DataFrame(rows); out["excludes_0"] = (out.cluster_lo > 0) | (out.cluster_hi < 0)
out.to_csv(RES / "cluster_bootstrap.csv", index=False, float_format="%.4f"); print(out.round(3).to_string())
