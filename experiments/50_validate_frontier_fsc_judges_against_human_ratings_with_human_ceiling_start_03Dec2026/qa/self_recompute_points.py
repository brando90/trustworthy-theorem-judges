# Independent point-estimate recompute (separate code path, explicit loops, no shared helpers). Run from experiments/.
import csv, json, glob, math
R27 = glob.glob('27_*/data_11-30-2026')[0]; D28 = glob.glob('28_*/data_11-26-2026')[0]; RES28 = glob.glob('28_*/results')[0]
fold = {}
for s in ('old', 'new'):
    for r in csv.DictReader(open(f'{D28}/human_ratings_{s}_11-26-2026.csv')): fold[r['item']] = int(r['cv5_fold'])
it = {}
for s in ('old', 'new'):
    for r in csv.DictReader(open(f'{R27}/human_ratings_{s}_11-24-2026.csv')):
        it[r['item']] = (s, fold[r['item']], list(map(int, r['ratings_sorted_0to5_rater_identity_removed'].split())))
def fl(p):
    p = [max(x, 1e-3) for x in p]; t = sum(p); return [x / t for x in p]
def rps(p, q):
    a = b = s = 0
    for k in range(5): a += p[k]; b += q[k]; s += (a - b) ** 2
    return s / 5
def hist(rs): return [rs.count(k) / len(rs) for k in range(6)]
oh = lambda r: [1.0 if c == r else 0.0 for c in range(6)]
const = {}
for i, (s, f, _) in it.items():
    c = [0] * 6
    for j, (s2, f2, rs) in it.items():
        if s2 == s and f2 != f:
            for x in rs: c[x] += 1
    const[i] = fl([x / sum(c) for x in c])
def J(fn):
    o = {}
    for l in open(fn):
        r = json.loads(l); p = r['parsed']['probs']; t = sum(p); o[r['id']] = fl([x / t for x in p])
    return o
ks = ('agy_argon', 'agy_opus', 'codex_astra')
arms = {k: J(f'{RES28}/h4_{k}_11-26-2026.jsonl') for k in ks}
arms['ens'] = {i: fl([sum(arms[k][i][c] for k in ks) / 3 for c in range(6)]) for i in it}
mean = lambda xs: sum(xs) / len(xs)
out = {'n_items': len(it), 'n_ratings': sum(len(v[2]) for v in it.values()),
       'const_hist_RPS': mean([rps(const[i], hist(it[i][2])) for i in it]),
       'const_heldout_RPS': mean([mean([rps(const[i], oh(r)) for r in it[i][2]]) for i in it])}
hum = []
for i, (s, f, rs) in it.items():
    L = []
    for j in range(len(rs)):
        h = hist(rs[:j] + rs[j + 1:]); p = fl([0.9 * h[c] + 0.1 * const[i][c] for c in range(6)])
        L.append(rps(p, oh(rs[j])))
    hum.append(mean(L))
out['human_loo_heldout_RPS_lam0.1'] = mean(hum)
for k, A in arms.items():
    out[k + '_hist_RPS'] = mean([rps(A[i], hist(it[i][2])) for i in it])
    out[k + '_hist_CE'] = mean([-sum(q * math.log(p) for p, q in zip(A[i], hist(it[i][2]))) for i in it])
    out[k + '_heldout_RPS'] = mean([mean([rps(A[i], oh(r)) for r in it[i][2]]) for i in it])
    out[k + '_bias'] = mean([sum(c * A[i][c] for c in range(6)) - mean(it[i][2]) for i in it])
print(json.dumps(out, indent=1))
