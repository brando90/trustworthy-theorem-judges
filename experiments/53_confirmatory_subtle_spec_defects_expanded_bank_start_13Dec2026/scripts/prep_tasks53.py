#!/usr/bin/env python3
"""Exp 53 (12-13-2026): normalize NEW VeriBench gold tasks (not the 25 Exp 09 cs_set tasks) exactly as Exp 51 did
(comments removed, proofs -> sorry, *_prop/*_thm/sample_ renamed q###), and pick the implementation function(s)
deterministically (no model call, no score input). Writes source_tasks/<task>/{identity.lean,python.py,meta.json}.
Input: a VeriBench checkout (VB env var) at a pinned commit; the gold files are hashed into meta.json."""
from __future__ import annotations
import hashlib, json, os, re, sys
from pathlib import Path
E = Path(__file__).resolve().parents[1]; ROOT = E.parents[1]
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
sys.path.insert(0, str(E51 / 'scripts'))
from build_bank import normalized, render, pyclean, chunks  # noqa: E402  (Exp 51 normalization, unchanged)
VB = Path(os.environ.get('VB', '/workspace/ttj-e53'))
SETS = ['easy_set', 'humaneval_set', 'realcode_set']
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
DEF = re.compile(r'^(?:(?:private|protected|partial|noncomputable)\s+)*def\s+([\w\u0080-\uffff]+)', re.M)


def impl_funcs(src):
    """non-Prop defs referenced by q-theorems/q-Prop-defs; main = most referenced; twins = main+'Imp' style names"""
    cs = chunks(src)
    defs = []
    for c in cs:
        m = DEF.match(c)
        if not m: continue
        head = c.split(':=')[0]
        if ': Prop' in head or re.fullmatch(r'q\d+|Pre|Post', m.group(1)): continue
        defs.append(m.group(1))
    spec = '\n'.join(c for c in cs if re.match(r'^(?:theorem|def)\s+(q\d+|Pre|Post)\b', c))
    cnt = {d: len(re.findall(rf'(?<![\w.]){re.escape(d)}(?![\w\u0080-\uffff])', spec)) for d in defs}
    cnt = {d: n for d, n in cnt.items() if n}
    if not cnt: return []
    main = max(cnt, key=lambda d: (cnt[d], -defs.index(d)))
    twins = [d for d in defs if d != main and d.lower().startswith(main.lower().rstrip('_')) and re.search(r'(Imp|_imp|Impl|_impl)$', d)]
    return [main] + twins


def main():
    out = E / 'source_tasks'
    rows = []
    for st in SETS:
        for lf in sorted((VB / 'lean_src/veribench' / st).glob('*.lean')):
            pf = VB / 'py_src' / st / (lf.stem + '.py')
            raw = lf.read_text()
            try:
                cs, _ = normalized(raw)
                ident = render(cs)
                py = pyclean(pf.read_text()) if pf.exists() else None
            except Exception as e:  # noqa: BLE001
                rows.append(dict(task=f'{st}__{lf.stem}', status=f'normalize_error: {str(e)[:80]}')); continue
            nq = len(re.findall(r'^theorem q\d+', ident, re.M))
            tid = f'{st.replace("_set", "")}__{lf.stem}'
            imp = impl_funcs(ident)
            status = 'ok' if (py and nq >= 2 and imp and 'Float' not in ident) else ('float' if 'Float' in ident else 'no_python' if not py else 'few_q' if nq < 2 else 'no_impl')
            rows.append(dict(task=tid, set=st, src=str(lf.relative_to(VB)), gold_sha256=sha(raw), python_sha256=sha(pf.read_text()) if pf.exists() else None,
                             n_q_theorems=nq, impl=imp, status=status))
            if status != 'ok': continue
            d = out / tid; d.mkdir(parents=True, exist_ok=True)
            (d / 'identity.lean').write_text(ident); (d / 'python.py').write_text(py)
            (d / 'meta.json').write_text(json.dumps(rows[-1], indent=1))
    (E / 'results').mkdir(exist_ok=True)
    (E / 'results/source_tasks53.json').write_text(json.dumps(rows, indent=1) + '\n')
    from collections import Counter
    print(Counter(r['status'].split(':')[0] for r in rows))


if __name__ == '__main__':
    main()
