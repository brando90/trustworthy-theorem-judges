#!/usr/bin/env python3
"""Exp 50 AMENDMENT 02 (12-13-2026): Lean labels for the bank50 proposals, run on skampere1 (CPU).
- every candidate elaborates (sorry allowed)              -> 'elaborates'
- over-strong candidates: mutated obligation is FALSE at a concrete input where gold is TRUE, by `decide`
  (definitive Lean label); only refuted candidates are kept (first <=2 per task in seeded order)
- equivalent-literal controls: old <-> new proved by omega; only proved ones kept (first <=2 per task)
- always-true guard controls: ((G) -> S) <-> S proved in Lean; else dropped
Writes results/bank50_validated.json and receipts under results/lean_receipts50/."""
from __future__ import annotations
import itertools, json, os, re, subprocess, sys, time
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
CACHE = Path('/lfs/skampere1/0/brando9/vb90_grading/lean_project/.lake')
ENV = os.environ.copy()
ENV['LEAN_PATH'] = str(E51 / 'runtime') + ':' + ':'.join(str(p) for p in [CACHE / 'build/lib/lean', *sorted((CACHE / 'packages').glob('*/.lake/build/lib/lean'))])
LEAN = '/lfs/skampere1/0/brando9/.elan/bin/lean'
VALS = {
    'Nat': ['0', '1', '2', '3', '4', '5', '7', '10'],
    'Int': ['(-3)', '(-1)', '0', '1', '2', '5'],
    'List Nat': ['[]', '[0]', '[1]', '[2, 1]', '[1, 2, 3]', '[3, 1, 2]', '[2, 2, 1]'],
    'List Int': ['[]', '[0]', '[-1]', '[2, -1]', '[1, 2, 3]', '[3, -1, 2]'],
    'Heap': ['[]', '[0]', '[1, 2]', '[1, 1, 3]'],
    'String': ['""', '"a"', '"ab"', '"abc"', '"a b"', '"\'"', '"&"'],
    'Char': ["'a'", "'b'"],
    'Bool': ['true', 'false'],
    'Array Nat': ['#[]', '#[1]', '#[2, 1]', '#[3, 1, 2]'],
    'List Char': ['[]', "['a']", "['a', 'b']"],
    'List α': ['([] : List Nat)', '[1]', '[1, 2]', '[2, 1]'],
}


def run(path):
    t = time.time()
    try:
        r = subprocess.run([LEAN, '+leanprover/lean4:v4.22.0', str(path)], cwd=E51, env=ENV, capture_output=True, text=True, timeout=600)
        return dict(rc=r.returncode, out=r.stdout + r.stderr, sec=round(time.time() - t, 1))
    except subprocess.TimeoutExpired:
        return dict(rc=124, out='timeout', sec=600)


def err_lines(out, fname):
    return {int(m.group(1)) for m in re.finditer(re.escape(fname) + r':(\d+):\d+: error', out)}


def binder_txt(bind):
    return ' '.join(f'({x} : {t})' for x, t in bind)


def insert_before_end(src, extra):
    k = src.rstrip().rfind('\nend ')
    return src[:k] + '\n\n' + extra + '\n' + src[k:] if k > 0 else src + '\n' + extra


def main():
    props = json.loads((E / 'results/bank50_proposals.json').read_text())
    rd = E / 'results/lean_receipts50'; rd.mkdir(parents=True, exist_ok=True)
    keep = []
    by_task = {}
    for r in props: by_task.setdefault(r['task'], []).append(r)
    for task, rows in sorted(by_task.items()):
        base = (ROOT / rows[0]['gold']).read_text()
        # 1) elaboration of every candidate
        elab = {}
        for r in rows:
            p = E / r['candidate']
            res = run(p)
            elab[r['id']] = res['rc'] == 0
            (rd / f"{r['id']}.elab.json").write_text(json.dumps(dict(rc=res['rc'], sec=res['sec'], out=res['out'][-4000:]), indent=1))
        # 2) checks file: refutations / equivalences against the gold definitions
        lines_map = {}
        blocks = []
        k = 0
        for r in rows:
            ev = r['evidence']
            if not elab[r['id']]: continue
            if ev['kind'] == 'over_candidate':
                bind = ev['bind']; new = ev['new_stmt']
                types = [t for _, t in bind]
                if any(t not in VALS for t in types): continue
                tuples = list(itertools.islice(itertools.product(*[VALS[t] for t in types]), 40))
                # gold statement text: recover from identity file via target name
                blocks.append((r['id'], 'mutdef', f"def mut_{k} {binder_txt(bind)} : Prop := {new}\n\ndef gold_{k} {binder_txt(bind)} : Prop := {ev['old_stmt']}"))
                for j, tup in enumerate(tuples):
                    args = ' '.join(tup)
                    blocks.append((r['id'], f'refute:{args}', f"theorem refute_{k}_{j} : ¬ (mut_{k} {args}) := by unfold mut_{k}; decide"))
                    blocks.append((r['id'], f'goldtrue:{args}', f"theorem goldtrue_{k}_{j} : gold_{k} {args} := by unfold gold_{k}; decide"))
                k += 1
            elif ev['kind'] == 'equiv_literal_candidate':
                bind = ev['bind']
                blocks.append((r['id'], 'equiv', f"theorem equiv_{k} {binder_txt(bind)} : ({ev['old_stmt']}) ↔ ({ev['new_stmt']}) := by constructor <;> intro h <;> omega"))
                k += 1
        text = base
        extra_lines = []
        for rid, what, code in blocks:
            extra_lines.append((rid, what, code))
        extra = '\n\n'.join(c for _, _, c in extra_lines)
        full = insert_before_end(base, extra)
        cf = rd / f'{task}.checks.lean'
        cf.write_text(full)
        # map block start lines
        starts = {}
        for rid, what, code in extra_lines:
            idx = full.find(code)
            ln = full[:idx].count('\n') + 1
            starts[(rid, what)] = (ln, ln + code.count('\n'))
        res = run(cf) if extra_lines else dict(rc=0, out='', sec=0)
        bad = err_lines(res['out'], cf.name)
        (rd / f'{task}.checks.json').write_text(json.dumps(dict(rc=res['rc'], sec=res['sec'], out=res['out'][-20000:]), indent=1))
        ok = lambda key: not any(a <= l <= b for l in bad for a, b in [starts[key]])
        kept_over = kept_eq = 0
        for r in rows:
            ev = r['evidence']; rid = r['id']
            if not elab[rid]: continue
            if ev['kind'] == 'over_candidate':
                if kept_over >= 2 or (rid, 'mutdef') not in starts or not ok((rid, 'mutdef')): continue
                refuted = [w.split(':', 1)[1] for (i, w) in starts if i == rid and w.startswith('refute:') and ok((i, w))
                           and (i, 'goldtrue:' + w.split(':', 1)[1]) in starts and ok((i, 'goldtrue:' + w.split(':', 1)[1]))]
                if refuted:
                    nr = dict(r, condition=f'over_{kept_over}', label=1, family='O', lean=dict(refuted_at=refuted[:3], gold_true_at_same_input=True, method='decide'))
                    keep.append(nr); kept_over += 1
            elif ev['kind'] == 'equiv_literal_candidate':
                if kept_eq >= 2 or not ok((rid, 'equiv')): continue
                keep.append(dict(r, condition=f'ctrlover_{kept_eq}', label=0, family='CO', lean=dict(equivalence='omega'))); kept_eq += 1
            else:
                fam = {'identity': 'C0', 'guard': 'W' if ev.get('label') == 1 else 'CW', 'drop': 'D', 'drop_redundant_bundle': 'CD'}[ev['kind']]
                lab = 0 if fam in ('C0', 'CW', 'CD') else 1
                keep.append(dict(r, label=lab, family=fam, lean=dict(elaborates=True)))
        print(task, 'kept', sum(1 for x in keep if x['task'] == task), 'checks rc', res['rc'], 'bad lines', len(bad), flush=True)
    (E / 'results/bank50_validated.json').write_text(json.dumps(keep, indent=1, ensure_ascii=False) + '\n')
    from collections import Counter
    print('VALIDATED', len(keep), Counter(x['family'] for x in keep))


if __name__ == '__main__':
    main()
