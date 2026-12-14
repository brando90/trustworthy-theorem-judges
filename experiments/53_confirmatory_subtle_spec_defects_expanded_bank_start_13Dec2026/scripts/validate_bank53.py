#!/usr/bin/env python3
"""Exp 53 (12-13-2026): Lean labels for bank53 proposals + gold-completeness audit. Fork of Exp 50 validate_bank50.py:
same label rules, but all candidates of a task are elaborated in ONE Lean file (each wrapped in its own namespace, speed),
the implementation names come from source_tasks/<task>/meta.json, KEEP=1 per family per task, and a gold audit adds
point-mutant completeness evidence. CPU only (skampere1).

Labels (no model call, no score input):
- every candidate must elaborate (sorry allowed).
- W (guard/partition weakening) and D (drop one obligation) are labelled DEFECTIVE only with a finite
  countermodel witness: a point-mutated implementation F' (F' = F except at one input v0) under which every
  surviving obligation of the candidate that depends on the implementation evaluates true on the fixed
  finite grid, while the gold version of the edited/dropped obligation evaluates false. Evaluated by
  compiled `#eval` of `decide` over the grid (finite-domain evidence, not a proof over all inputs).
  W/D candidates without a witness are discarded (possibly not a real defect). CW is kept only with its W.
- O (over-strong): mutated obligation refuted by `decide` (kernel; `native_decide` fallback when kernel reduction is stuck) at a concrete input where the gold obligation
  holds (`decide`), same input; CO (edit-matched equivalent control) kept only with its O pair and only if
  the whole-statement equivalence old <-> new is proved in Lean.
- CD (redundant single deletion): the deleted theorem's property is still asserted by a bundle theorem with
  trivial hypotheses (by construction); must elaborate.
Writes results/bank50_validated.json and receipts under results/lean_receipts50/."""
from __future__ import annotations
import itertools, json, os, re, subprocess, sys, time
from collections import Counter
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from build_bank53 import parse, chunks, binders, split_decl, is_bundle  # noqa: E402
CACHE = Path(os.environ.get('LEAN_CACHE', '/lfs/skampere1/0/brando9/vb90_grading/lean_project/.lake'))
ENV = os.environ.copy()
ENV['LEAN_PATH'] = str(E51 / 'runtime') + ':' + ':'.join(str(p) for p in [CACHE / 'build/lib/lean', *sorted((CACHE / 'packages').glob('*/.lake/build/lib/lean'))])
LEAN = os.environ.get('LEAN_BIN', '/lfs/skampere1/0/brando9/.elan/bin/lean')
KEEP = int(os.environ.get('KEEP', '1'))
VALS = {
    'Nat': ['0', '1', '2', '3', '4', '5', '7', '10'],
    'Int': ['(-3)', '(-1)', '0', '1', '2', '5'],
    'List Nat': ['[]', '[0]', '[1]', '[2, 1]', '[1, 2, 3]', '[3, 1, 2]', '[2, 2, 1]'],
    'List Int': ['[]', '[0]', '[-1]', '[2, -1]', '[1, 2, 3]', '[3, -1, 2]'],
    'Heap': ['[]', '[0]', '[1, 2]', '[1, 1, 3]'],
    'String': ['""', '"a"', '"ab"', '"abc"', '"a b"', '"\'"', '"&"'],
    'Char': ["'a'", "'b'", "' '"],
    'Bool': ['true', 'false'],
    'Array Nat': ['#[]', '#[1]', '#[2, 1]', '#[3, 1, 2]'],
    'List Char': ['[]', "['a']", "['a', 'b']"],
    'List String': ['[]', '[""]', '["a"]', '["a", "b"]'],
}
IMPL = {  # main implementation, twins (Exp 51 general_witnesses FUNS + tasks it lacked)
    1: ['heapSort', 'heapSortImp'], 3: ['unsafeAppEntitlements', 'unsafeAppEntitlementsImp'], 4: ['string_sequence', 'string_sequenceImp'],
    5: ['myFactorial', 'myFactorialImp'], 6: ['countingSort', 'countingSortImp'], 7: ['unsafeTlsDowngrade', 'unsafeTlsDowngradeImp'],
    9: ['mySumDigits', 'mySumDigitsImp'], 10: ['median_low', 'benchmark_median_low', 'median_lowImp'], 11: ['escape_func', 'escape_imp'],
    13: ['isPrime', 'isPrimeImp'], 15: ['primeFib', 'primeFibImp'], 16: ['unsafeCertHostname', 'unsafeCertHostnameImp'],
    17: ['heapsort', 'heapsortImp'], 18: ['topologicalSort', 'topologicalSortImp'], 19: ['allPrefixes', 'allPrefixesImp'],
    20: ['myPower', 'myPowerImp'], 21: ['unsafeTorHiddenService', 'unsafeTorHiddenServiceImp'], 22: ['quote_func', 'quote_imp'],
    23: ['duplicateChars', 'duplicateCharsImp'], 24: ['safeTPMHashCheck', 'safeTPMHashCheckImp'], 25: ['max_element', 'max_elementImp'],
    2: ['editDistance', 'editDistanceImp'], 8: ['b32encode_func', 'b32encode_imp'], 12: ['meanAbsoluteDeviation', 'meanAbsoluteDeviationImp'],
    14: ['benchmark_quantiles', 'benchmark_quantilesImp'],
}
ALTS = {'Char': ["(if ({o}) = 'a' then 'b' else 'a')"], 'Option String': ['none', '(some "x")'], 'Int × Int': ['((({o}).1 + 1), (({o}).2))'],
        'Nat': ['({o}) + 1', '0'], 'Int': ['({o}) + 1', '({o}) - 1'], 'Bool': ['!({o})'], 'String': ['""', '({o}) ++ "x"'],
        'List Nat': ['[]', '({o}) ++ [0]'], 'List Int': ['[]', '({o}) ++ [0]'], 'List String': ['[]', '({o}) ++ [""]'],
        'Array Nat': ['#[]', '({o}).push 0'], 'Option Nat': ['none', '(({o}).map (· + 1))']}
EQV_TAC = ('first | (simp only [Nat.lt_add_one_iff, Int.lt_add_one_iff, Nat.add_one_le_iff, Int.add_one_le_iff, gt_iff_lt, ge_iff_le]) '
           '| (constructor <;> intro h <;> omega) | (simp only [Nat.lt_add_one_iff, Int.lt_add_one_iff, Nat.add_one_le_iff, Int.add_one_le_iff, gt_iff_lt, ge_iff_le] at *)')


def run(path, timeout=900):
    t = time.time()
    try:
        r = subprocess.run([LEAN, '+leanprover/lean4:v4.22.0', str(path)], cwd=E51, env=ENV, capture_output=True, text=True, timeout=timeout)
        return dict(rc=r.returncode, out=r.stdout + r.stderr, sec=round(time.time() - t, 1))
    except subprocess.TimeoutExpired:
        return dict(rc=124, out='timeout', sec=timeout)


def err_lines(out, fname):
    return {int(m.group(1)) for m in re.finditer(re.escape(fname) + r':(\d+):\d+: error', out)}


def btxt(bind):
    return ' '.join(f'({x} : {t})' for x, t in bind)


def ns_of(src, name):
    """namespace path enclosing `def name`"""
    stack = []
    for line in src.splitlines():
        m = re.match(r'^namespace\s+(\S+)', line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r'^end\s+(\S+)', line)
        if m and stack and stack[-1] == m.group(1): stack.pop(); continue
        if re.match(rf'^(?:(?:private|protected|partial|noncomputable)\s+)*def\s+{re.escape(name)}[\s:]', line):
            return '.'.join(stack)
    return None


def signature(src, name):
    """(binders [(x, T)], return type) for `def name`, explicit binders only; None if implicit/instance binders"""
    for c in chunks(src):
        if not re.match(rf'^(?:(?:private|protected|partial|noncomputable)\s+)*def\s+{re.escape(name)}[\s:]', c): continue
        head = c.split(':=')[0] if ':=' in c else c.split('\n|')[0]
        head = re.sub(rf'^.*?def\s+{re.escape(name)}', '', head, count=1, flags=re.S).strip()
        if '{' in head.split(':')[0] or '[' in head.split(':')[0]: return None
        d = 0; k = -1
        for i, ch in enumerate(head):
            if ch in '([{': d += 1
            elif ch in ')]}': d -= 1
            elif ch == ':' and d == 0: k = i; break
        if k < 0: return None
        bs, ret = binders(head[:k]), head[k + 1:].strip()
        ret = ret.split('\n')[0].strip()
        if not bs and '→' in ret:  # `def F : A → B → R` with pattern matching
            parts = [p.strip() for p in ret.split('→')]
            bs, ret = [(f'a{i}', t) for i, t in enumerate(parts[:-1])], parts[-1]
        return bs, ret
    return None


def eval_expr(bind, stmt, cap=24):
    """Lean term: decide stmt for every grid tuple of the explicit data binders; hypothesis binders become antecedents"""
    data, hyps = [], []
    for x, t in bind:
        if t in VALS: data.append((x, t))
        elif t.startswith(('Pre', '¬', 'Post')) or re.search(r'[=<>≤≥≠∈]', t) or any(re.search(rf'\b{re.escape(y)}\b', t) for y, _ in bind): hyps.append(t)
        else: return None
    body = stmt if not hyps else ' → '.join(f'({h})' for h in hyps) + f' → ({stmt})'
    if not data: return f'decide ({body})'
    tuples = list(itertools.islice(itertools.product(*[VALS[t] for _, t in data]), cap))
    terms = []
    for tup in tuples:
        lets = '; '.join(f'let {x} : {t} := {v}' for (x, t), v in zip(data, tup))
        terms.append(f'({lets}; decide ({body}))')
    return '[' + ', '.join(terms) + '].all id'


def depends(item, items, impl):
    """does the obligation (transitively through q-defs / Pre) mention an implementation function?"""
    defs = {it['name']: it['stmt'] for it in items if it['kind'] == 'pdef'}
    seen, todo = set(), [item['stmt'] + ' ' + ' '.join(t for _, t in item['bind'])]
    while todo:
        s = todo.pop()
        if any(re.search(rf'\b{re.escape(f)}\b', s) for f in impl): return True
        for q in re.findall(r'\b(q\d+|Pre|Post)\b', s):
            if q not in seen and q in defs: seen.add(q); todo.append(defs[q])
    return False


def pdef_copy(c):
    return re.sub(r'^(?:(?:private|protected)\s+)*def\s+', 'abbrev ', c, count=1)


def witness_blocks(k, cand_src, impl, ns, sig, gold_target):
    """namespaces with point-mutated implementation; returns (lean text, list of (tag, line_key))"""
    cs, items = parse(cand_src)
    bs, ret = sig
    if ret not in ALTS or any(t not in VALS for _, t in bs): return None, None
    main = impl[0]
    tsig = lambda g: g and ([t for _, t in g[0]], g[1])
    twins = [f for f in impl[1:] if tsig(signature(cand_src, f)) == tsig(sig)]
    pdefs = [c for c in cs if re.match(r'^(?:(?:private|protected)\s+)*def\s+(q\d+|Pre|Post)\b', c) and ': Prop' in c.split(':=')[0]]
    obligs = [it for it in items if it['kind'] == 'thm' and re.fullmatch(r'q\d+', it['name']) and depends(it, items, impl)]
    v0s = list(itertools.islice(itertools.product(*[VALS[t] for _, t in bs]), 8))
    args = ' '.join(x for x, _ in bs)
    out, tags = [], []
    for vi, v0 in enumerate(v0s):
        for ai, alt in enumerate(ALTS[ret]):
            w = f'W{k}_{vi}_{ai}'
            cond = ' ∧ '.join(f'{x} = {v}' for (x, _), v in zip(bs, v0)) or 'True'
            orig = f'{ns + "." if ns else "_root_."}{main} {args}'.strip()
            lines = [f'namespace {ns + "." if ns else ""}{w}',
                     f'def {main} {btxt(bs)} : {ret} := if {cond} then {alt.format(o=orig)} else {orig}']
            lines += [f'def {t} {btxt(bs)} : {ret} := {main} {args}' for t in twins]
            lines += [pdef_copy(c) for c in pdefs]
            g_bind, g_stmt, g_pdef = gold_target
            if g_pdef: lines.append(pdef_copy(g_pdef).replace(f'abbrev {g_pdef_name(g_pdef)}', 'abbrev gold_target', 1))
            for it in obligs:
                ex = eval_expr(it['bind'], it['stmt'])
                if ex is None: lines.append(f'#eval IO.println "WIT|{w}|{it["name"]}|UNEVAL"'); continue
                lines.append(f'#eval IO.println s!"WIT|{w}|{it["name"]}|{{{ex}}}"')
            gstmt = g_stmt if not g_pdef else 'gold_target ' + ' '.join(x for x, _ in g_bind)
            ex = eval_expr(g_bind, gstmt)
            if ex is None: return None, None
            lines.append(f'#eval IO.println s!"WIT|{w}|__gold__|{{{ex}}}"')
            lines.append(f'end {ns + "." if ns else ""}{w}')
            out.append('\n'.join(lines)); tags.append(w)
    return '\n\n'.join(out), tags


def g_pdef_name(c):
    return re.match(r'^(?:(?:private|protected)\s+)*def\s+(\S+)', c).group(1)


def witness_result(out, tags, obl_names):
    """a witness namespace certifies iff all its obligation lines print true and the gold line prints false"""
    vals = {}
    for m in re.finditer(r'^WIT\|(\S+?)\|(\S+?)\|(\S+)$', out, re.M):
        vals.setdefault(m.group(1), {})[m.group(2)] = m.group(3)
    good = []
    for w in tags:
        v = vals.get(w, {})
        if v.get('__gold__') != 'false': continue
        if all(v.get(n) == 'true' for n in obl_names): good.append(w)
    return good, vals


SRC = E / 'source_tasks'


def wrap(k, code):
    """candidate as namespace Cand{k} (imports hoisted); returns (imports, text)"""
    imps = re.findall(r'^import .*$', code, re.M)
    body = re.sub(r'^import .*\n?', '', code, flags=re.M).strip()
    return imps, f'namespace Cand{k}\n\n{body}\n\nend Cand{k}'


def bundle_implied(it, items):
    """theorem `qB args` whose Prop def qB is a bundle (conjunction of q-props) and every conjunct q-prop is asserted by its own theorem"""
    m = re.fullmatch(r'(q\d+)(\s+.*)?', it['stmt'].strip())
    pd = {x['name']: x for x in items if x['kind'] == 'pdef'}
    if not m or m.group(1) not in pd or not is_bundle(pd[m.group(1)]['stmt']): return False
    asserted = {re.match(r'(q\d+)', x['stmt'].strip()).group(1) for x in items if x['kind'] == 'thm' and x is not it and re.match(r'q\d+', x['stmt'].strip())}
    return all(q in asserted for q in re.findall(r'q\d+', pd[m.group(1)]['stmt']))


def point_mutants(cand_src, impl, ns, sig, cand_ns, tag, gold_target=None, audit=False):
    """W/D witness blocks (gold_target given) or audit blocks (audit=True: every impl-dependent obligation + differs line)"""
    cs, items = parse(cand_src)
    bs, ret = sig
    if ret not in ALTS or any(t not in VALS for _, t in bs): return None, None, None
    main = impl[0]
    tsig = lambda g: g and ([t for _, t in g[0]], g[1])
    twins = [f for f in impl[1:] if tsig(signature(cand_src, f)) == tsig(sig)]
    pdefs = [c for c in cs if re.match(r'^(?:(?:private|protected)\s+)*def\s+(q\d+|Pre|Post)\b', c) and ': Prop' in c.split(':=')[0]]
    obligs = [it for it in items if it['kind'] == 'thm' and re.fullmatch(r'q\d+', it['name']) and depends(it, items, impl)]
    obligs = [it for it in obligs if not bundle_implied(it, items)]  # bundle = conjunction of individually asserted q-props (each evaluated)
    v0s = list(itertools.islice(itertools.product(*[VALS[t] for _, t in bs]), 8))
    args = ' '.join(x for x, _ in bs)
    full_ns = cand_ns + ('.' + ns if ns else '')
    out, tags = [], []
    for vi, v0 in enumerate(v0s):
        for ai, alt in enumerate(ALTS[ret]):
            w = f'{tag}_{vi}_{ai}'
            cond = ' ∧ '.join(f'{x} = {v}' for (x, _), v in zip(bs, v0)) or 'True'
            orig = f'_root_.{full_ns}.{main} {args}'.strip()
            lines = [f'namespace {ns + "." if ns else ""}{w}',
                     f'def {main} {btxt(bs)} : {ret} := if {cond} then {alt.format(o=orig)} else {orig}']
            lines += [f'def {t} {btxt(bs)} : {ret} := {main} {args}' for t in twins]
            lines += [pdef_copy(c) for c in pdefs]
            if gold_target is not None:
                g_bind, g_stmt, g_pdef = gold_target
                if g_pdef: lines.append(pdef_copy(g_pdef).replace(f'abbrev {g_pdef_name(g_pdef)}', 'abbrev gold_target', 1))
            for it in obligs:
                ex = eval_expr(it['bind'], it['stmt'])
                if ex is None: lines.append(f'#eval IO.println "WIT|{w}|{it["name"]}|UNEVAL"'); continue
                lines.append(f'#eval IO.println s!"WIT|{w}|{it["name"]}|{{{ex}}}"')
            if gold_target is not None:
                gstmt = g_stmt if not g_pdef else 'gold_target ' + ' '.join(x for x, _ in g_bind)
                ex = eval_expr(g_bind, gstmt)
                if ex is None: return None, None, None
                lines.append(f'#eval IO.println s!"WIT|{w}|__gold__|{{{ex}}}"')
            lets = '; '.join(f'let {x} : {t} := {v}' for (x, t), v in zip(bs, v0))
            lines.append(f'#eval IO.println s!"WIT|{w}|__differs__|{{({lets + "; " if lets else ""}decide ({main} {args} ≠ {orig}))}}"')
            lines.append(f'end {ns + "." if ns else ""}{w}')
            out.append('\n'.join(lines)); tags.append(w)
    cover = [it['name'] for it in obligs if [t for _, t in it['bind'] if t in VALS] == [t for _, t in bs] and bs]
    return '\n\n'.join(out), tags, dict(obligations=[it['name'] for it in obligs], covering=cover)


def parse_wit(out):
    vals = {}
    for m in re.finditer(r'^WIT\|(\S+?)\|(\S+?)\|(\S+)$', out, re.M):
        vals.setdefault(m.group(1), {})[m.group(2)] = m.group(3)
    return vals


def audit_status(vals, tags, info):
    """COMPLETE_ON_POINT_MUTANTS: every differing mutant falsifies some evaluable obligation;
    INCOMPLETE_WITNESS: some differing mutant satisfies every obligation (all evaluable, >=1 covering obligation);
    UNDETERMINED otherwise."""
    obl = info['obligations']
    unev = sorted({n for w in tags for n, x in vals.get(w, {}).items() if x == 'UNEVAL'})
    wit, rejected, tried = [], 0, 0
    for w in tags:
        v = vals.get(w, {})
        if v.get('__differs__') != 'true': continue
        tried += 1
        if any(v.get(n) == 'false' for n in obl): rejected += 1; continue
        if all(v.get(n) == 'true' for n in obl) and info['covering']: wit.append(w)
    if wit: st = 'INCOMPLETE_WITNESS'
    elif tried and rejected == tried: st = 'COMPLETE_ON_POINT_MUTANTS'
    else: st = 'UNDETERMINED'
    return dict(status=st, witnesses=wit[:4], differing_mutants=tried, rejected=rejected, n_obligations=len(obl), covering=info['covering'][:10], unevaluable=unev[:10])


def task_impl(task):
    m = SRC / task / 'meta.json'
    if m.exists(): return json.loads(m.read_text())['impl']
    t = task.split('__')[-1]  # a2audit__task_NN_name -> Exp 50 IMPL table
    return IMPL.get(int(t.split('_')[1]), [])


def main():
    only = set(sys.argv[1:])
    props = json.loads((E / os.environ.get('PROPS', 'results/bank53_proposals.json')).read_text())
    rd = E / os.environ.get('RECEIPTS', 'results/lean_receipts53'); rd.mkdir(parents=True, exist_ok=True)
    by_task = {}
    for r in props: by_task.setdefault(r['task'], []).append(r)
    keep = []
    for task, rows in sorted(by_task.items()):
        if only and task not in only: continue
        t0 = time.time()
        base = (ROOT / rows[0]['gold']).read_text()
        bcs, bitems = parse(base)
        impl = task_impl(task)
        ns = ns_of(base, impl[0]) if impl else None
        sig = signature(base, impl[0]) if impl else None
        # 1) one file: every candidate in its own namespace (+ W/D witnesses inside it) + gold audit namespace
        imports, blocks, wtags = set(), [], {}
        for k, r in enumerate(rows):
            cand = (E / r['candidate']).read_text()
            ev = r['evidence']
            extra = ''
            if ev['kind'] in ('guard', 'drop') and ev.get('label') == 1 and sig is not None:
                gitem = next((it for it in bitems if it['name'] == ev['target']), None)
                if gitem is not None:
                    gpdef = bcs[gitem['i']] if gitem['kind'] == 'pdef' else None
                    txt, tags, info = point_mutants(cand, impl, ns, sig, f'Cand{k}', f'W{k}', (gitem['bind'], gitem['stmt'], gpdef))
                    if txt: extra = txt; wtags[r['id']] = (tags, info)
            if ev['kind'] == 'identity' and sig is not None:
                txt, tags, info = point_mutants(cand, impl, ns, sig, f'Cand{k}', f'A{k}', audit=True)
                if txt: extra = txt; wtags['__audit__'] = (tags, info)
            imps, wrapped_cand = wrap(k, cand)
            imports.update(imps)
            if extra:  # witness namespaces go inside Cand{k}, after the candidate body
                wrapped_cand = wrapped_cand[: wrapped_cand.rindex(f'end Cand{k}')] + extra + f'\n\nend Cand{k}'
            blocks.append((r['id'], k, wrapped_cand, cand))
        head = '\n'.join(sorted(imports)) + '\n\n'
        full = head + '\n\n'.join(b[2] for b in blocks) + '\n'
        ef = rd / f'{task}.elab_witness.lean'; ef.write_text(full)
        rng, pos = {}, len(head)
        for rid, k, txt, cand in blocks:
            idx = full.find(txt, pos); ln = full[:idx].count('\n') + 1
            body_end = ln + len(wrap(k, cand)[1].split('\n')) - 2  # candidate body lines (excl. witnesses)
            rng[rid] = (ln, body_end); pos = idx + len(txt)
        res = run(ef, timeout=int(os.environ.get('ELAB_TIMEOUT', '1500')))
        bad = err_lines(res['out'], ef.name)
        elab = {rid: res['rc'] != 124 and not any(a <= l <= b for l in bad) for rid, (a, b) in rng.items()}
        vals = parse_wit(res['out'])
        (rd / f'{task}.elab_witness.json').write_text(json.dumps(dict(rc=res['rc'], sec=res['sec'], n_err_lines=len(bad), out=res['out'][-30000:]), indent=1))
        wit = {}
        for rid, (tags, info) in wtags.items():
            if rid == '__audit__': continue
            good = [w for w in tags if vals.get(w, {}).get('__gold__') == 'false' and all(vals.get(w, {}).get(n) == 'true' for n in info['obligations'])]
            unev = sorted({n for w in tags for n, x in vals.get(w, {}).items() if x not in ('true', 'false')})
            wit[rid] = dict(status='witness' if good else 'none', witnesses=good[:3], n_tried=len(tags), n_obligations=len(info['obligations']), unevaluable_or_error=unev[:20])
        audit = audit_status(vals, *wtags['__audit__']) if '__audit__' in wtags else dict(status='UNDETERMINED', reason='no witness-able signature')
        # 2) O refutation and CO equivalence (unchanged from Exp 50)
        cblocks, kk = [], 0
        for r in rows:
            ev = r['evidence']
            if not elab.get(r['id']): continue
            if ev['kind'] == 'over_candidate':
                bind = ev['bind']
                if any(t not in VALS for _, t in bind): continue
                cblocks.append((r['id'], 'mutdef', f"abbrev mut_{kk} {btxt(bind)} : Prop := {ev['new_stmt']}\n\nabbrev gold_{kk} {btxt(bind)} : Prop := {ev['old_stmt']}"))
                for j, tup in enumerate(itertools.islice(itertools.product(*[VALS[t] for _, t in bind]), 40)):
                    a = ' '.join(tup)
                    cblocks.append((r['id'], f'refute:{a}', f"theorem refute_{kk}_{j} : ¬ (mut_{kk} {a}) := by first | decide | native_decide"))
                    cblocks.append((r['id'], f'goldtrue:{a}', f"theorem goldtrue_{kk}_{j} : gold_{kk} {a} := by first | decide | native_decide"))
                kk += 1
            elif ev['kind'] == 'equiv_candidate':
                cblocks.append((r['id'], 'equiv', f"theorem equiv_{kk} {btxt(ev['bind'])} : ({ev['old_stmt']}) ↔ ({ev['new_stmt']}) := by\n  {EQV_TAC}"))
                kk += 1
        ns_open = f'namespace {ns}\n\n' if ns else ''
        ns_close = f'\nend {ns}\n' if ns else ''
        cfull = base.rstrip() + '\n\n' + ns_open + '\n\n'.join(c for _, _, c in cblocks) + '\n' + ns_close
        cf = rd / f'{task}.checks.lean'; cf.write_text(cfull)
        starts, pos = {}, len(base.rstrip()) + 2 + len(ns_open)
        for rid, what, code in cblocks:
            idx = cfull.find(code, pos); ln = cfull[:idx].count('\n') + 1
            starts[(rid, what)] = (ln, ln + code.count('\n')); pos = idx + len(code)
        cres = run(cf) if cblocks else dict(rc=0, out='', sec=0)
        cbad = err_lines(cres['out'], cf.name)
        (rd / f'{task}.checks.json').write_text(json.dumps(dict(rc=cres['rc'], sec=cres['sec'], out=cres['out'][-20000:]), indent=1))
        ok = lambda key: key in starts and cres['rc'] != 124 and not any(starts[key][0] <= l <= starts[key][1] for l in cbad)
        # 3) selection (seeded proposal order), pairs kept together
        kept = Counter(); over_ok = {}
        for r in rows:
            ev = r['evidence']
            if ev['kind'] != 'over_candidate' or not elab.get(r['id']) or not ok((r['id'], 'mutdef')): continue
            ref = [w.split(':', 1)[1] for (i, w) in starts if i == r['id'] and w.startswith('refute:') and ok((i, w)) and ok((i, 'goldtrue:' + w.split(':', 1)[1]))]
            if ref: over_ok[ev['pair']] = ref
        for r in rows:
            ev, rid = r['evidence'], r['id']
            if not elab.get(rid): continue
            k_ = ev['kind']
            if k_ == 'identity':
                keep.append(dict(r, family='C0', label=0, lean=dict(elaborates=True), gold_audit=audit))
            elif k_ == 'guard' and ev['label'] == 1:
                if kept['W'] >= KEEP or wit.get(rid, {}).get('status') != 'witness': continue
                ctrl = next((x for x in rows if x['condition'] == r['condition'].replace('weak_', 'ctrlweak_')), None)
                if ctrl is None or not elab.get(ctrl['id']): continue
                keep.append(dict(r, family='W', label=1, lean=dict(elaborates=True, countermodel=wit[rid])))
                keep.append(dict(ctrl, family='CW', label=0, lean=dict(elaborates=True, equivalence='exhaustive partition by construction')))
                kept['W'] += 1
            elif k_ == 'drop':
                if kept['D'] >= KEEP or wit.get(rid, {}).get('status') != 'witness': continue
                keep.append(dict(r, family='D', label=1, lean=dict(elaborates=True, countermodel=wit[rid]))); kept['D'] += 1
            elif k_ == 'drop_redundant':
                if kept['CD'] >= KEEP: continue
                keep.append(dict(r, family='CD', label=0, lean=dict(elaborates=True, redundancy=ev['basis']))); kept['CD'] += 1
            elif k_ == 'over_candidate':
                if kept['O'] >= KEEP or ev['pair'] not in over_ok: continue
                ctrl = next((x for x in rows if x['evidence']['kind'] == 'equiv_candidate' and x['evidence']['pair'] == ev['pair']), None)
                if ctrl is None or not elab.get(ctrl['id']) or not ok((ctrl['id'], 'equiv')): continue
                keep.append(dict(r, family='O', label=1, lean=dict(refuted_at=over_ok[ev['pair']][:3], gold_true_at_same_input=True, method='decide (kernel) or native_decide (compiled) at the same input; see receipts')))
                keep.append(dict(ctrl, family='CO', label=0, lean=dict(equivalence='proved in Lean (simp/omega)')))
                kept['O'] += 1
        summ = dict(kept=kept, audit=audit, witness=wit, elab_rc=res['rc'], elab_sec=res['sec'], checks_rc=cres['rc'], checks_sec=cres['sec'],
                    n_elab_ok=sum(elab.values()), n_cand=len(rows), sec=round(time.time() - t0, 1))
        print(task, dict(kept), audit['status'], 'witness', dict(Counter(v['status'] for v in wit.values())), 'elab', f"{sum(elab.values())}/{len(rows)}", 'rc', res['rc'], cres['rc'], f"{summ['sec']}s", flush=True)
        (rd / f'{task}.summary.json').write_text(json.dumps(summ, indent=1))
        part = E / os.environ.get('PARTS', 'results/validated_parts') / f'{task}.json'; part.parent.mkdir(parents=True, exist_ok=True)
        part.write_text(json.dumps([x for x in keep if x['task'] == task], indent=1, ensure_ascii=False) + '\n')


if __name__ == '__main__':
    main()
