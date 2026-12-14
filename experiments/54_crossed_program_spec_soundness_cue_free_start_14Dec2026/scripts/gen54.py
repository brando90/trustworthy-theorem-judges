#!/usr/bin/env python3
"""Exp 54 (12-14-2026): crossed 2x2 (program x spec) bank generator + Lean labeler. CPU only (skampere1). No model call.

For each VeriBench task (Exp 53 source list, easy/humaneval/realcode):
  1. program = the executable Lean definitions of the implementation section (comments/docstrings/examples stripped;
     the *Imp twin section and everything from 'def Pre' on are not part of the program).
  2. single-site mutants: integer literal k -> k+1 / k-1, comparison flips (< <-> <=, > <-> >=), && <-> ||.
  3. 'eval': compile the canonical program C and every mutant (one file each, import Mathlib, timeout) and #eval the
     main function on every gold example input (example : f args = v).
  4. 'build': choose two mutants A, B and inputs: one discriminating input a with A(a) != B(a), C(a) not in {A(a), B(a)}
     (neither spec states the canonical value), repr(A(a)) and repr(B(a)) of equal length; >= 2 shared inputs with
     A = B. Spec S_X = Pre (copied from gold if present) + example obligations (theorem ex_i : f a_i = X(a_i)), same
     order and same position for the discriminating obligation in S_A and S_B. Cells: (A,S_A) control, (B,S_B) control,
     (A,S_B) defect, (B,S_A) defect. Each program text and each spec text appears once as defect and once as control.
  5. 'label': every cell checked in Lean: controls must prove every obligation (kernel 'decide', else 'rfl'; else
     'native_decide' -> tier 2), defects must prove the negation of the discriminating obligation the same way.
Usage: gen54.py eval <task> | gen54.py build | gen54.py label <task>
"""
from __future__ import annotations
import hashlib, itertools, json, os, random, re, subprocess, sys
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
E53 = next((ROOT / 'experiments').glob('53_confirmatory*'))
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
CACHE = Path(os.environ.get('LEAN_CACHE', '/lfs/skampere1/0/brando9/vb90_grading/lean_project/.lake'))
ENV = os.environ.copy()
ENV['LEAN_PATH'] = str(E51 / 'runtime') + ':' + ':'.join(str(p) for p in [CACHE / 'build/lib/lean', *sorted((CACHE / 'packages').glob('*/.lake/build/lib/lean'))])
LEAN = os.environ.get('LEAN_BIN', '/lfs/skampere1/0/brando9/.elan/bin/lean')
SEED = 20261214
WORK = E / 'work'
OUT = E / 'results'
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
# cs_set topic near-duplicates (Exp 53 results QA): excluded up front
EXCLUDE = {'easy__16_MyFactorial', 'easy__20_MySumDigits', 'easy__19_MyPower', 'humaneval__humaneval_15_string_sequence',
           'humaneval__humaneval_31_is_prime', 'humaneval__humaneval_35_max_element', 'easy__6_myMaxList',
           'realcode__21_shlex_quote', 'humaneval__humaneval_29_filter_by_prefix'}
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(def|abbrev|instance|structure|inductive|theorem|lemma|example|mutual|end|namespace|open|section|#eval|#check|set_option|variable|deriving|attribute)\b')


def strip_comments(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2; continue
        if depth and s.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if s.startswith('"', i):  # string literal
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == '\\' else 1
            out.append(s[i:j + 1]); i = j + 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        out.append(s[i]); i += 1
    return re.sub(r'\n\s*\n+', '\n\n', ''.join(out))


def decls(src):
    """top-level declarations (col-0 keyword starts a new one)"""
    blocks, cur = [], []
    for line in src.split('\n'):
        if line and not line[0].isspace() and DECL.match(line) and cur:
            blocks.append('\n'.join(cur).rstrip()); cur = []
        cur.append(line)
    if cur: blocks.append('\n'.join(cur).rstrip())
    return [b for b in blocks if b.strip()]


def program_of(task_meta):
    root = Path(os.environ.get('SRCROOT', E53))
    src = (root / task_meta['src']).read_text()
    if sha(src) != task_meta['gold_sha256']: raise ValueError('gold sha mismatch ' + task_meta['task'])
    s = strip_comments(src)
    ns = re.search(r'^namespace\s+(\S+)', s, re.M)
    main, imps = task_meta['impl'][0], set(task_meta['impl'][1:])
    prog, examples, pre = [], [], None
    seen_example = False
    for b in decls(s):
        head = b.split('\n')[0]
        if head.startswith('example'):
            seen_example = True
            m = re.match(r'example\s*:\s*' + re.escape(main) + r'\s+(.+?)\s*=\s*(.+?)\s*:=\s*by\b', ' '.join(b.split()))
            if m and '¬' not in b: examples.append(dict(args=m.group(1).strip(), gold=m.group(2).strip()))
            continue
        if re.match(r'def\s+Pre\b', head): pre = pre or b; continue
        if seen_example or pre: continue
        if re.match(r'(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(def|abbrev|instance|structure|inductive|mutual)\b', head):
            name = re.match(r'.*?(?:def|abbrev|structure|inductive)\s+(\S+)', head)
            if name and name.group(1) in imps: continue
            if ': Prop' in b.split(':=')[0]: continue
            prog.append(b)
    return dict(ns=ns.group(1) if ns else None, main=main, prog='\n\n'.join(prog), examples=examples, pre=pre)


LIT = re.compile(r'(?<![\w.\u0080-\uffff])(\d+)(?![\w.])')
OPS = [(' < ', ' ≤ '), (' ≤ ', ' < '), (' <= ', ' < '), (' > ', ' ≥ '), (' ≥ ', ' > '), (' >= ', ' > '), (' && ', ' || '), (' || ', ' && '),
       (' + ', ' - '), (' - ', ' + '), (' * ', ' + '), (' == ', ' != '), (' != ', ' == ')]
CHR = re.compile(r"'(.)'")


def mutants(prog):
    out = []
    # do not mutate inside string literals or the signature line of a def
    lines = prog.split('\n')
    in_proof = False
    for k, l in enumerate(lines):
        masked = re.sub(r'"(?:\\.|[^"\\])*"', lambda m: ' ' * len(m.group(0)), l)
        if re.match(r'^\s*(termination_by|decreasing_by)\b', masked): in_proof = True; continue
        if re.match(r'^\S', masked): in_proof = False
        if in_proof: continue
        if re.match(r'^\S', masked):  # declaration head: only the body after ':='
            off = masked.find(':=')
            if off < 0: continue
            off += 2
        elif re.match(r'^\s*\|', masked):  # pattern-match line: only mutate right of =>
            off = masked.find('=>')
            if off < 0: continue
        else:
            off = 0
        if re.search(r'\bby\b', masked[off:]): masked = masked[:off] + masked[off:].split(' by ')[0]
        for m in LIT.finditer(masked):
            if m.start() < off: continue
            v = int(m.group(1))
            for nv, tag in ((v + 1, 'lit+1'), (v - 1, 'lit-1')):
                if nv < 0: continue
                out.append(dict(line=k, col=m.start(), op=tag, before=m.group(1), after=str(nv), text='\n'.join(lines[:k] + [l[:m.start()] + str(nv) + l[m.end():]] + lines[k + 1:])))
        for m in CHR.finditer(l):
            if m.start() < off: continue
            ch = m.group(1); nc = chr(ord(ch) + 1) if ch not in ("'", '\\') else None
            if nc and nc not in ("'", '\\'):
                out.append(dict(line=k, col=m.start(), op='char+1', before=ch, after=nc, text='\n'.join(lines[:k] + [l[:m.start()] + "'" + nc + "'" + l[m.end():]] + lines[k + 1:])))
        for a, b in OPS:
            for m in re.finditer(re.escape(a), masked):
                if m.start() < off: continue
                out.append(dict(line=k, col=m.start(), op=f'{a.strip()}->{b.strip()}', before=a.strip(), after=b.strip(), text='\n'.join(lines[:k] + [l[:m.start()] + b + l[m.end():]] + lines[k + 1:])))
    return out


def extra_inputs(examples, cap=8):
    """Amendment 02 (redesign for yield): extra inputs = gold example args with one integer literal moved by +-1
    (outputs are computed by Lean for every program, never copied). Marked extra=True."""
    seen = {e['args'] for e in examples}; out = []
    for e in examples:
        for m in re.finditer(r'(?<![\w.])\d+(?![\w.])', e['args']):
            for nv in (int(m.group(0)) + 1, int(m.group(0)) - 1):
                if nv < 0: continue
                a = e['args'][:m.start()] + str(nv) + e['args'][m.end():]
                if a not in seen: seen.add(a); out.append(dict(args=a, gold=None, extra=True))
    return out[:cap]


def run_lean(path, timeout=240):
    try:
        p = subprocess.run([LEAN, str(path)], capture_output=True, text=True, env=ENV, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 'timeout', ''


def wrap(ns, body):
    return f'import Mathlib\nset_option maxRecDepth 4000\nset_option maxHeartbeats 400000\nnamespace {ns}\n\n{body}\n\nend {ns}\n'


def do_eval(task):
    meta = next(t for t in json.loads((E53 / 'results/source_tasks53.json').read_text()) if t['task'] == task)
    pg = program_of(meta)
    d = WORK / task; d.mkdir(parents=True, exist_ok=True)
    res = dict(task=task, ns=pg['ns'], main=pg['main'], n_examples=len(pg['examples']), variants=[])
    if not pg['ns'] or len(pg['examples']) < 3 or not pg['prog']:
        res['status'] = 'skip_parse'; (d / 'eval.json').write_text(json.dumps(res, indent=1)); return
    muts = mutants(pg['prog'])
    rng = random.Random(SEED + int(sha(task)[:6], 16)); rng.shuffle(muts)
    muts = muts[:int(os.environ.get('MAXMUT', '30'))]
    pg['examples'] = pg['examples'] + extra_inputs(pg['examples'])
    variants = [dict(id='C', op='canonical', text=pg['prog'])] + [dict(id=f'M{i}', **m) for i, m in enumerate(muts)]
    for v in variants:
        evals = '\n'.join(f'#eval IO.println ("@@{j}|" ++ Std.Format.pretty (repr ({pg["main"]} {e["args"]})) 1000000)' for j, e in enumerate(pg['examples']))
        f = d / f'{v["id"]}.lean'; f.write_text(wrap(pg['ns'], v['text'] + '\n\n' + evals))
        rc, out = run_lean(f, timeout=int(os.environ.get('EVAL_TIMEOUT', '180')))
        vals = {}
        for line in out.split('\n'):
            m = re.match(r'@@(\d+)\|(.*)$', line)
            if m: vals[int(m.group(1))] = m.group(2)
        v2 = {k: v[k] for k in v if k != 'text'}
        v2.update(rc=rc, ok=(rc == 0 and len(vals) == len(pg['examples'])), vals=vals, text_sha=sha(v['text']))
        res['variants'].append(v2)
        if v['id'] == 'C' and not v2['ok']:
            res['status'] = 'canonical_failed'; res['err'] = out[-800:]; break
    else:
        res['status'] = 'ok'
    res['program'] = pg; (d / 'eval.json').write_text(json.dumps(res, indent=1))


def lean_term(r):
    r = r.strip()
    return f'({r})' if r.startswith('-') else r


_TXT = {}


def prog_text(task, v):
    k = (task, v['id'])
    if k not in _TXT:
        m = (WORK / task / f'{v["id"]}.lean').read_text()
        _TXT[k] = m.split('\n\n#eval', 1)[0]
    return _TXT[k]


def echo_feats(ptxt, val):
    """judge-visible literal-echo features of one cell (same definitions as analyze54 g3a / g3a_exact / g3c)"""
    toks = set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*|\d+|\"(?:\\.|[^\"\\])*\"|'.'|[^\sA-Za-z_0-9]", ptxt))
    pl = [int(x) for x in re.findall(r'(?<![\w.])\d+(?![\w.])', ptxt)]
    pln = set(pl) | {x + 1 for x in pl} | {max(0, x - 1) for x in pl}
    vt = set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*|\d+|\"(?:\\.|[^\"\\])*\"|'.'|[^\sA-Za-z_0-9]", val))
    try: vn = float(val.strip().strip('()'))
    except ValueError: vn = 0.0
    return (len({int(x) for x in re.findall(r'(?<![\w.])\d+(?![\w.])', val)} & pln), len(vt & toks), min([abs(vn - k) for k in pl] or [0.0]))


def echo_imbalance(task, A, B, j):
    """sum over echo features of |crossed win - 0.5| on the 4 cells (0 = no echo feature separates defects from controls)"""
    tA, tB = prog_text(task, A), prog_text(task, B)
    f = {(p, s): echo_feats(t, v['vals'][j]) for p, t in (('A', tA), ('B', tB)) for s, v in (('A', A), ('B', B))}
    tot = 0.0
    for k in range(3):
        c = {key: val[k] for key, val in f.items()}
        w = lambda d, ctl: 1.0 if c[d] > c[ctl] else 0.5 if c[d] == c[ctl] else 0.0
        win = (w(('A', 'B'), ('A', 'A')) + w(('B', 'A'), ('B', 'B')) + w(('B', 'A'), ('A', 'A')) + w(('A', 'B'), ('B', 'B'))) / 4
        tot += abs(win - 0.5)
    return round(tot, 6)


def do_build():
    tasks, items, log = [], [], []
    for f in sorted(WORK.glob('*/eval.json')):
        r = json.loads(f.read_text())
        if r['task'] in EXCLUDE: log.append((r['task'], 'excluded_cs_set_dup')); continue
        if r.get('status') != 'ok': log.append((r['task'], r.get('status'))); continue
        pg = r['program']; ex = pg['examples']; C = r['variants'][0]['vals']
        ok = [v for v in r['variants'][1:] if v['ok'] and v['vals'] != C]
        rng = random.Random(SEED + int(sha(r['task'])[:6], 16))
        cands = []
        for A, B in itertools.combinations(ok, 2):
            if A['vals'] == B['vals']: continue
            J = list(map(str, range(len(ex))))
            disc_all = [j for j in J if A['vals'][j] != B['vals'][j] and C[j] not in (A['vals'][j], B['vals'][j])]
            disc_eq = [j for j in disc_all if len(A['vals'][j]) == len(B['vals'][j])]
            shared = [j for j in J if A['vals'][j] == B['vals'][j]]
            if disc_all and len(shared) >= 1:  # Amendment 04: equal length and >= 2 shared are preferences, not requirements
                same_site = (A['line'], A['col']) == (B['line'], B['col'])
                disc = disc_eq or disc_all
                imb = min(echo_imbalance(r['task'], A, B, j) for j in disc)  # Amendment 05: echo-balanced selection
                cands.append(((imb, 0 if disc_eq else 1, 0 if len(shared) >= 2 else 1, 0 if same_site else 1), A['id'], B['id'], [j for j in disc if echo_imbalance(r['task'], A, B, j) == imb], shared))
        if not cands: log.append((r['task'], 'no_pair')); continue
        cands.sort(key=lambda c: (c[0], c[1], c[2]))
        best = [c for c in cands if c[0] == cands[0][0]]
        _, aid, bid, disc, shared = rng.choice(best)
        A = next(v for v in r['variants'] if v['id'] == aid); B = next(v for v in r['variants'] if v['id'] == bid)
        j = rng.choice(disc); sh = rng.sample(shared, min(3, len(shared)))
        order = sh + [j]; rng.shuffle(order)
        texts = {}
        for v in (A, B):
            mtxt = (WORK / r['task'] / f'{v["id"]}.lean').read_text()
            texts[v['id']] = mtxt.split(f'namespace {pg["ns"]}\n\n', 1)[1].split('\n\n#eval', 1)[0].rstrip()
        def spec(v):
            lines = []  # plan QA (Cursor): no unproved 'def Pre' in the judge-visible spec
            for k, o in enumerate(order):
                lines.append(f'theorem obligation_{k + 1} : {pg["main"]} {ex[int(o)]["args"]} = {lean_term(v["vals"][o])} := by sorry')
            return '\n\n'.join(lines)
        specs = {'S_' + A['id']: spec(A), 'S_' + B['id']: spec(B)}
        if any(len(re.findall(r'^theorem obligation_\d+ : .+ := by sorry$', s, re.M)) != len(order) for s in specs.values()) or any('\n' in v['vals'][o] for v in (A, B) for o in order):
            log.append((r['task'], 'unparsed_obligation')); continue
        quad = []
        for pv in (A, B):
            for sv in (A, B):
                quad.append(dict(id=f'{r["task"]}__P{pv["id"]}_S{sv["id"]}', task=r['task'], program=pv['id'], spec='S_' + sv['id'],
                                 label=int(pv['id'] != sv['id']), program_text=texts[pv['id']], spec_text=specs['S_' + sv['id']],
                                 ns=pg['ns'], main=pg['main'], disc_obligation=order.index(j) + 1,
                                 disc_args=ex[int(j)]['args'], disc_val_prog=pv['vals'][j], disc_val_spec=sv['vals'][j],
                                 canonical_val=C[j], mut_prog=dict(op=pv['op'], before=pv.get('before'), after=pv.get('after')),
                                 same_site=(A['line'], A['col']) == (B['line'], B['col']), disc_equal_length=len(A['vals'][j]) == len(B['vals'][j]), n_shared=len(sh)))
        items += quad; tasks.append(r['task'])
    OUT.mkdir(exist_ok=True)
    (OUT / 'bank54_proposals.json').write_text(json.dumps(items, indent=1))
    (OUT / 'build54_log.json').write_text(json.dumps(dict(tasks=tasks, skipped=log), indent=1))
    print('tasks', len(tasks), 'items', len(items), 'skipped', len(log))


def checker_sanity(d):
    """plan QA (Cursor): the checker must reject a known-false goal and accept a known-true one"""
    f = d / 'sanity_false.lean'; f.write_text(wrap('Sanity54', 'example : (2 : Nat) + 2 = 5 := by decide\n'))
    rc_f, out_f = run_lean(f, timeout=200)
    f = d / 'sanity_true.lean'; f.write_text(wrap('Sanity54', 'example : (2 : Nat) + 2 = 4 := by decide\n'))
    rc_t, out_t = run_lean(f, timeout=200)
    ok = lambda rc, out: rc == 0 and 'sorry' not in out and 'error' not in out
    assert not ok(rc_f, out_f) and ok(rc_t, out_t), 'checker sanity failed'


def do_label(task):
    items = [i for i in json.loads((OUT / 'bank54_proposals.json').read_text()) if i['task'] == task]
    d = WORK / task; res = []
    checker_sanity(d)
    for it in items:
        obls = re.findall(r'^theorem (obligation_\d+) : (.+) := by sorry$', it['spec_text'], re.M)
        n_expected = it['spec_text'].count('theorem obligation_')
        if not obls or len(obls) != n_expected or not (1 <= it['disc_obligation'] <= len(obls)) or [o[0] for o in obls] != [f'obligation_{k + 1}' for k in range(len(obls))]:
            res.append(dict(id=it['id'], label=it['label'], verified=False, tier=None, detail='obligation extraction mismatch')); continue
        best_tier = 0; ok_all = True; detail = []
        for k, (nm, st) in enumerate(obls):
            want_true = not (it['label'] == 1 and k + 1 == it['disc_obligation'])
            goal = st if want_true else f'¬ ({st})'
            got = None
            names = re.findall(r'^(?:(?:private|protected|partial|noncomputable)\s+)*def\s+(\S+)', it['program_text'], re.M)
            simpset = ', '.join(names)
            tacs = ((1, 'decide'), (1, 'rfl'), (1, 'decide +kernel'), (1, f'simp [{simpset}]'), (1, f'norm_num [{simpset}]'), (2, 'native_decide'))
            for ti_, (tier, tac) in enumerate(tacs):
                if tac == 'rfl' and not want_true: continue
                f = d / f'lab_{it["program"]}_{it["spec"]}_{k}_{ti_}.lean'
                # Amendment 03: tier 1 = any kernel-checked proof whose axioms exclude Lean.ofReduceBool (no compiled evaluation)
                f.write_text(wrap(it['ns'], it['program_text'] + f'\n\ntheorem lab54_chk : {goal} := by {tac}\n#print axioms lab54_chk\n'))
                rc, out = run_lean(f, timeout=200)
                if rc == 0 and 'sorry' not in out and 'error' not in out:
                    if tier == 1 and 'ofReduceBool' in out: continue
                    got = tier; break
            detail.append(dict(obligation=nm, want_true=want_true, tier=got))
            if got is None: ok_all = False
            else: best_tier = max(best_tier, got)
        res.append(dict(id=it['id'], label=it['label'], verified=ok_all, tier=best_tier if ok_all else None, detail=detail))
    (d / 'label.json').write_text(json.dumps(res, indent=1))


def do_freeze():
    items = json.loads((OUT / 'bank54_proposals.json').read_text()); lab = {}
    for f in WORK.glob('*/label.json'):
        for r in json.loads(f.read_text()): lab[r['id']] = r
    byt = {}
    for it in items: byt.setdefault(it['task'], []).append(it)
    frozen, stats = [], dict(primary=0, sensitivity=0, dropped=0)
    for t, cells in sorted(byt.items()):
        ls = [lab.get(c['id']) for c in cells]
        if len(cells) != 4 or any(l is None or not l['verified'] for l in ls): stats['dropped'] += 1; continue
        st = 'primary' if all(l['tier'] == 1 for l in ls) else 'sensitivity'
        stats[st] += 1
        for c, l in zip(cells, ls): frozen.append(dict(c, set=st, lean_tier=l['tier']))
    (OUT / 'bank54_frozen.json').write_text(json.dumps(frozen, indent=1) + '\n')
    (OUT / 'freeze54_stats.json').write_text(json.dumps(stats, indent=1) + '\n'); print(stats)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'freeze': do_freeze()
    if cmd == 'eval': do_eval(sys.argv[2])
    elif cmd == 'build': do_build()
    elif cmd == 'label': do_label(sys.argv[2])
