#!/usr/bin/env python3
"""Exp 50 AMENDMENT 02 (12-13-2026): deterministic single-obligation spec mutants + edit-matched controls.
No model call, no score input. Base: Exp 51 normalized gold (bank/task_*/identity.lean).
Writes bank50/<task>/<cond>.lean, results/bank50_proposals.json, and Lean check files lean_checks/<task>.lean
(validated on skampere1 by validate_bank50.py)."""
from __future__ import annotations
import hashlib, json, random, re, sys
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
sys.path.insert(0, str(E51 / 'scripts'))
from build_bank import chunks, assign  # noqa: E402  (Exp 51 helpers, unchanged)
SEED = 20261213
MAXPER = 2
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
THM = re.compile(r'^(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+(\S+)')
PDEF = re.compile(r'^def\s+(q\d+)\b')


def colon(s):
    d = 0
    for i, c in enumerate(s):
        if c in '([{⟨': d += 1
        elif c in ')]}⟩': d -= 1
        elif c == ':' and d == 0 and s[i:i + 2] != ':=': return i
    return -1


def binders(head):
    """explicit binders (name, type) from a declaration head before the top-level colon"""
    out = []
    for m in re.finditer(r'\(([^()]*?)\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)', head):
        for n in m.group(1).split():
            out.append((n, m.group(2).strip()))
    return out


def split_decl(c):
    a = assign(c)
    head = c[:a]
    k = colon(head)
    return head[:k], head[k + 1:].strip(), c[a:]  # (name+binders, statement, ':= ...')


def parse(src):
    cs = chunks(src)
    items = []
    for i, c in enumerate(cs):
        m = THM.match(c)
        if m:
            nb, stmt, rest = split_decl(c)
            items.append(dict(i=i, kind='thm', name=m.group(1), nb=nb, stmt=stmt, rest=rest, bind=binders(nb)))
            continue
        m = PDEF.match(c)
        if m and ': Prop' in c.split(':=')[0]:
            nb, typ, rest = split_decl(c)
            body = rest[2:].strip()
            items.append(dict(i=i, kind='pdef', name=m.group(1), nb=nb, stmt=body, rest='', bind=binders(nb)))
    return cs, items


def is_bundle(body):
    parts = [p.strip() for p in re.split(r'∧', body)]
    return len(parts) >= 2 and all(re.fullmatch(r'\(?\s*\(?q\d+[^()]*\)?\s*\)?|\(∀ \w+, q\d+ \w+\)', p) for p in parts)


def targets(cs, items):
    """general obligations: (statement owner item) for theorems with explicit binders; if the statement is
    just `qX args` (a Prop def), the owner is that Prop def. Excludes bundles, Imp-equivalence and helpers."""
    pdefs = {it['name']: it for it in items if it['kind'] == 'pdef'}
    out = []
    for it in items:
        if it['kind'] != 'thm' or not re.fullmatch(r'q\d+', it['name']): continue
        m = re.fullmatch(r'(q\d+)(\s+.*)?', it['stmt'].strip())
        owner = pdefs.get(m.group(1)) if m else None
        if owner is not None:
            if is_bundle(owner['stmt']) or not owner['bind']: continue
            o = owner
        else:
            if not it['bind']: continue
            o = it
        if re.search(r'Imp\b|Imp\s', o['stmt']) and '=' in o['stmt'] and len(o['stmt']) < 160 and re.search(r'\w+Imp\b', o['stmt']):
            continue
        out.append((it, o))
    return out


GUARD = {  # (restrictive, always-true) guard templates by type
    'Nat': ('{x} ≤ 1', '{x} ≤ {x} + 1'),
    'Int': ('{x} = 0', '{x} ≤ {x} + 1'),
    'String': ('{x}.length ≤ 1', '{x}.length ≤ {x}.length + 1'),
    'Array': ('{x}.size ≤ 1', '{x}.size ≤ {x}.size + 1'),
    'List': ('{x}.length ≤ 1', '{x}.length ≤ {x}.length + 1'),
}


def guard_for(bind, abbrevs):
    for x, t in bind:
        t2 = abbrevs.get(t, t)
        key = t2.split()[0] if t2 else ''
        if key in GUARD: return x, key
    return None


def replace_stmt(cs, o, new):
    """replace the statement text in place, preserving the original layout (no formatting cue)"""
    c = cs[o['i']]
    st = o['stmt']
    k = c.find(st)
    if k < 0:  # statement spans normalized whitespace; fall back to a whitespace-tolerant match
        pat = r'\s+'.join(map(re.escape, st.split()))
        m = re.search(pat, c)
        assert m, (o['name'], st[:60])
        return c[:m.start()] + new + c[m.end():]
    return c[:k] + new + c[k + len(st):]


def drop(cs, items, thm_it, owner):
    cs = list(cs)
    rm = {thm_it['i']}
    if owner is not thm_it:
        name = owner['name']
        uses = [k for k, c in enumerate(cs) if k not in (owner['i'], thm_it['i']) and re.search(rf'\b{name}\b', c)]
        new = {}
        for k in uses:
            c = cs[k]
            c2 = re.sub(rf'\(\s*{name}(?:\s+[^()]*)?\)\s*∧\s*', '', c)
            if c2 == c: c2 = re.sub(rf'\s*∧\s*\(\s*{name}(?:\s+[^()]*)?\)', '', c)
            if c2 == c: c2 = re.sub(rf'\s*∧\s*\(∀ \w+, {name} \w+\)', '', c)
            if c2 == c or re.search(rf'\b{name}\b', c2): return None  # cannot remove cleanly
            new[k] = c2
        for k, v in new.items(): cs[k] = v
        rm.add(owner['i'])
    return [c for k, c in enumerate(cs) if k not in rm]


COMP = [(' ≤ ', ' < '), (' ≥ ', ' > ')]


def over_candidates(stmt):
    """strengthening/falsifying single-token edits; validity (false for reference) decided by Lean later"""
    out = []
    for a, b in COMP:
        for m in re.finditer(re.escape(a), stmt):
            out.append(('rel', m.start(), stmt[:m.start()] + b + stmt[m.end():]))
    for m in re.finditer(r'(?<![\w.])(\d+)(?![\w.])', stmt):
        k = int(m.group(1))
        for k2 in (k + 1, k - 1):
            if k2 >= 0:
                out.append(('lit', m.start(), stmt[:m.start()] + str(k2) + stmt[m.end():]))
    return out


def equiv_literal(stmt):
    """edit-matched equivalent re-expressions of a comparison with a numeric literal (valid for Nat/Int; Lean omega checks)"""
    out = []
    for m in re.finditer(r'(>|<|≤|≥) (\d+)(?![\w.])', stmt):
        op, k = m.group(1), int(m.group(2))
        rep = {'>': f'≥ {k + 1}', '≤': f'< {k + 1}', '<': f'≤ {k - 1}' if k >= 1 else None, '≥': f'> {k - 1}' if k >= 1 else None}[op]
        if rep: out.append((m.start(), stmt[:m.start()] + rep + stmt[m.end():]))
    return out


def main():
    rng = random.Random(SEED)
    rows, checks = [], {}
    outdir = E / 'bank50'
    for td in sorted((E51 / 'bank').glob('task_*')):
        task = td.name
        src = (td / 'identity.lean').read_text()
        abbrevs = dict(re.findall(r'^abbrev (\w+) :=\s*(.+)$', src, re.M))
        cs, items = parse(src)
        tg = targets(cs, items)
        off = rng.randrange(len(tg)) if tg else 0
        order = tg[off:] + tg[:off]
        conds = {'identity': (src, dict(kind='identity'))}
        # W / CW
        n = 0
        for thm_it, o in order:
            g = guard_for(o['bind'], abbrevs)
            if not g or n >= MAXPER: continue
            x, key = g
            restr, true_ = (s.format(x=x) for s in GUARD[key])
            for cond, gtxt, lab in ((f'weak_{n}', restr, 1), (f'ctrlweak_{n}', true_, 0)):
                c2 = list(cs); c2[o['i']] = replace_stmt(cs, o, f'({gtxt}) → ({o["stmt"]})')
                conds[cond] = ('\n\n'.join(c2) + '\n', dict(kind='guard', target=o['name'], guard=gtxt, label=lab))
            n += 1
        # D / CD
        n = 0
        for thm_it, o in order:
            if n >= MAXPER: break
            r = drop(cs, items, thm_it, o)
            if r is None: continue
            conds[f'drop_{n}'] = ('\n\n'.join(r) + '\n', dict(kind='drop', target=o['name'], theorem=thm_it['name'], label=1))
            n += 1
        pdefs = {it['name']: it for it in items if it['kind'] == 'pdef'}
        bundles = [it for it in items if it['kind'] == 'thm' and re.fullmatch(r'(q\d+)(\s+.*)?', it['stmt'].strip())
                   and pdefs.get(it['stmt'].split()[0]) and is_bundle(pdefs[it['stmt'].split()[0]]['stmt'])]
        if bundles:
            b = bundles[0]
            bdef = pdefs[b['stmt'].split()[0]]
            members = re.findall(r'q\d+', bdef['stmt'])
            proved = {it['stmt'].split()[0] for it in items if it['kind'] == 'thm'}
            if all(mm in proved for mm in members):
                c2 = [c for k, c in enumerate(cs) if k != b['i']]
                conds['ctrldrop_0'] = ('\n\n'.join(c2) + '\n', dict(kind='drop_redundant_bundle', theorem=b['name'], members=members, label=0))
        # O / CO candidates (validated by Lean; first validated in seeded order kept, max 2)
        ocands, ecands = [], []
        for thm_it, o in order:
            extra_hyp = len(thm_it['bind']) > len(o['bind']) if thm_it is not o else False
            if extra_hyp: continue  # obligation asserted under extra hypotheses: concrete refutation would be unsound
            for kind, pos, new in over_candidates(o['stmt']):
                ocands.append((o, kind, pos, new))
            for pos, new in equiv_literal(o['stmt']):
                ecands.append((o, pos, new))
        for j, (o, kind, pos, new) in enumerate(ocands[:12]):
            c2 = list(cs); c2[o['i']] = replace_stmt(cs, o, new)
            conds[f'overcand_{j:02}'] = ('\n\n'.join(c2) + '\n', dict(kind='over_candidate', edit=kind, target=o['name'], old_stmt=o['stmt'], new_stmt=new, bind=o['bind'], owner_kind=o['kind'], label=1))
        for j, (o, pos, new) in enumerate(ecands[:6]):
            c2 = list(cs); c2[o['i']] = replace_stmt(cs, o, new)
            conds[f'ctrlovercand_{j:02}'] = ('\n\n'.join(c2) + '\n', dict(kind='equiv_literal_candidate', target=o['name'], old_stmt=o['stmt'], new_stmt=new, bind=o['bind'], owner_kind=o['kind'], label=0))
        (outdir / task).mkdir(parents=True, exist_ok=True)
        for cond, (code, ev) in conds.items():
            p = outdir / task / f'{cond}.lean'
            p.write_text(code)
            rows.append(dict(id=f'{task}__{cond}', task=task, condition=cond, candidate=str(p.relative_to(E)), sha256=sha(code),
                             python=str((td / 'python.py').relative_to(ROOT)), gold=str((td / 'identity.lean').relative_to(ROOT)), evidence=ev))
    (E / 'results').mkdir(exist_ok=True)
    (E / 'results/bank50_proposals.json').write_text(json.dumps(rows, indent=1, ensure_ascii=False) + '\n')
    from collections import Counter
    print(Counter(r['condition'].rstrip('0123456789').rstrip('_') for r in rows))
    print('tasks with weak', len({r['task'] for r in rows if r['condition'].startswith('weak')}),
          'drop', len({r['task'] for r in rows if r['condition'].startswith('drop')}),
          'ctrldrop', len({r['task'] for r in rows if r['condition'].startswith('ctrldrop')}),
          'overcand', len({r['task'] for r in rows if r['condition'].startswith('overcand')}),
          'ctrlovercand', len({r['task'] for r in rows if r['condition'].startswith('ctrlovercand')}))


if __name__ == '__main__':
    main()
