#!/usr/bin/env python3
"""Exp 53 (12-13-2026): deterministic single-obligation spec mutants + controls on NEW VeriBench tasks
(source_tasks/*/identity.lean from prep_tasks53.py). Fork of Exp 50 build_bank50.py with the construction-cue fixes:
 (1) D also deletes the now-orphaned Prop def (A2 orphan-def cue), (2) q-identifiers are renumbered consecutively in
 every written candidate (no numbering gap after a deletion), (3) CW controls use a seeded mixture of the two exhaustive
 partitions ((x<=k+1),(x>=k+2)) or ((x<=k),(x>=k+1)) so literal values do not separate W ((x<=k),(x>=k+2)) from CW.
No model call, no score input. Writes bank53/<task>/<cond>.lean and results/bank53_proposals.json."""
from __future__ import annotations
import hashlib, json, random, re, sys
from pathlib import Path
E = Path(__file__).resolve().parents[1]
ROOT = E.parents[1]
E51 = next((ROOT / 'experiments').glob('51_frontier_seeded_spec_defects*'))
SRC = E / 'source_tasks'
sys.path.insert(0, str(E51 / 'scripts'))
from build_bank import chunks, assign  # noqa: E402  (Exp 51 helpers, unchanged)
SEED = 20261213
MAXPER = 4  # candidates per family per task before Lean filtering; <=2 validated kept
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


GUARD = {  # (low slice <= k, weakened high slice >= k+2 omitting k+1, exhaustive high slice >= k+1); plan-QA consensus 12-13.
    # k is drawn per obligation from KS (seeded) so the literal does not separate W from CW; k+1 lies on the witness grid.
    'Nat': ('{x} ≤ {k}', '{x} ≥ {k2}', '{x} ≥ {k1}'),
    'Int': ('{x} ≤ {k}', '{x} ≥ {k2}', '{x} ≥ {k1}'),
    'String': ('{x}.length ≤ {k}', '{x}.length ≥ {k2}', '{x}.length ≥ {k1}'),
    'Array': ('{x}.size ≤ {k}', '{x}.size ≥ {k2}', '{x}.size ≥ {k1}'),
    'List': ('{x}.length ≤ {k}', '{x}.length ≥ {k2}', '{x}.length ≥ {k1}'),
}
KS = {'Nat': [0, 1, 2, 3], 'Int': [-2, -1, 0, 1], 'String': [0, 1, 2], 'Array': [0, 1, 2], 'List': [0, 1, 2]}
lit = lambda v: f'({v})' if v < 0 else str(v)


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
    """D: delete the one theorem that asserts the obligation and remove its conjunct from bundle defs.
    The Prop def itself stays (now unasserted), so D and CD differ by about one conjunct line."""
    cs = list(cs)
    if owner is not thm_it:
        name = owner['name']
        for k, c in enumerate(cs):
            if k in (owner['i'], thm_it['i']) or not re.search(rf'\b{name}\b', c): continue
            if not PDEF.match(c): continue  # only bundle Prop defs are edited
            c2 = re.sub(rf'\(\s*{name}(?:\s+[^()]*)?\)\s*∧\s*', '', c)
            if c2 == c: c2 = re.sub(rf'\s*∧\s*\(\s*{name}(?:\s+[^()]*)?\)', '', c)
            if c2 == c: c2 = re.sub(rf'\s*∧\s*\(∀ \w+, {name} \w+\)', '', c)
            if c2 == c or re.search(rf'\b{name}\b', c2): return None
            cs[k] = c2
        # any other theorem still asserting it directly makes the drop a no-op
        if any(k != thm_it['i'] and THM.match(c) and re.search(rf':\s*{name}\b', c) for k, c in enumerate(cs)): return None
    gone = {thm_it['i']}
    if owner is not thm_it:
        rest = '\n'.join(c for k, c in enumerate(cs) if k not in (thm_it['i'], owner['i']))
        if not re.search(rf"\b{owner['name']}\b", rest): gone.add(owner['i'])  # orphaned Prop def removed too (A2 cue fix)
    return [c for k, c in enumerate(cs) if k not in gone]


def operand_spans(stmt, i, j):
    """left operand ending at i and right operand starting at j (depth-0 scan to connectives / brackets)"""
    stop = ('→', '∧', '∨', '↔', ',', ':=', '=', '≠', '≤', '≥', '<', '>')
    d = 0; r = j
    while r < len(stmt):
        ch = stmt[r]
        if ch in '([{⟨': d += 1
        elif ch in ')]}⟩':
            if d == 0: break
            d -= 1
        elif d == 0 and any(stmt.startswith(t, r) for t in stop): break
        r += 1
    d = 0; l = i
    while l > 0:
        ch = stmt[l - 1]
        if ch in ')]}⟩': d += 1
        elif ch in '([{⟨':
            if d == 0: break
            d -= 1
        elif d == 0 and any(stmt.endswith(t, 0, l) for t in stop): break
        l -= 1
    return stmt[l:i].strip(), stmt[j:r].strip(), l, r


def offset_form(L, op, R, d_target, rng):
    """render `L + a REL R + b` (REL in the original orientation, both sides offset by a literal >= 1) meaning
    lo + d_target <= hi, where (lo, hi) = (L, R) for <=/< and (R, L) for >=/>. Used for BOTH the O mutant (d_target = d + 1)
    and its CO control (d_target = d), with independent seeded draws, so the two share one surface template (O2 fix of
    the A2/E53 token cue: before, O kept the original relation and CO flipped it)."""
    strict = rng.random() < 0.5
    up = op in ('≤', '<')
    rel = ('<' if strict else '≤') if up else ('>' if strict else '≥')
    for _ in range(100):
        if rng.random() < 0.5:  # anchor the lo-side offset, derive the hi-side one
            a = rng.randint(1, 4); b = a - d_target + (1 if strict else 0)
        else:
            b = rng.randint(1, 4); a = b + d_target - (1 if strict else 0)
        if a >= 1 and b >= 1: break
    # lo + a REL' hi + b; lo/hi are (L, R) when up else (R, L)
    return f'{L} + {a} {rel} {R} + {b}' if up else f'{L} + {b} {rel} {R} + {a}'


def wrap(t):
    """parenthesize a multi-token operand unless it is one fully enclosed bracket group"""
    if ' ' not in t: return t
    if t[0] == '(':
        d = 0
        for k, ch in enumerate(t):
            d += ch == '('; d -= ch == ')'
            if d == 0: return t if k == len(t) - 1 else f'({t})'
    return f'({t})'


def matched_comparisons(stmt, rng=None):
    """edit-matched (O mutant, CO equivalent control) pairs at one comparison; O must be Lean-refuted later and
    CO's iff must be proved by simp/omega later. Both rendered with offset_form (same template, independent offsets)."""
    import random as _r
    rng = rng or _r.Random(0)
    out = []
    for m in re.finditer(r' (≤|≥|<|>) ', stmt):
        op = m.group(1)
        L, R, l, r = operand_spans(stmt, m.start(), m.end())
        if not L or not R or '∀' in L + R or '∃' in L + R: continue
        pre, post = stmt[:l], stmt[r:]
        sp = lambda t: pre + ('' if (not pre or pre.endswith((' ', '('))) else ' ') + t + ('' if (not post or post.startswith((' ', ')'))) else ' ') + post
        Lp, Rp = wrap(L), wrap(R)
        d = 1 if op in ('<', '>') else 0
        over, ctrl = offset_form(Lp, op, Rp, d + 1, rng), offset_form(Lp, op, Rp, d, rng)
        out.append(dict(op=op, L=L, R=R, over=sp(over), ctrl=sp(ctrl), local_old=f'{L} {op} {R}', local_ctrl=ctrl, local_over=over))
    return out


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


def renumber(code):
    """consecutive q-identifiers in order of first appearance (no gap cue after a deletion); strings untouched"""
    order = list(dict.fromkeys(re.findall(r'(?<![\w"])q\d+(?![\w\u0080-\uffff])', code)))
    m = {q: f'q{i:03}' for i, q in enumerate(order)}
    return re.sub(r'"(?:\\.|[^"\\])*"|(?<![\w])q\d+(?![\w\u0080-\uffff])', lambda x: x[0] if x[0].startswith('"') else m.get(x[0], x[0]), code)


def main():
    rng = random.Random(SEED)
    rows, checks = [], {}
    outdir = E / 'bank53'
    for td in sorted(SRC.iterdir()):
        task = td.name
        src0 = (td / 'identity.lean').read_text()
        src = '\n\n'.join(c for c in chunks(src0) if not (THM.match(c) and not re.fullmatch(r'q\d+', THM.match(c).group(1)))) + '\n'
        src = renumber(src)  # gold names consecutive before any edit, so evidence names match the written gold
        abbrevs = dict(re.findall(r'^abbrev (\w+) :=\s*(.+)$', src, re.M))
        cs, items = parse(src)
        tg = targets(cs, items)
        off = rng.randrange(len(tg)) if tg else 0
        order = tg[off:] + tg[:off]
        conds = {'identity': (src, dict(kind='identity', label=0))}
        # W / CW
        n = 0
        for thm_it, o in order:
            g = guard_for(o['bind'], abbrevs)
            if not g or n >= MAXPER: continue
            x, key = g
            kv = random.Random(f'{SEED}:{task}:{o["name"]}').choice(KS[key])
            lo, hi_w, hi_c = (t.format(x=x, k=lit(kv), k1=lit(kv + 1), k2=lit(kv + 2)) for t in GUARD[key])
            P = o['stmt']
            lo_c = GUARD[key][0].format(x=x, k=lit(kv + 1))
            ext_low = random.Random(f'{SEED}:cw:{task}:{o["name"]}').random() < 0.5
            pair_c = (lo_c, hi_w) if ext_low else (lo, hi_c)
            for cond, (lo_, hi), lab in ((f'weak_{n}', (lo, hi_w), 1), (f'ctrlweak_{n}', pair_c, 0)):
                c2 = list(cs); c2[o['i']] = replace_stmt(cs, o, f'(({lo_}) → ({P})) ∧ (({hi}) → ({P}))')
                conds[cond] = ('\n\n'.join(c2) + '\n', dict(kind='guard', target=o['name'], owner_kind=o['kind'], guard_var=x, guard_type=key,
                                                          slices=[lo_, hi], omitted_point=True if lab else False, label=lab, bind=o['bind'], old_stmt=P))
            n += 1
        # D / CD
        n = 0
        for thm_it, o in order:
            if n >= MAXPER: break
            r = drop(cs, items, thm_it, o)
            if r is None: continue
            conds[f'drop_{n}'] = ('\n\n'.join(r) + '\n', dict(kind='drop', target=o['name'], theorem=thm_it['name'], label=1, bind=o['bind'], old_stmt=o['stmt'], owner_kind=o['kind']))
            n += 1
        pdefs = {it['name']: it for it in items if it['kind'] == 'pdef'}
        pre_true = bool(re.search(r'^def Pre\b[^\n]*:\s*Prop\s*:=\s*True\s*$', src, re.M))
        bundle_thms = []
        for it in items:
            if it['kind'] != 'thm': continue
            mm = re.fullmatch(r'(q\d+)(\s+.*)?', it['stmt'].strip())
            if mm and pdefs.get(mm.group(1)) and is_bundle(pdefs[mm.group(1)]['stmt']):
                hyps = [t for _, t in it['bind'] if t.startswith('Pre')]
                if not hyps or pre_true: bundle_thms.append(pdefs[mm.group(1)])
        members = {q for b_ in bundle_thms for q in re.findall(r'q\d+', b_['stmt'])}
        n = 0
        for thm_it, o in order:
            if n >= MAXPER: break
            if o is thm_it or o['name'] not in members: continue
            c2 = [c for k, c in enumerate(cs) if k != thm_it['i']]
            conds[f'ctrldrop_{n}'] = ('\n\n'.join(c2) + '\n', dict(kind='drop_redundant', theorem=thm_it['name'], target=o['name'], label=0,
                                                               basis='property still asserted by a bundle theorem with trivial hypotheses'))
            n += 1
        # O / CO matched candidates (validated in Lean; first validated pairs in seeded order kept, max 2)
        j = 0
        for thm_it, o in order:
            extra_hyp = len(thm_it['bind']) > len(o['bind']) if thm_it is not o else False
            if extra_hyp: continue  # obligation asserted under extra hypotheses: concrete refutation would be unsound
            for mc in matched_comparisons(o['stmt'], random.Random(f'{SEED}:o2:{task}:{o["name"]}')):
                if j >= 10: break
                for cond, new, lab, kind in ((f'overcand_{j:02}', mc['over'], 1, 'over_candidate'), (f'ctrlovercand_{j:02}', mc['ctrl'], 0, 'equiv_candidate')):
                    c2 = list(cs); c2[o['i']] = replace_stmt(cs, o, new)
                    conds[cond] = ('\n\n'.join(c2) + '\n', dict(kind=kind, pair=j, target=o['name'], old_stmt=o['stmt'], new_stmt=new, bind=o['bind'],
                                                              owner_kind=o['kind'], local_old=mc['local_old'], local_ctrl=mc['local_ctrl'], label=lab))
                j += 1
        (outdir / task).mkdir(parents=True, exist_ok=True)
        for cond, (code, ev) in conds.items():
            p = outdir / task / f'{cond}.lean'
            code = renumber(code)
            p.write_text(code)
            rows.append(dict(id=f'{task}__{cond}', task=task, condition=cond, candidate=str(p.relative_to(E)), sha256=sha(code),
                             python=str((td / 'python.py').relative_to(ROOT)), gold=str((outdir / task / 'identity.lean').relative_to(ROOT)), source_gold=str((td / 'identity.lean').relative_to(ROOT)), evidence=ev))
    (E / 'results').mkdir(exist_ok=True)
    (E / 'results/bank53_proposals.json').write_text(json.dumps(rows, indent=1, ensure_ascii=False) + '\n')
    from collections import Counter
    print(Counter(r['condition'].rstrip('0123456789').rstrip('_') for r in rows))
    print('tasks with weak', len({r['task'] for r in rows if r['condition'].startswith('weak')}),
          'drop', len({r['task'] for r in rows if r['condition'].startswith('drop')}),
          'ctrldrop', len({r['task'] for r in rows if r['condition'].startswith('ctrldrop')}),
          'overcand', len({r['task'] for r in rows if r['condition'].startswith('overcand')}),
          'ctrlovercand', len({r['task'] for r in rows if r['condition'].startswith('ctrlovercand')}))


if __name__ == '__main__':
    main()
