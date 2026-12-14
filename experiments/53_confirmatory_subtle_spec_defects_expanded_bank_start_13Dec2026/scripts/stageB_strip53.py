#!/usr/bin/env python3
"""Exp 53 Stage B (exploratory, descriptive): code-body-blind M0s strings for the 71 already-judged Exp 50 Amendment 02
items. Every non-Prop executable `def` (main function, *Imp / *_imp twins, helpers, private defs) is replaced by an
`opaque` signature stub (same name and type, so no name is unbound); non-q helper theorems/lemmas (e.g. private
*_eq_foldl lemmas) are removed; Prop defs, Pre, theorems q###, structures and namespaces are kept verbatim. No Python.
Writes results/stageB_m0s_bank.json (id, task, family, label, m0s_text, sha256). Plan QA 12-13-2026 v2 round: both
reviewers RUN after this stripping + parser check + frozen paired script."""
import hashlib, json, re, sys
from pathlib import Path
E = Path(__file__).resolve().parents[1]; ROOT = E.parents[1]
TOP = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(def|theorem|lemma|abbrev|instance|structure|inductive|class|opaque|axiom|namespace|end|open|import|section|set_option|variable|universe|#\w+)\b', re.M)


def split_top(src):
    idx = [m.start() for m in TOP.finditer(src)]
    if not idx or idx[0] != 0: idx = [0] + idx
    return [src[a:b] for a, b in zip(idx, idx[1:] + [len(src)])]


def header_sig(chunk):
    """signature text before the body: up to ':=' / ' where' / a line starting with '|' at bracket depth 0"""
    d = 0; i = 0
    while i < len(chunk):
        ch = chunk[i]
        if ch in '([{⟨': d += 1
        elif ch in ')]}⟩': d -= 1
        elif d == 0:
            if chunk.startswith(':=', i) or chunk.startswith(' where', i) or (ch == '\n' and chunk[i + 1:].lstrip(' ').startswith('|')): break
        i += 1
    return chunk[:i].rstrip()


def top_colon_type(sig):
    d = 0; pos = -1
    for i, ch in enumerate(sig):
        if ch in '([{⟨': d += 1
        elif ch in ')]}⟩': d -= 1
        elif ch == ':' and d == 0 and not sig.startswith(':=', i): pos = i
    return pos


def strip(src):
    out, n_stub, n_drop = [], 0, 0
    for c in split_top(src):
        m = TOP.match(c); kw = m.group(1) if m else None
        if kw in ('def', 'abbrev', 'instance', 'opaque'):
            sig = header_sig(c); pos = top_colon_type(sig)
            rtype = sig[pos + 1:].strip() if pos >= 0 else ''
            if re.fullmatch(r'Prop', rtype) or kw == 'opaque':
                out.append(c); continue
            if kw == 'instance':
                out.append(c); continue
            name_part = re.sub(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:def|abbrev)\s+', '', sig[:pos] if pos >= 0 else sig)
            if pos < 0:  # no explicit type: in this bank these are type aliases (abbrev Heap := List Nat); keep verbatim
                out.append(c); continue
            out.append(f'opaque {" ".join(name_part.split())} : {" ".join(rtype.split())}\n\n'); n_stub += 1
        elif kw in ('theorem', 'lemma'):
            nm = re.match(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)*(?:theorem|lemma)\s+(\S+)', c)
            if nm and re.fullmatch(r'q\d+', nm.group(1)): out.append(c)
            else: n_drop += 1
        else:
            out.append(c)
    txt = ''.join(out)
    txt = re.sub(r'\n{3,}', '\n\n', txt)
    return txt, n_stub, n_drop


if __name__ == '__main__':
    bank = json.loads(next((ROOT / 'experiments').glob('50_validate_frontier*')).joinpath('results/bank50_frozen.json').read_text())
    rows = []
    for it in bank:
        t, ns, nd = strip(it['candidate_text'])
        rows.append(dict(id=it['id'], task=it['task'], family=it['family'], label=it['label'], condition=it['condition'], m0s_text=t,
                         sha256=hashlib.sha256(t.encode()).hexdigest(), n_stubbed=ns, n_dropped=nd, source_sha256=it['sha256']))
    (E / 'results/stageB_m0s_bank.json').write_text(json.dumps(rows, indent=1, ensure_ascii=False) + '\n')
    leak = [r['id'] for r in rows if re.search(r'^\s*(if |match |let |for |return |Id\.run|\| )', r['m0s_text'], re.M)]
    print(len(rows), 'items; stubs', sum(r['n_stubbed'] for r in rows), 'dropped', sum(r['n_dropped'] for r in rows), 'possible body leaks', len(leak), leak[:5])
