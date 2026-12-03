"""12-02-2026: independent experiment 49 shared paths and lexical helpers."""
from pathlib import Path
import hashlib, json, re
EXP = Path(__file__).resolve().parents[1]
ROOT = EXP.parents[1]
PACKET = next((ROOT/'experiments').glob('09*'))/'rating_task_packet/main_rating_task'
CJ = Path('/lfs/skampere1/0/brando9/at3859/work_E80/cert-judge')
VB = Path('/lfs/skampere1/0/brando9/veribench')
REV = 'be287d9bb2f7bd35ba6db1b8735c9ba10d00eade'
ENV = Path('/lfs/skampere1/0/brando9/cj_e43_lean_project')
SEED = 20261202

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def dump(p, obj):
    Path(p).parent.mkdir(parents=True, exist_ok=True)
    Path(p).write_text(json.dumps(obj, indent=2, sort_keys=True, allow_nan=False)+'\n')
def strip_lean(s):
    """Remove nested comments and strings while preserving newlines/token boundaries."""
    out=[]; i=0; depth=0; string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; out.extend('  '); i+=2
            elif s.startswith('-/',i): depth-=1; out.extend('  '); i+=2
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif string:
            if s[i]=='\\': out.extend('  '); i+=2
            elif s[i]=='"': string=False; out.append(' '); i+=1
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif s.startswith('/-',i): depth=1; out.extend('  '); i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i); j=len(s) if j<0 else j; out.extend(' '*(j-i)); i=j
        elif s[i]=='"': string=True; out.append(' '); i+=1
        else: out.append(s[i]); i+=1
    return ''.join(out)
def banned(s): return sorted(set(re.findall(r'(?<![\w\u00ab])(sorry|admit|axiom|native_decide)(?![\w\u00bb])',strip_lean(s))))
def thms(s): return len(re.findall(r'\b(?:theorem|lemma)\s+',strip_lean(s)))
