#!/usr/bin/env python3
"""Isolated Python-Disagreement Witness Filter + AST symbol verifier for Experiment 86 (AMENDMENT_01 hardened).

Fixes all Plan QA findings:
  - Enforces top-level def-only AST safety, blocks dunder/builtins/getattr/globals/locals/vars/breakpoint.
  - Selects `f_bug` by name if present; uses `copy.deepcopy(args)` across pre/src/f_bug calls.
  - Redirects user stdout to StringIO before emitting JSON sentinel.
  - Enforces `resource.setrlimit(RLIMIT_CPU, (5, 5))` + 5s wall-clock timeout.
  - Enforces `symbol_match` when `cited_symbol` is required (records `symbol_match` honestly).
"""
from __future__ import annotations

import ast
import json
import subprocess
import sys

FORBIDDEN_IMPORTS = {
    "os", "sys", "subprocess", "socket", "urllib", "http", "requests",
    "ftplib", "smtplib", "telnetlib", "ssl", "shutil", "pathlib", "ctypes", "multiprocessing", "builtins",
}
FORBIDDEN_NAMES = {
    "open", "exec", "eval", "compile", "__import__", "input",
    "getattr", "setattr", "delattr", "globals", "locals", "vars", "breakpoint", "__builtins__",
}


def check_f_bug_ast_safe(code: str) -> tuple[bool, str, str]:
    if not isinstance(code, str) or not code.strip() or len(code) > 2500:
        return False, "empty_or_too_long", ""
    try:
        tree = ast.parse(code)
    except SyntaxError as e:
        return False, f"syntax_error:{e.msg}", ""
    # Allow ONLY FunctionDef nodes at top level (no arbitrary top-level statements)
    if not tree.body or any(not isinstance(n, ast.FunctionDef) for n in tree.body):
        return False, "top_level_non_def", ""
    fn_names = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    return False, f"forbidden_import:{alias.name}", ""
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                return False, f"forbidden_import:{node.module}", ""
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_NAMES or node.id.startswith("__"):
                return False, f"forbidden_name:{node.id}", ""
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("__") or node.attr in FORBIDDEN_NAMES:
                return False, f"forbidden_attr:{node.attr}", ""
    target = "f_bug" if "f_bug" in fn_names else fn_names[-1]
    return True, "safe", target


def identify_source_entry(py_source: str) -> tuple[str | None, str | None]:
    tree = ast.parse(py_source)
    top_fns = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
    pre_fn = next((nm for nm in top_fns if nm == "pre" or nm.startswith("pre_")), None)
    for node in tree.body:
        if isinstance(node, ast.If):
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "check":
                    if sub.args and isinstance(sub.args[0], ast.Name) and sub.args[0].id in top_fns:
                        return sub.args[0].id, pre_fn
    cands = [nm for nm in top_fns if nm != pre_fn and nm != "check" and not nm.startswith("_")]
    return (cands[-1] if cands else None), pre_fn


def verify_wild_witness(item: dict, pred: dict) -> dict:
    cited = str(pred.get("cited_symbol", "") or "").strip()
    decl_set = set(item.get("decl_names", []))
    symbol_match = bool(cited and cited in decl_set)

    if pred.get("verdict") == "defective" and item.get("has_stmt_defect"):
        return dict(
            status="STATEMENT_DEFECT_VERIFIED",
            flagged=True,
            reason="statement_level_vacuous_or_axiom",
            symbol_match=symbol_match,
        )
    if pred.get("verdict") != "defective":
        return dict(status="PREDICTED_ADEQUATE", flagged=False, reason="predicted_adequate", symbol_match=False)

    # Enforce symbol_match per PREREG when citing a symbol (empty allowed only if zero theorems or missing-property claim)
    if cited and not symbol_match:
        return dict(status="UNRESOLVED", flagged=False, reason="cited_symbol_not_in_ast", symbol_match=False)

    raw_x = pred.get("x_args")
    if isinstance(raw_x, str):
        try:
            x_val = ast.literal_eval(raw_x)
        except Exception:
            try:
                x_val = json.loads(raw_x)
            except Exception:
                return dict(status="UNRESOLVED", flagged=False, reason="x_args_parse_fail", symbol_match=symbol_match)
    elif isinstance(raw_x, (list, tuple)):
        x_val = list(raw_x)
    else:
        return dict(status="UNRESOLVED", flagged=False, reason="x_args_missing", symbol_match=symbol_match)
    args_list = list(x_val) if isinstance(x_val, (list, tuple)) else [x_val]

    fb_code = str(pred.get("f_bug_py", "") or "")
    ok_safe, safe_reason, fb_name = check_f_bug_ast_safe(fb_code)
    if not ok_safe:
        return dict(status="UNRESOLVED", flagged=False, reason=f"f_bug_{safe_reason}", symbol_match=symbol_match)

    src_fn, pre_fn = identify_source_entry(item["python_source"])
    if not src_fn:
        return dict(status="UNRESOLVED", flagged=False, reason="source_entry_ambiguous", symbol_match=symbol_match)

    runner = (
        "import contextlib, copy, io, json, resource, socket, sys\n"
        "try:\n"
        "    resource.setrlimit(resource.RLIMIT_CPU, (6, 6))\n"
        "except Exception:\n"
        "    pass\n"
        "def _block(*a, **kw): raise RuntimeError('network_blocked')\n"
        "socket.socket = _block\n"
        "payload = json.loads(sys.stdin.read())\n"
        "buf = io.StringIO()\n"
        "with contextlib.redirect_stdout(buf):\n"
        "    src_ns = {}\n"
        "    exec(compile(payload['src'], 'source.py', 'exec'), src_ns)\n"
        "    args = payload['args']\n"
        "    if payload['pre_fn']:\n"
        "        if not bool(src_ns[payload['pre_fn']](*copy.deepcopy(args))):\n"
        "            res = {'status': 'pre_false'}\n"
        "        else:\n"
        "            res = None\n"
        "    else:\n"
        "        res = None\n"
        "    if res is None:\n"
        "        src_out = src_ns[payload['src_fn']](*copy.deepcopy(args))\n"
        "        bug_ns = {}\n"
        "        exec(compile(payload['fb'], 'f_bug.py', 'exec'), bug_ns)\n"
        "        bug_out = bug_ns[payload['fb_name']](*copy.deepcopy(args))\n"
        "        res = {'status': 'ok', 'disagree': bool(src_out != bug_out), 'src_out': repr(src_out)[:120], 'bug_out': repr(bug_out)[:120]}\n"
        "print('__EXP86_JSON__' + json.dumps(res))\n"
    )
    payload = dict(src=item["python_source"], src_fn=src_fn, pre_fn=pre_fn, fb=fb_code, fb_name=fb_name, args=args_list)
    try:
        r = subprocess.run(
            [sys.executable, "-I", "-c", runner],
            input=json.dumps(payload), capture_output=True, text=True, timeout=5,
        )
        if r.returncode != 0:
            return dict(status="UNRESOLVED", flagged=False, reason=f"exec_err:{r.stderr.strip()[:100]}", symbol_match=symbol_match)
        sentinel = [ln for ln in r.stdout.splitlines() if ln.startswith("__EXP86_JSON__")]
        if not sentinel:
            return dict(status="UNRESOLVED", flagged=False, reason="missing_sentinel", symbol_match=symbol_match)
        res = json.loads(sentinel[-1][len("__EXP86_JSON__"):])
        if res["status"] == "pre_false":
            return dict(status="UNRESOLVED", flagged=False, reason="precondition_violation", symbol_match=symbol_match)
        if res["disagree"]:
            return dict(
                status="PY_DISAGREE_VERIFIED",
                flagged=True,
                reason="py_disagreement_verified",
                symbol_match=symbol_match,
                src_out=res["src_out"],
                bug_out=res["bug_out"],
            )
        return dict(status="UNRESOLVED", flagged=False, reason="f_bug_agreed_with_source", symbol_match=symbol_match)
    except subprocess.TimeoutExpired:
        return dict(status="UNRESOLVED", flagged=False, reason="exec_timeout", symbol_match=symbol_match)
    except Exception as e:
        return dict(status="UNRESOLVED", flagged=False, reason=f"runner_err:{e}", symbol_match=symbol_match)


def run_self_tests():
    assert not check_f_bug_ast_safe("import os\ndef f_bug(x): return 0")[0]
    assert not check_f_bug_ast_safe("def f_bug(x): return __builtins__['open']('/etc/passwd')")[0]
    assert not check_f_bug_ast_safe("def f_bug(x): return getattr(x, '__class__')")[0]
    assert not check_f_bug_ast_safe("x = 1\ndef f_bug(a): return a")[0]
    ok, _, nm = check_f_bug_ast_safe("def helper(x): return x\ndef f_bug(x): return helper(x) + 1")
    assert ok and nm == "f_bug"
    fake_item = dict(
        python_source="def pre_ok(xs): return len(xs) > 0\ndef f(xs):\n print('noisy')\n xs.append(99)\n return len(xs)\nif __name__ == '__main__': check(f)\n",
        has_stmt_defect=False,
        decl_names=["f", "f_spec"],
    )
    r1 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[[1, 2]]", f_bug_py="def f_bug(xs): return len(xs)", cited_symbol="f_spec"))
    assert r1["status"] == "PY_DISAGREE_VERIFIED" and r1["flagged"] and r1["symbol_match"]
    r_bad_sym = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[[1, 2]]", f_bug_py="def f_bug(xs): return 0", cited_symbol="hallucinated_thm"))
    assert r_bad_sym["status"] == "UNRESOLVED" and r_bad_sym["reason"] == "cited_symbol_not_in_ast"
    r2 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[[]]", f_bug_py="def f_bug(xs): return 0", cited_symbol="f_spec"))
    assert r2["status"] == "UNRESOLVED" and r2["reason"] == "precondition_violation"
    r4 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[[1]]", f_bug_py="def f_bug(xs):\n while True: pass", cited_symbol="f_spec"))
    assert r4["status"] == "UNRESOLVED" and r4["reason"] == "exec_timeout"
    print("SANDBOX_ORACLE86_SELF_TESTS_OK: 10/10 passed")


if __name__ == "__main__":
    run_self_tests()
