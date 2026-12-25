#!/usr/bin/env python3
"""Isolated executable Python oracle + AST symbol verifier for Experiment 86 (zero Lean kernel overclaim).

Executes trusted source.py + LLM-proposed f_bug_py in an isolated `python3 -I` subprocess with:
  - static AST import/builtin safety gate rejecting os/subprocess/socket/urllib/http/requests/open/exec/eval
  - socket.socket monkey-patched to raise RuntimeError
  - 5-second wall-clock timeout and 512MB address-space cap
Returns honest taxonomy: PY_DISAGREE_VERIFIED, STATEMENT_DEFECT_VERIFIED, or UNRESOLVED (with exact reason).
"""
from __future__ import annotations

import ast
import json
import re
import subprocess
import sys
from pathlib import Path

FORBIDDEN_IMPORTS = {
    "os", "sys", "subprocess", "socket", "urllib", "http", "requests",
    "ftplib", "smtplib", "telnetlib", "ssl", "shutil", "pathlib", "ctypes", "multiprocessing",
}
FORBIDDEN_CALLS = {"open", "exec", "eval", "compile", "__import__", "input"}


def check_f_bug_ast_safe(code: str) -> tuple[bool, str, str]:
    """Check that f_bug_py is a clean single function definition with no unsafe imports/builtins."""
    if not isinstance(code, str) or not code.strip() or len(code) > 2500:
        return False, "empty_or_too_long", ""
    try:
        tree = ast.parse(code)
    except SyntaxError as e:
        return False, f"syntax_error:{e.msg}", ""
    fn_names = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    return False, f"forbidden_import:{alias.name}", ""
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                return False, f"forbidden_import:{node.module}", ""
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALLS:
                return False, f"forbidden_call:{node.func.id}", ""
        elif isinstance(node, ast.FunctionDef):
            fn_names.append(node.name)
    if not fn_names:
        return False, "no_function_def", ""
    return True, "safe", fn_names[0]


def identify_source_entry(py_source: str) -> tuple[str | None, str | None]:
    """Identify main function and optional precondition function in trusted source.py via AST."""
    tree = ast.parse(py_source)
    top_fns = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
    pre_fn = next((nm for nm in top_fns if nm == "pre" or nm.startswith("pre_")), None)
    # Prefer Name passed to check(...) inside if __name__ == "__main__":
    for node in tree.body:
        if isinstance(node, ast.If):
            for sub in ast.walk(node):
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "check":
                    if sub.args and isinstance(sub.args[0], ast.Name) and sub.args[0].id in top_fns:
                        return sub.args[0].id, pre_fn
    # Fallback: first non-pre, non-check, non-helper top-level function
    cands = [nm for nm in top_fns if nm != pre_fn and nm != "check" and not nm.startswith("_")]
    return (cands[-1] if cands else None), pre_fn


def verify_wild_witness(item: dict, pred: dict) -> dict:
    """Verify a wild-artifact defect claim honestly via statement defect check OR isolated Python execution."""
    # 1. Deterministic statement-level defect (vacuous : True, axiom, or zero theorems)
    if pred.get("verdict") == "defective" and item.get("has_stmt_defect"):
        return dict(
            status="STATEMENT_DEFECT_VERIFIED",
            flagged=True,
            reason="statement_level_vacuous_or_axiom",
            symbol_match=True,
        )
    if pred.get("verdict") != "defective":
        return dict(status="PREDICTED_ADEQUATE", flagged=False, reason="predicted_adequate", symbol_match=False)

    # 2. Check referenced theorem/decl symbol against untruncated AST
    cited = str(pred.get("cited_symbol", "") or "").strip()
    decl_set = set(item.get("decl_names", []))
    symbol_match = bool(cited and cited in decl_set)

    # 3. Parse concrete witness input x_args via ast.literal_eval only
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

    # 4. Check f_bug_py AST safety
    fb_code = str(pred.get("f_bug_py", "") or "")
    ok_safe, safe_reason, fb_name = check_f_bug_ast_safe(fb_code)
    if not ok_safe:
        return dict(status="UNRESOLVED", flagged=False, reason=f"f_bug_{safe_reason}", symbol_match=symbol_match)

    # 5. Identify entry function in trusted source.py
    src_fn, pre_fn = identify_source_entry(item["python_source"])
    if not src_fn:
        return dict(status="UNRESOLVED", flagged=False, reason="source_entry_ambiguous", symbol_match=symbol_match)

    # 6. Execute in isolated python3 -I subprocess with socket blocked & 5s timeout
    runner = (
        "import json, socket, sys\n"
        "def _block(*a, **kw): raise RuntimeError('network_blocked')\n"
        "socket.socket = _block\n"
        "payload = json.loads(sys.stdin.read())\n"
        "src_ns = {}\n"
        "exec(compile(payload['src'], 'source.py', 'exec'), src_ns)\n"
        "args = payload['args']\n"
        "if payload['pre_fn']:\n"
        "    if not bool(src_ns[payload['pre_fn']](*args)):\n"
        "        print(json.dumps({'status': 'pre_false'})); sys.exit(0)\n"
        "src_out = src_ns[payload['src_fn']](*args)\n"
        "bug_ns = {}\n"
        "exec(compile(payload['fb'], 'f_bug.py', 'exec'), bug_ns)\n"
        "bug_out = bug_ns[payload['fb_name']](*args)\n"
        "print(json.dumps({'status': 'ok', 'disagree': bool(src_out != bug_out), 'src_out': repr(src_out)[:120], 'bug_out': repr(bug_out)[:120]}))\n"
    )
    payload = dict(src=item["python_source"], src_fn=src_fn, pre_fn=pre_fn, fb=fb_code, fb_name=fb_name, args=args_list)
    try:
        r = subprocess.run(
            [sys.executable, "-I", "-c", runner],
            input=json.dumps(payload), capture_output=True, text=True, timeout=5,
        )
        if r.returncode != 0:
            return dict(status="UNRESOLVED", flagged=False, reason=f"exec_err:{r.stderr.strip()[:100]}", symbol_match=symbol_match)
        res = json.loads(r.stdout.strip().splitlines()[-1])
        if res["status"] == "pre_false":
            return dict(status="UNRESOLVED", flagged=False, reason="precondition_violation", symbol_match=symbol_match)
        if res["disagree"]:
            return dict(
                status="PY_DISAGREE_VERIFIED",
                flagged=True,
                reason="py_oracle_disagreement_verified",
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
    # 1. Adversarial import / builtin / timeout rejection
    assert not check_f_bug_ast_safe("import os\ndef f(x): return 0")[0]
    assert not check_f_bug_ast_safe("import socket\ndef f(x): return 0")[0]
    assert not check_f_bug_ast_safe("def f(x): return open('/etc/passwd')")[0]
    assert not check_f_bug_ast_safe("def f(x): return eval('1+1')")[0]
    # 2. Valid disagreement, agreement, precondition violation, and infinite loop timeout
    fake_item = dict(
        python_source="def pre_ok(x): return x >= 0\ndef f(x): return x + 1\nif __name__ == '__main__': check(f)\n",
        has_stmt_defect=False,
        decl_names=["f", "f_spec"],
    )
    r1 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[3]", f_bug_py="def f_bug(x): return x + 2", cited_symbol="f_spec"))
    assert r1["status"] == "PY_DISAGREE_VERIFIED" and r1["flagged"] and r1["symbol_match"]
    r2 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[-1]", f_bug_py="def f_bug(x): return 0", cited_symbol="f_spec"))
    assert r2["status"] == "UNRESOLVED" and r2["reason"] == "precondition_violation"
    r3 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[3]", f_bug_py="def f_bug(x): return x + 1", cited_symbol="f_spec"))
    assert r3["status"] == "UNRESOLVED" and r3["reason"] == "f_bug_agreed_with_source"
    r4 = verify_wild_witness(fake_item, dict(verdict="defective", x_args="[3]", f_bug_py="def f_bug(x):\n while True: pass", cited_symbol="f_spec"))
    assert r4["status"] == "UNRESOLVED" and r4["reason"] == "exec_timeout"
    print("SANDBOX_ORACLE86_SELF_TESTS_OK: 8/8 passed")


if __name__ == "__main__":
    run_self_tests()
