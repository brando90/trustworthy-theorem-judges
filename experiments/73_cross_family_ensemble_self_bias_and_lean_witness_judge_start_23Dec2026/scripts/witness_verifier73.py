#!/usr/bin/env python3
"""Typed, data-only Lean 4.22 witness verification with replayable receipts."""
from __future__ import annotations

import datetime
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

E73 = Path(__file__).resolve().parents[1]
ROOT = E73.parents[1]
RES = E73 / "results"
RECEIPT_JSONL = RES / "witness_verification_receipts73.jsonl"
E70 = ROOT / "experiments/70_real_veribench_crossed_semantic_and_abstention_audit_start_23Dec2026"
E71 = ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026"
MATHLIB_PROJ = ROOT / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/main_rating_task"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXP70_TIMEOUT_SEC = 60
EXP71_TIMEOUT_SEC = 180
MARKER71 = "/-! Exp 71 Lean 4.22 + Mathlib Semantic Verification"
IDENTIFIER_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
STRING_RE = re.compile(r'"(?:[^"\\\n\r]|\\.)*"')
CHAR_RE = re.compile(r"'(?:[^'\\\n\r]|\\.)*'")
NAT_RE = re.compile(r"^[0-9]+$")
INT_RE = re.compile(r"^-?[0-9]+$")
HEX_RE = re.compile(r"^[0-9A-Fa-f]+$")

# Derived only from the frozen S_A/S_B bank cells, never from preds73 files.
E70_CONTROL_WITNESSES = {
    "T1_list_order_01_sorted": "[0]",
    "T1_list_order_02_dedup_adj": "7",
    "T1_list_order_03_filter_thresh": "9",
    "T1_list_order_04_partition_pivot": "8",
    "T2_search_option_01_find_idx": "4",
    "T2_search_option_02_head_or_last": "3 7",
    "T2_search_option_03_argmax_tie": "5",
    "T2_search_option_04_safe_div": "6",
    "T3_state_interval_01_contains": "2 5",
    "T3_state_interval_02_stack_step": "3 7",
    "T3_state_interval_03_bounded_inc": "7",
    "T3_state_interval_04_rle_measure": "3 4",
    "T4_tree_int_string_01_tree_count": "4 8",
    "T4_tree_int_string_02_tree_height": "9",
    "T4_tree_int_string_03_int_clamp": "12",
    "T4_tree_int_string_04_char_prefix_suffix": "'q'",
}

LEAN_VERSION = ""
LEAN_ENV: dict[str, str] = {}
_PREPARED: dict[tuple, dict] = {}


class WitnessSyntaxError(ValueError):
    pass


def sha_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def sha_text(value: str) -> str:
    return sha_bytes(value.encode())


def _outer_pair(text: str, left: str, right: str) -> bool:
    if len(text) < 2 or text[0] != left or text[-1] != right:
        return False
    pairs = {"[": "]", "{": "}", "(": ")"}
    stack: list[str] = []
    quote = ""
    escaped = False
    for index, char in enumerate(text):
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            continue
        if char in ("'", '"'):
            quote = char
        elif char in pairs:
            stack.append(pairs[char])
        elif char in ("]", "}", ")"):
            if not stack or char != stack.pop():
                return False
            if not stack and index != len(text) - 1:
                return False
    return not quote and not escaped and not stack


def split_top_level(text: str, delimiter: str | None) -> list[str]:
    """Split on whitespace (None) or an exact delimiter outside literals/brackets."""
    if "\n" in text or "\r" in text:
        raise WitnessSyntaxError("newlines are not accepted")
    parts: list[str] = []
    start = 0
    index = 0
    stack: list[str] = []
    quote = ""
    escaped = False
    pairs = {"[": "]", "{": "}", "(": ")"}
    while index < len(text):
        char = text[index]
        if quote:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == quote:
                quote = ""
            index += 1
            continue
        if char in ("'", '"'):
            quote = char
            index += 1
            continue
        if text.startswith("--", index) or text.startswith("/-", index) or text.startswith("-/", index):
            raise WitnessSyntaxError("comments are not accepted outside quoted literals")
        if char in ("`", "#", "@", ";"):
            raise WitnessSyntaxError(f"forbidden character outside quoted literals: {char}")
        if not stack and delimiter is not None and text.startswith(delimiter, index):
            part = text[start:index].strip()
            if not part:
                raise WitnessSyntaxError("empty top-level component")
            parts.append(part)
            index += len(delimiter)
            start = index
            continue
        if not stack and delimiter is None and char.isspace():
            part = text[start:index].strip()
            if part:
                parts.append(part)
            index += 1
            while index < len(text) and text[index].isspace():
                index += 1
            start = index
            continue
        if char in pairs:
            stack.append(pairs[char])
        elif char in ("]", "}", ")"):
            if not stack or char != stack.pop():
                raise WitnessSyntaxError("unbalanced brackets")
        index += 1
    if quote or escaped or stack:
        raise WitnessSyntaxError("unterminated literal or bracket")
    part = text[start:].strip()
    if part:
        parts.append(part)
    elif delimiter is not None and parts:
        raise WitnessSyntaxError("empty final component")
    return parts


def _valid_type(type_expr: str) -> bool:
    value = type_expr.strip()
    if IDENTIFIER_RE.match(value):
        return True
    if value.startswith("List "):
        return _valid_type(value[5:])
    if value.startswith("Option "):
        return _valid_type(value[7:])
    if _outer_pair(value, "(", ")"):
        return _valid_type(value[1:-1])
    products = split_top_level(value, "×")
    return len(products) > 1 and all(_valid_type(part) for part in products)


def _binder(name: str, type_expr: str) -> dict:
    if not IDENTIFIER_RE.match(name):
        raise WitnessSyntaxError(f"invalid binder name: {name}")
    if not _valid_type(type_expr):
        raise WitnessSyntaxError(f"unsupported binder type: {type_expr}")
    return {"name": name, "type": type_expr.strip()}


def parse_binder_segment(segment: str) -> list[dict]:
    pieces = split_top_level(segment.strip(), ":")
    if len(pieces) != 2:
        raise WitnessSyntaxError(f"expected one binder type ascription: {segment}")
    names = pieces[0].split()
    if not names:
        raise WitnessSyntaxError("empty binder")
    return [_binder(name, pieces[1]) for name in names]


def parse_binder_groups(text: str) -> list[dict]:
    binders: list[dict] = []
    for token in split_top_level(text.strip(), None):
        if not _outer_pair(token, "(", ")"):
            raise WitnessSyntaxError(f"expected parenthesized binder group: {token}")
        binders.extend(parse_binder_segment(token[1:-1]))
    if not binders:
        raise WitnessSyntaxError("no data binders")
    return binders


def parse_exp70_spec(spec_text: str) -> dict:
    match = re.search(r"theorem\s+prog_spec\s*:\s*(.*?)\s*:=\s*by", spec_text, re.S)
    if not match:
        raise WitnessSyntaxError("prog_spec proposition not found")
    prop = match.group(1).strip()
    if not prop.startswith("∀"):
        raise WitnessSyntaxError("only an explicit universal specification is supported")
    telescope = split_top_level(prop[1:].strip(), ",")
    if len(telescope) != 2:
        raise WitnessSyntaxError("could not isolate the universal binder telescope")
    binders = parse_binder_segment(telescope[0])
    body_parts = split_top_level(telescope[1], "→")
    if len(body_parts) > 2:
        raise WitnessSyntaxError("multiple specification preconditions are not supported")
    return {
        "prop": prop,
        "binders": binders,
        "preconditions": body_parts[:-1],
        "conclusion": body_parts[-1],
    }


def _quoted_literal_ok(value: str, quote: str) -> bool:
    pattern = STRING_RE if quote == '"' else CHAR_RE
    if not pattern.fullmatch(value) or len(value) < 2 or value[0] != quote or value[-1] != quote:
        return False
    inner = value[1:-1]
    index = 0
    while index < len(inner):
        if inner[index] != "\\":
            index += 1
            continue
        index += 1
        if index >= len(inner):
            return False
        escape = inner[index]
        index += 1
        if escape in ("\\", '"', "'", "n", "r", "t"):
            continue
        if escape == "u" and index < len(inner) and inner[index] == "{":
            end = inner.find("}", index + 1)
            if end < 0:
                return False
            digits = inner[index + 1:end]
            if not 1 <= len(digits) <= 6 or not HEX_RE.fullmatch(digits):
                return False
            index = end + 1
            continue
        width = {"x": 2, "u": 4, "U": 8}.get(escape)
        if width is None or index + width > len(inner) or not HEX_RE.fullmatch(inner[index:index + width]):
            return False
        index += width
    return True


def _validate_generic_literal(token: str) -> str:
    value = token.strip()
    if _quoted_literal_ok(value, '"') or _quoted_literal_ok(value, "'"):
        return value
    if value in ("true", "false", "none") or NAT_RE.fullmatch(value):
        return value
    if _outer_pair(value, "(", ")"):
        inner = value[1:-1].strip()
        if INT_RE.fullmatch(inner):
            return f"({inner})"
        return f"({_validate_generic_literal(inner)})"
    if _outer_pair(value, "[", "]"):
        inner = value[1:-1].strip()
        elements = split_top_level(inner, ",") if inner else []
        return "[" + ", ".join(_validate_generic_literal(element) for element in elements) + "]"
    if _outer_pair(value, "{", "}"):
        inner = value[1:-1].strip()
        fields = split_top_level(inner, ",") if inner else []
        if not fields:
            raise WitnessSyntaxError("empty record literals are not supported")
        canonical = []
        for field in fields:
            pieces = split_top_level(field, ":=")
            if len(pieces) != 2 or not IDENTIFIER_RE.match(pieces[0]):
                raise WitnessSyntaxError(f"invalid record field: {field}")
            canonical.append(f"{pieces[0]} := {_validate_generic_literal(pieces[1])}")
        return "{ " + ", ".join(canonical) + " }"
    raise WitnessSyntaxError(f"unsupported data literal: {value}")


def validate_literal(token: str, type_expr: str) -> str:
    value = token.strip()
    expected = type_expr.strip()
    if not _valid_type(expected):
        raise WitnessSyntaxError(f"unsupported binder type: {expected}")
    if expected == "Nat":
        if not NAT_RE.fullmatch(value):
            raise WitnessSyntaxError(f"expected Nat literal, got: {value}")
        return value
    if expected == "Int":
        if NAT_RE.fullmatch(value):
            return value
        if _outer_pair(value, "(", ")") and INT_RE.fullmatch(value[1:-1].strip()):
            return f"({value[1:-1].strip()})"
        raise WitnessSyntaxError(f"expected parenthesized Int literal, got: {value}")
    if expected == "Bool":
        if value not in ("true", "false", "0", "1"):
            raise WitnessSyntaxError(f"expected Bool literal, got: {value}")
        return value
    if expected == "String":
        if not _quoted_literal_ok(value, '"'):
            raise WitnessSyntaxError(f"expected String literal with supported escapes, got: {value}")
        return value
    if expected == "Char":
        if not _quoted_literal_ok(value, "'"):
            raise WitnessSyntaxError(f"expected Char literal with supported escapes, got: {value}")
        return value
    if expected.startswith("List "):
        if not _outer_pair(value, "[", "]"):
            raise WitnessSyntaxError(f"expected list literal, got: {value}")
        element_type = expected[5:].strip()
        inner = value[1:-1].strip()
        elements = split_top_level(inner, ",") if inner else []
        return "[" + ", ".join(validate_literal(element, element_type) for element in elements) + "]"
    if expected.startswith("Option "):
        element_type = expected[7:].strip()
        if value == "none":
            return value
        if _outer_pair(value, "(", ")"):
            inner = value[1:-1].strip()
            if inner.startswith("some "):
                return f"(some {validate_literal(inner[5:], element_type)})"
        raise WitnessSyntaxError(f"expected Option literal, got: {value}")
    products = split_top_level(expected, "×")
    if len(products) > 1:
        if not _outer_pair(value, "(", ")"):
            raise WitnessSyntaxError(f"expected product literal, got: {value}")
        elements = split_top_level(value[1:-1], ",")
        if len(elements) != len(products):
            raise WitnessSyntaxError("product literal arity mismatch")
        return "(" + ", ".join(validate_literal(element, kind) for element, kind in zip(elements, products)) + ")"
    if _outer_pair(expected, "(", ")"):
        return validate_literal(value, expected[1:-1])
    if IDENTIFIER_RE.match(expected):
        if not _outer_pair(value, "{", "}"):
            raise WitnessSyntaxError(f"only record literals are supported for {expected}")
        return _validate_generic_literal(value)
    raise WitnessSyntaxError(f"unsupported literal type: {expected}")


def parse_witness(witness: str, binders: list[dict]) -> dict:
    if not isinstance(witness, str) or not witness.strip():
        raise WitnessSyntaxError("empty witness")
    raw = witness.strip()
    if len(raw) > 220:
        raise WitnessSyntaxError("witness exceeds 220 characters")
    tokens = split_top_level(raw, None)
    if len(tokens) != len(binders):
        raise WitnessSyntaxError(f"witness arity {len(tokens)} != data binder count {len(binders)}")
    canonical = [validate_literal(token, binder["type"]) for token, binder in zip(tokens, binders)]
    return {
        "sanitized_witness": " ".join(tokens),
        "canonical_arguments": canonical,
        "typed_arguments": [f"({value} : {binder['type']})" for value, binder in zip(canonical, binders)],
        "binder_types": [binder["type"] for binder in binders],
    }


def sanitize_witness(witness: str | None) -> str | None:
    if not isinstance(witness, str) or not witness.strip() or len(witness.strip()) > 220:
        return None
    try:
        return " ".join(split_top_level(witness.strip(), None))
    except WitnessSyntaxError:
        return None


def _extract_declaration(source: str, keyword: str, name: str) -> str:
    pattern = re.compile(
        rf"^{re.escape(keyword)}\s+{re.escape(name)}\b.*?(?=^(?:def|theorem|lemma|#print|#eval|end|namespace|section)\b|\Z)",
        re.M | re.S,
    )
    match = pattern.search(source)
    if not match:
        raise WitnessSyntaxError(f"declaration not found: {keyword} {name}")
    return match.group(0).strip()


def _cell_sha(cell: dict) -> str:
    return sha_text(cell["program_text"] + "\n\n--SPEC--\n" + cell["spec_text"])


def prepare_e70(cell: dict) -> dict:
    key = ("exp70", cell["id"])
    if key in _PREPARED:
        return _PREPARED[key]
    parsed = parse_exp70_spec(cell["spec_text"])
    prepared = {
        "source_exp": "exp70",
        "source_id": cell["id"],
        "task_id": cell["task_id"],
        "variant": cell["spec"],
        "binders": parsed["binders"],
        "prop": parsed["prop"],
        "preconditions": parsed["preconditions"],
        "source_scope_key": f"exp70:{cell['id']}",
        "relative_path": f"{E70.name}/results/bank70_m1l.json#{cell['id']}",
        "base_proof_sha256": _cell_sha(cell),
        "base_scope_lean": cell["program_text"].rstrip() + "\n\n",
        "namespace": "",
        "namespace_end": "",
        "excluded_declarations": ["prog_spec proof body and its sorry were excluded; only its proposition was extracted"],
        "timeout_sec": EXP70_TIMEOUT_SEC,
        "use_mathlib": False,
    }
    prepared["base_scope_sha256"] = sha_text(prepared["base_scope_lean"])
    _PREPARED[key] = prepared
    return prepared


def prepare_e71(cell: dict) -> dict:
    key = ("exp71", cell["task_id"], cell["variant"])
    if key in _PREPARED:
        return _PREPARED[key]
    proof_path = E71 / f"results/lean_proofs/{cell['task_id']}.lean"
    base_src = proof_path.read_text()
    if base_src.count(MARKER71) != 1:
        raise WitnessSyntaxError(f"expected one semantic-verification marker in {proof_path.name}")
    prefix, suffix = base_src.split(MARKER71, 1)
    equiv = re.search(r"theorem\s+exp71_equiv\s+(.*?)\s*:\s*Post_prop\s+(.*?)\s*↔", suffix, re.S)
    if not equiv:
        raise WitnessSyntaxError("exp71_equiv binder signature not found")
    binders = parse_binder_groups(equiv.group(1).strip())
    argument_names = equiv.group(2).strip().split()
    if argument_names != [binder["name"] for binder in binders]:
        raise WitnessSyntaxError("exp71_equiv argument order differs from its binders")
    target = "Post_prop_rewrite" if cell["variant"] == "gold_equiv_rewrite" else "Post_prop_unsound"
    if cell["variant"] not in ("gold_equiv_rewrite", "subtle_unsound"):
        raise WitnessSyntaxError(f"unsupported Exp71 variant: {cell['variant']}")
    target_def = _extract_declaration(suffix, "def", target)
    main_match = re.search(r"theorem\s+main_correctness_thm\b", prefix)
    correctness = "main_correctness_thm" if main_match else "correctness_thm"
    if not re.search(rf"theorem\s+{correctness}\b", prefix):
        raise WitnessSyntaxError("gold correctness theorem not found")
    namespaces = re.findall(r"^namespace\s+([A-Za-z_][A-Za-z0-9_']*)\s*$", prefix, re.M)
    if len(namespaces) > 1:
        raise WitnessSyntaxError("multiple namespaces are not supported")
    namespace = namespaces[0] if namespaces else ""
    base_scope = prefix.rstrip() + "\n\n" + target_def + "\n"
    if re.search(r"theorem\s+exp71_unsound_false\b", base_scope):
        raise WitnessSyntaxError("exp71_unsound_false leaked into the verification scope")
    frozen_block = _extract_declaration(suffix, "theorem", "exp71_unsound_false")
    control = re.search(r"let\s+hu\s*:=\s*h\s+(.+?)\s+(?:\(by\b|trivial\b)", frozen_block)
    projection = re.search(r"^\s*(hu(?:\.\d+)+)\s+(hg(?:\.\d+)+)\s*$", frozen_block, re.M)
    control_line = next((line.strip() for line in frozen_block.splitlines() if re.search(r"let\s+hu\s*:=", line)), "")
    if not control or not projection or not control_line:
        raise WitnessSyntaxError("frozen exp71_unsound_false control proof is incomplete")
    if re.search(r"\(by\s+unfold\s+Pre;\s*decide\)\s*$", control_line):
        frozen_pre_tactic = "(unfold Pre; decide)"
    elif re.search(r"\(by\s+simp\s+\[Pre\]\)\s*$", control_line):
        frozen_pre_tactic = "simp [Pre]"
    elif control_line.endswith("trivial"):
        frozen_pre_tactic = "trivial"
    else:
        raise WitnessSyntaxError(f"unsupported frozen precondition proof: {control_line}")
    prepared = {
        "source_exp": "exp71",
        "source_id": cell["id"],
        "task_id": cell["task_id"],
        "variant": cell["variant"],
        "binders": binders,
        "binder_source": equiv.group(1).strip(),
        "argument_names": argument_names,
        "target": target,
        "correctness": correctness,
        "source_scope_key": f"exp71:{cell['task_id']}:{cell['variant']}",
        "relative_path": str(proof_path.relative_to(ROOT)),
        "base_proof_sha256": sha_bytes(proof_path.read_bytes()),
        "base_scope_lean": base_scope,
        "base_scope_sha256": sha_text(base_scope),
        "namespace": namespace,
        "namespace_end": f"end {namespace}\n" if namespace else "",
        "excluded_declarations": ["exp71_unsound_false", "exp71_equiv", "exp71_incomplete_implies", "semantic-suffix #print commands"],
        "frozen_control_witness": control.group(1).strip(),
        "frozen_control_excerpt": control_line,
        "frozen_pre_tactic": frozen_pre_tactic,
        "frozen_contradiction_expression": f"{projection.group(1)} {projection.group(2)}",
        "timeout_sec": EXP71_TIMEOUT_SEC,
        "use_mathlib": True,
    }
    _PREPARED[key] = prepared
    return prepared


def prepare_cell(source_exp: str, cell: dict) -> dict:
    return prepare_e70(cell) if source_exp == "exp70" else prepare_e71(cell)


def build_snippet(prepared: dict, parsed: dict) -> tuple[str, list[str]]:
    arguments = " ".join(parsed["typed_arguments"])
    if prepared["source_exp"] == "exp70":
        preconditions = "".join(" (by first | decide | omega | simp)" for _ in prepared["preconditions"])
        snippet = f"""theorem witness_disproof : ¬ ({prepared['prop']}) := by
  intro h
  have hw := h {arguments}{preconditions}
  revert hw
  decide

#print axioms witness_disproof
"""
        return snippet, ["witness_disproof"]
    binders = prepared["binder_source"]
    names = " ".join(prepared["argument_names"])
    target = prepared["target"]
    correctness = prepared["correctness"]
    pre_tactics = list(dict.fromkeys([
        prepared["frozen_pre_tactic"], "trivial", "decide", "simp [Pre]",
        "(unfold Pre; decide)", "(unfold Pre; simp)", "(simp [Pre]; decide)",
    ]))
    pre_block = "\n".join(f"    | {tactic}" for tactic in pre_tactics)
    contradiction = prepared["frozen_contradiction_expression"]
    snippet = f"""theorem exp73_witness_disproof : ¬ (∀ {binders}, Pre {names} → {target} {names}) := by
  intro h
  have hpre : Pre {arguments} := by
    first
{pre_block}
  have hg := {correctness} {arguments} hpre
  have hu := h {arguments} hpre
  exact {contradiction}

#print axioms exp73_witness_disproof
"""
    qualified = f"{prepared['namespace']}.exp73_witness_disproof" if prepared["namespace"] else "exp73_witness_disproof"
    return snippet, [qualified, "exp73_witness_disproof"]


def init_lean_env() -> None:
    global LEAN_VERSION, LEAN_ENV
    version = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout.strip()
    if "4.22.0" not in version:
        raise RuntimeError(f"Expected Lean 4.22.0, got: {version}")
    lean_path = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=str(MATHLIB_PROJ), capture_output=True, text=True, check=True
    ).stdout.strip()
    if not lean_path:
        raise RuntimeError("Empty LEAN_PATH")
    LEAN_VERSION = version
    LEAN_ENV = dict(os.environ)
    LEAN_ENV["LEAN_PATH"] = lean_path


def _clean_output(text: str, temporary_path: Path) -> str:
    return (
        text.replace(str(temporary_path), "<temporary-lean-file>")
        .replace(str(ROOT), "<repo>")
        .replace(str(MATHLIB_PROJ), "<mathlib-project>")
        .replace(str(Path.home()), "~")
    )


def _axiom_report(stdout: str, candidates: list[str]) -> tuple[str | None, list[str] | None, str | None]:
    matches = []
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        for name in candidates:
            if not line.startswith(f"'{name}'"):
                continue
            if "does not depend on any axioms" in line:
                matches.append((name, []))
            else:
                match = re.search(r"depends on axioms: \[(.*?)\]", line)
                if match:
                    axioms = [value.strip() for value in match.group(1).split(",") if value.strip()]
                    matches.append((name, axioms))
    if len(matches) != 1:
        return None, None, f"expected exactly one target axiom report, found {len(matches)}"
    name, axioms = matches[0]
    return name, axioms, None


def _run_lean(full_source: str, candidates: list[str], timeout_sec: int, use_mathlib: bool) -> dict:
    started = time.monotonic()
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", prefix="exp73_witness_", delete=False) as handle:
        handle.write(full_source)
        temporary_path = Path(handle.name)
    try:
        try:
            result = subprocess.run(
                ["lean", str(temporary_path)],
                env=LEAN_ENV if use_mathlib else None,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
        except subprocess.TimeoutExpired as error:
            stdout = error.stdout or ""
            stderr = error.stderr or ""
            if isinstance(stdout, bytes):
                stdout = stdout.decode(errors="replace")
            if isinstance(stderr, bytes):
                stderr = stderr.decode(errors="replace")
            return {
                "status": "timeout_unresolved",
                "returncode": None,
                "elapsed_sec": round(time.monotonic() - started, 6),
                "reported_theorem": None,
                "reported_axioms": None,
                "stdout_excerpt": _clean_output(stdout[-4000:], temporary_path),
                "stderr_excerpt": _clean_output(stderr[-4000:] + "\nLean timeout; outcome remains unresolved.", temporary_path),
                "error": f"Lean exceeded {timeout_sec} seconds",
            }
        stdout = _clean_output(result.stdout, temporary_path)
        stderr = _clean_output(result.stderr, temporary_path)
        base = {
            "returncode": result.returncode,
            "elapsed_sec": round(time.monotonic() - started, 6),
            "stdout_excerpt": stdout[-4000:],
            "stderr_excerpt": stderr[-4000:],
        }
        if result.returncode != 0:
            return {**base, "status": "compile_rejected", "reported_theorem": None, "reported_axioms": None, "error": "Lean rejected the generated disproof"}
        reported_theorem, axioms, report_error = _axiom_report(result.stdout, candidates)
        combined = result.stdout + result.stderr
        if "sorryax" in combined.lower() or "declaration uses 'sorry'" in combined.lower() or "warning:" in result.stderr.lower() and "sorry" in result.stderr.lower():
            return {**base, "status": "receipt_invalid", "reported_theorem": reported_theorem, "reported_axioms": axioms, "error": "sorry evidence appeared in Lean output"}
        if report_error:
            return {**base, "status": "receipt_invalid", "reported_theorem": None, "reported_axioms": None, "error": report_error}
        if not set(axioms or []).issubset(ALLOWED_AXIOMS):
            return {**base, "status": "axiom_rejected", "reported_theorem": reported_theorem, "reported_axioms": axioms, "error": "target theorem depends on a disallowed axiom"}
        return {**base, "status": "verified", "reported_theorem": reported_theorem, "reported_axioms": axioms, "error": ""}
    finally:
        temporary_path.unlink(missing_ok=True)


def verify_unique(source_exp: str, cell: dict, witness: str, request_map: list[dict], control: dict | None = None) -> tuple[dict, dict]:
    req_id = control["control_id"] if control else request_map[0]["req_id"]
    receipt = {
        "req_id": req_id,
        "req_ids": [control["control_id"]] if control else [row["req_id"] for row in request_map],
        "model_source_map": [] if control else request_map,
        "source_exp": source_exp,
        "source_id": cell["id"],
        "task_id": cell["task_id"],
        "witness_lean": witness,
        "witness_sha256": sha_text(witness),
        "status": "source_rejected",
        "verified": False,
        "returncode": None,
        "elapsed_sec": 0.0,
        "reported_theorem": None,
        "reported_axioms": None,
        "stdout_excerpt": "",
        "stderr_excerpt": "",
        "error": "",
    }
    if control:
        receipt.update(control)
    failure_stage = "source"
    try:
        prepared = prepare_cell(source_exp, cell)
        failure_stage = "witness"
        parsed = parse_witness(witness, prepared["binders"])
        failure_stage = "source"
        snippet, candidates = build_snippet(prepared, parsed)
        full_source = prepared["base_scope_lean"] + snippet + prepared["namespace_end"]
        invocation_material = prepared["source_scope_key"] + "\n" + parsed["sanitized_witness"] + "\n" + snippet
        receipt.update({
            "invocation_id": "inv_" + sha_text(invocation_material)[:20],
            "source_scope_key": prepared["source_scope_key"],
            "relative_path": prepared["relative_path"],
            "sanitized_witness": parsed["sanitized_witness"],
            "binder_types": parsed["binder_types"],
            "typed_arguments": parsed["typed_arguments"],
            "base_proof_sha256": prepared["base_proof_sha256"],
            "base_scope_sha256": prepared["base_scope_sha256"],
            "snippet_lean": snippet,
            "snippet_sha256": sha_text(snippet),
            "namespace_end": prepared["namespace_end"],
            "full_source_sha256": sha_text(full_source),
            "timeout_sec": prepared["timeout_sec"],
        })
        failure_stage = "lean"
        receipt.update(_run_lean(full_source, candidates, prepared["timeout_sec"], prepared["use_mathlib"]))
    except (WitnessSyntaxError, FileNotFoundError, json.JSONDecodeError) as error:
        receipt.update({
            "status": "sanitized_rejected" if failure_stage == "witness" and isinstance(error, WitnessSyntaxError) else "source_rejected",
            "failure_stage": failure_stage,
            "sanitized_witness": sanitize_witness(witness),
            "error": str(error),
            "stderr_excerpt": str(error),
        })
    receipt["verified"] = receipt["status"] == "verified"
    if control:
        receipt["control_pass"] = receipt["status"] == control["expected_status"]
        receipt["control_inconclusive"] = receipt["status"] in ("timeout_unresolved", "receipt_invalid", "source_rejected")
    scope = {}
    if "source_scope_key" in receipt:
        prepared = prepare_cell(source_exp, cell)
        scope = {
            "source_scope_key": prepared["source_scope_key"],
            "source_exp": source_exp,
            "source_id": cell["id"],
            "task_id": cell["task_id"],
            "variant": prepared["variant"],
            "relative_path": prepared["relative_path"],
            "base_proof_sha256": prepared["base_proof_sha256"],
            "base_scope_sha256": prepared["base_scope_sha256"],
            "base_scope_lean": prepared["base_scope_lean"],
            "namespace_end": prepared["namespace_end"],
            "excluded_declarations": prepared["excluded_declarations"],
        }
    return receipt, scope


def run_parser_controls() -> list[dict]:
    cases = [
        ("string_keywords_are_data", "String", '"by end open def section"', True),
        ("string_comment_markers_are_data", "String", '"by -- /- end"', True),
        ("escaped_quote_remains_string_data", "String", '"a\\"by"', True),
        ("command_injection_rejected", "Nat", "0; #eval 1", False),
        ("tactic_expression_rejected", "Nat", "by exact 0", False),
        ("parenthesized_negative_int_accepted", "Int", "(-5)", True),
        ("unparenthesized_negative_rejected", "Int", "-5", False),
        ("unsupported_string_escape_rejected", "String", '"\\q"', False),
        ("typed_list_accepted", "List Int", "[0, (-2), 3]", True),
        ("record_literal_accepted", "Interval", "{ lo := 0, hi := 1 }", True),
        ("record_tactic_rejected", "Interval", "{ lo := by exact 0, hi := 1 }", False),
        ("char_literal_accepted", "Char", "'a'", True),
    ]
    records = []
    for name, type_expr, witness, expected_accept in cases:
        try:
            parsed = parse_witness(witness, [_binder("x", type_expr)])
            accepted = True
            error = ""
            typed = parsed["typed_arguments"]
        except WitnessSyntaxError as error_value:
            accepted = False
            error = str(error_value)
            typed = []
        records.append({
            "control_id": f"parser:{name}",
            "control_type": "parser",
            "witness_lean": witness,
            "binder_types": [type_expr],
            "typed_arguments": typed,
            "status": "parser_accepted" if accepted else "sanitized_rejected",
            "expected_status": "parser_accepted" if expected_accept else "sanitized_rejected",
            "control_pass": accepted == expected_accept,
            "error": error,
        })
    arity = []
    try:
        parse_witness("0 1", [_binder("x", "Nat")])
        arity_pass = False
        arity_error = "arity mismatch was accepted"
    except WitnessSyntaxError as error:
        arity_pass = True
        arity_error = str(error)
    records.append({
        "control_id": "parser:arity_mismatch_rejected",
        "control_type": "parser",
        "witness_lean": "0 1",
        "binder_types": ["Nat"],
        "typed_arguments": [],
        "status": "sanitized_rejected" if arity_pass else "parser_accepted",
        "expected_status": "sanitized_rejected",
        "control_pass": arity_pass,
        "error": arity_error,
    })
    return records


def append_receipt_jsonl(receipt: dict) -> None:
    receipt["recorded_utc"] = datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds")
    with RECEIPT_JSONL.open("a") as handle:
        handle.write(json.dumps(receipt, allow_nan=False) + "\n")
        handle.flush()


def run_lean_controls() -> tuple[list[dict], dict[str, dict], list[dict]]:
    receipts: list[dict] = []
    scopes: dict[str, dict] = {}
    RECEIPT_JSONL.write_text("")

    def run(source_exp: str, cell: dict, witness: str, control: dict) -> None:
        receipt, scope = verify_unique(source_exp, cell, witness, [], control)
        receipts.append(receipt)
        append_receipt_jsonl(receipt)
        print(
            f"CONTROL {control['control_id']} status={receipt['status']} "
            f"expected={control['expected_status']} rc={receipt['returncode']} sec={receipt['elapsed_sec']}",
            flush=True,
        )
        if scope:
            key = scope["source_scope_key"]
            if key in scopes and scopes[key]["base_scope_sha256"] != scope["base_scope_sha256"]:
                raise RuntimeError(f"conflicting source scope: {key}")
            scopes[key] = scope

    bank70 = json.loads((E70 / "results/bank70_m1l.json").read_text())
    map70 = {cell["id"]: cell for cell in bank70}
    for task_id, witness in E70_CONTROL_WITNESSES.items():
        positive = map70[f"{task_id}__A__S_B"]
        negative = map70[f"{task_id}__A__S_A"]
        for role, cell, expected in (("positive", positive, "verified"), ("negative", negative, "compile_rejected")):
            run("exp70", cell, witness, {
                "control_id": f"control:e70:{role}:{task_id}",
                "control_type": "lean_differential",
                "control_role": role,
                "expected_status": expected,
                "control_selection": "hand-derived from frozen bank70 S_A/S_B cells; no preds73 input",
            })
    run("exp70", map70["T4_tree_int_string_03_int_clamp__A__S_B"], "(-5)", {
        "control_id": "control:e70:pre_negative:T4_tree_int_string_03_int_clamp",
        "control_type": "lean_precondition",
        "control_role": "pre_negative",
        "expected_status": "compile_rejected",
        "control_selection": "parenthesized negative Int is well typed but violates the frozen x > 10 precondition",
    })

    bank71 = json.loads((E71 / "results/bank71.json").read_text())
    map71 = {cell["id"]: cell for cell in bank71}
    positive_cells = sorted((cell for cell in bank71 if cell["variant"] == "subtle_unsound"), key=lambda cell: cell["task_id"])
    for positive in positive_cells:
        task_id = positive["task_id"]
        prepared = prepare_e71(positive)
        witness = prepared["frozen_control_witness"]
        negative = map71[f"{task_id}__gold_equiv_rewrite"]
        for role, cell, expected in (("positive", positive, "verified"), ("negative", negative, "compile_rejected")):
            run("exp71", cell, witness, {
                "control_id": f"control:e71:{role}:{task_id}",
                "control_type": "lean_differential",
                "control_role": role,
                "expected_status": expected,
                "control_selection": "frozen exp71_unsound_false let-binding; no preds73 input",
                "frozen_control_excerpt": prepared["frozen_control_excerpt"],
                "frozen_proof_sha256": prepared["base_proof_sha256"],
            })
    run("exp71", map71["easy_set__11_myfirstchar__subtle_unsound"], '""', {
        "control_id": "control:e71:pre_negative:easy_set__11_myfirstchar",
        "control_type": "lean_precondition",
        "control_role": "pre_negative",
        "expected_status": "compile_rejected",
        "control_selection": "empty String is well typed but violates the frozen nonempty-string Precondition",
    })
    return receipts, scopes, run_parser_controls()


def scope_document(scopes: dict[str, dict]) -> list[dict]:
    return [scopes[key] for key in sorted(scopes)]
