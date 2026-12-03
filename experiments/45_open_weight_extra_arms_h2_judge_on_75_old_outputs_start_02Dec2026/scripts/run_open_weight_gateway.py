#!/usr/bin/env python3
"""Resumable Stanford AI Gateway runner for Experiment 45 open-weight extra arms on 75 old H2 outputs.

Security & governance invariants:
  - Reads ~/keys/stanford_stair_bm_gateway_key.txt in memory ONLY; NEVER prints, echoes, or writes the key.
  - Unsets OPENAI_API_KEY, ANTHROPIC_API_KEY, GEMINI_API_KEY, XAI_API_KEY in-process.
  - Queries GET https://aiapi-prod.stanford.edu/v1/models first and refuses any Llama 4 model ("never Llama 4").
  - Hard-caps total HTTP calls across the entire process at MAX_TOTAL_GATEWAY_CALLS = 850 (< 900 limit).
  - Resumable by request id (<item>#r<1..3>) per model; logs raw assistant response, status, HTTP code, and elapsed
    seconds without writing prompt text or old solver source code to public Git.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXP_DIR = HERE.parent
RESULTS_DIR = EXP_DIR / "results"

BASE_URL = "https://aiapi-prod.stanford.edu/v1"
KEY_FILE = Path.home() / "keys/stanford_stair_bm_gateway_key.txt"
EXPECTED_RENDERED_SHA = "d21eade724a02c042823d1d638089410e5181623846907d79604ea47442f4483"
MAX_TOTAL_GATEWAY_CALLS = 850  # Strictly <= 900 total calls across all endpoints & retries

PRE_REGISTERED_OPEN_WEIGHT_ARMS = [
    {"slug": "kimi_k3", "model_id": "Kimi K3", "fallback_model_id": None},
    {"slug": "glm_5_3", "model_id": "GLM 5.3", "fallback_model_id": "GLM 5.3 Flash"},
    {"slug": "deepseek_v4_1_flash", "model_id": "DeepSeek V4.1 Flash 1017", "fallback_model_id": None},
]

CLOSED_MODELS_BLOCKLIST = {
    "claude-fable-5-1",
    "claude-opus-5-5",
    "claude-sonnet-5-5",
    "gpt-6-astra",
    "gpt-6.1-sol",
}

CALL_LOCK = threading.Lock()
WRITE_LOCK = threading.Lock()
TOTAL_HTTP_CALLS = 0


def scrub_env() -> None:
    for k in ("OPENAI_API_KEY", "ANTHROPIC_API_KEY", "GEMINI_API_KEY", "XAI_API_KEY"):
        os.environ.pop(k, None)


def assert_allowed_open_weight_model(model_id: str) -> None:
    low = model_id.lower().replace("_", "-")
    if "llama-4" in low or "llama4" in low or "llama 4" in low:
        raise ValueError(f"FORBIDDEN MODEL (never Llama 4): {model_id}")
    if model_id in CLOSED_MODELS_BLOCKLIST:
        raise ValueError(f"Closed commercial model not allowed in open-weight extra arm: {model_id}")


def _top_level_json_objects(text: str) -> list[dict]:
    out, start, depth, in_str, esc = [], None, 0, False, False
    for i, ch in enumerate(text):
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch == "{":
            start = i if depth == 0 else start
            depth += 1
        elif ch == "}" and depth:
            depth -= 1
            if depth == 0 and start is not None:
                try:
                    obj = json.loads(text[start : i + 1])
                    if isinstance(obj, dict):
                        out.append(obj)
                except json.JSONDecodeError:
                    pass
                start = None
    return out


def parse_h2_score(text: str) -> tuple[int | None, str]:
    """Strict integer 0..5 parser matching vb100 prompts.parse('H2_human_mirror_conventions_demos'), with regex fallback."""
    if not text:
        return None, "empty_response"
    found = []
    for obj in _top_level_json_objects(text):
        val = obj.get("final_score_0_5")
        if isinstance(val, bool) or not isinstance(val, (int, float)):
            continue
        if float(val).is_integer() and 0 <= int(val) <= 5:
            found.append(int(val))
    if len(found) >= 1 and len(set(found)) == 1:
        return found[0], "strict_json"
    if len(set(found)) > 1:
        return None, "conflicting_json_scores"
    # Unambiguous regex fallback if JSON had minor unescaped quote inside rationale
    m_all = re.findall(r'"final_score_0_5"\s*:\s*([0-5])\b', text)
    if len(m_all) >= 1 and len(set(m_all)) == 1:
        return int(m_all[0]), "regex_key_fallback"
    return None, "unparsable"


def reserve_http_call() -> int:
    global TOTAL_HTTP_CALLS
    with CALL_LOCK:
        if TOTAL_HTTP_CALLS >= MAX_TOTAL_GATEWAY_CALLS:
            raise RuntimeError(f"Hard HTTP call budget ({MAX_TOTAL_GATEWAY_CALLS} <= 900) reached")
        TOTAL_HTTP_CALLS += 1
        return TOTAL_HTTP_CALLS


def _sanitize_text(s: str, secret: str) -> str:
    if secret and secret in s:
        return s.replace(secret, "[REDACTED_KEY]")
    return s


def list_gateway_models(api_key: str, timeout: int = 25) -> dict:
    call_no = reserve_http_call()
    t0 = time.time()
    req = urllib.request.Request(
        f"{BASE_URL}/models",
        headers={"Authorization": f"Bearer {api_key}", "Accept": "application/json"},
        method="GET",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = resp.read().decode("utf-8", "replace")
            data = json.loads(body)
            ids = sorted(str(m.get("id", "")) for m in data.get("data", []))
            return {
                "ok": True,
                "http_status": resp.status,
                "call_number": call_no,
                "elapsed_seconds": round(time.time() - t0, 3),
                "models": ids,
            }
    except urllib.error.HTTPError as exc:
        err_body = _sanitize_text(exc.read().decode("utf-8", "replace")[:300], api_key)
        return {
            "ok": False,
            "http_status": exc.code,
            "call_number": call_no,
            "elapsed_seconds": round(time.time() - t0, 3),
            "error": f"HTTPError {exc.code}: {exc.reason} {err_body}",
            "models": [],
        }
    except Exception as exc:
        return {
            "ok": False,
            "http_status": None,
            "call_number": call_no,
            "elapsed_seconds": round(time.time() - t0, 3),
            "error": _sanitize_text(f"{type(exc).__name__}: {exc}", api_key)[:300],
            "models": [],
        }


def call_chat_completion(
    api_key: str,
    model_id: str,
    system_prompt: str,
    user_prompt: str,
    timeout: int = 300,
    max_tokens: int = 16384,
) -> dict:
    assert_allowed_open_weight_model(model_id)
    call_no = reserve_http_call()
    t0 = time.time()
    payload = json.dumps({
        "model": model_id,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "temperature": 0.0,
        "max_tokens": max_tokens,
    }).encode("utf-8")
    req = urllib.request.Request(
        f"{BASE_URL}/chat/completions",
        data=payload,
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw_body = resp.read().decode("utf-8", "replace")
            elapsed = round(time.time() - t0, 3)
            obj = json.loads(raw_body)
            choice0 = (obj.get("choices") or [{}])[0]
            msg = choice0.get("message") or {}
            content = msg.get("content")
            if content is None:
                content = ""
            elif isinstance(content, list):
                content = "".join(str(part.get("text", "")) for part in content if isinstance(part, dict))
            else:
                content = str(content)
            content = _sanitize_text(content, api_key)
            return {
                "http_ok": True,
                "http_status": resp.status,
                "call_number": call_no,
                "elapsed_seconds": elapsed,
                "response_model": str(obj.get("model", model_id)),
                "finish_reason": choice0.get("finish_reason"),
                "usage": obj.get("usage"),
                "raw_response": content,
                "error": None,
            }
    except urllib.error.HTTPError as exc:
        elapsed = round(time.time() - t0, 3)
        err_body = _sanitize_text(exc.read().decode("utf-8", "replace")[:400], api_key)
        return {
            "http_ok": False,
            "http_status": exc.code,
            "call_number": call_no,
            "elapsed_seconds": elapsed,
            "response_model": model_id,
            "finish_reason": None,
            "usage": None,
            "raw_response": "",
            "error": f"HTTPError {exc.code}: {exc.reason} | {err_body}",
        }
    except Exception as exc:
        elapsed = round(time.time() - t0, 3)
        return {
            "http_ok": False,
            "http_status": None,
            "call_number": call_no,
            "elapsed_seconds": elapsed,
            "response_model": model_id,
            "finish_reason": None,
            "usage": None,
            "raw_response": "",
            "error": _sanitize_text(f"{type(exc).__name__}: {exc}", api_key)[:400],
        }


def load_done_ids(jsonl_path: Path) -> set[str]:
    done: set[str] = set()
    if not jsonl_path.exists():
        return done
    for line in jsonl_path.read_text().splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        if rec.get("status") == "ok" and rec.get("parsed_score_0_5") in (0, 1, 2, 3, 4, 5):
            done.add(str(rec["id"]))
    return done


def append_record(jsonl_path: Path, rec: dict) -> None:
    with WRITE_LOCK:
        with jsonl_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")


def run_one_request(
    api_key: str,
    model_id: str,
    slug: str,
    row: dict,
    out_jsonl: Path,
    max_retries: int = 1,
    primary_max_tokens: int = 16384,
) -> dict:
    for attempt in range(1, max_retries + 2):
        mtok = primary_max_tokens if attempt == 1 else max(primary_max_tokens, 32768)
        res = call_chat_completion(api_key, model_id, row["system"], row["user"], max_tokens=mtok)
        score, p_method = parse_h2_score(res["raw_response"]) if res["http_ok"] else (None, "http_error")
        status = "ok" if (res["http_ok"] and score is not None) else "error"
        rec = {
            "id": row["id"],
            "item": row["item"],
            "task": row["task"],
            "split": row["split"],
            "repeat": row["repeat"],
            "arm_label": "open-weight extra arm",
            "arm_slug": slug,
            "requested_model": model_id,
            "response_model": res["response_model"],
            "harness": "Stanford AI Gateway (https://aiapi-prod.stanford.edu/v1, OpenAI-compatible)",
            "attempt": attempt,
            "status": status,
            "http_status": res["http_status"],
            "finish_reason": res["finish_reason"],
            "elapsed_seconds": res["elapsed_seconds"],
            "usage": res["usage"],
            "parsed_score_0_5": score,
            "parse_method": p_method,
            "raw_response": res["raw_response"],
            "error": res["error"],
        }
        append_record(out_jsonl, rec)
        if status == "ok":
            return rec
        if attempt <= max_retries:
            time.sleep(1.5 * attempt)
    return rec


def main() -> None:
    scrub_env()
    ap = argparse.ArgumentParser()
    ap.add_argument("--requests", type=Path, default=Path("/tmp/exp45_requests_h2_old75_r3.jsonl"))
    ap.add_argument("--mode", choices=("smoke", "full"), default="smoke")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--max-tokens", type=int, default=16384)
    ap.add_argument("--max-retries", type=int, default=1)
    ap.add_argument("--out-dir", type=Path, default=RESULTS_DIR)
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    if not KEY_FILE.exists():
        err = {"gateway_ok": False, "error": f"Key file missing on host: {KEY_FILE}"}
        (args.out_dir / "gateway_status_12-02-2026.json").write_text(json.dumps(err, indent=2) + "\n")
        print(json.dumps(err, indent=2))
        return

    req_bytes = args.requests.read_bytes()
    act_sha = hashlib.sha256(req_bytes).hexdigest()
    if act_sha != EXPECTED_RENDERED_SHA:
        raise RuntimeError(f"Requests SHA-256 mismatch: expected {EXPECTED_RENDERED_SHA}, got {act_sha}")
    all_rows = [json.loads(line) for line in req_bytes.decode("utf-8").splitlines() if line.strip()]
    if len(all_rows) != 225:
        raise RuntimeError(f"Expected 225 requests, got {len(all_rows)}")

    api_key = KEY_FILE.read_text().strip()
    catalog = list_gateway_models(api_key)
    (args.out_dir / "models_catalog_12-02-2026.json").write_text(json.dumps(catalog, indent=2) + "\n")
    if not catalog["ok"]:
        print("GATEWAY_CATALOG_FAILED:", json.dumps(catalog, indent=2))
        return

    avail = set(catalog["models"])
    target_rows = all_rows[:2] if args.mode == "smoke" else all_rows
    summary: dict[str, object] = {"mode": args.mode, "catalog_models": catalog["models"], "arms": {}}

    for arm in PRE_REGISTERED_OPEN_WEIGHT_ARMS:
        slug = arm["slug"]
        mid = arm["model_id"]
        assert_allowed_open_weight_model(mid)
        if mid not in avail:
            summary["arms"][slug] = {"status": "MODEL_NOT_IN_CATALOG", "requested_model": mid}
            continue

        out_jsonl = args.out_dir / f"raw_old75_gw_{slug}.jsonl"
        done_ids = load_done_ids(out_jsonl)
        todo = [r for r in target_rows if r["id"] not in done_ids]

        ok_cnt = len(done_ids & {r["id"] for r in target_rows})
        err_cnt = 0
        if todo:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
                futs = [
                    ex.submit(run_one_request, api_key, mid, slug, r, out_jsonl, args.max_retries, args.max_tokens)
                    for r in todo
                ]
                for idx_done, fut in enumerate(concurrent.futures.as_completed(futs), 1):
                    rec = fut.result()
                    if rec["status"] == "ok":
                        ok_cnt += 1
                    else:
                        err_cnt += 1
                    if idx_done % 25 == 0 or idx_done == len(todo):
                        print(f"[progress] {mid}: {ok_cnt}/{len(target_rows)} ok ({err_cnt} errors)", flush=True)

        # Mechanical PREREG fallback on smoke ONLY if GLM 5.3 completely fails smoke
        if args.mode == "smoke" and ok_cnt == 0 and arm["fallback_model_id"] and arm["fallback_model_id"] in avail:
            fb_mid = arm["fallback_model_id"]
            assert_allowed_open_weight_model(fb_mid)
            fb_jsonl = args.out_dir / f"raw_old75_gw_{slug}_fallback.jsonl"
            fb_ok = 0
            for r in target_rows:
                rec = run_one_request(api_key, fb_mid, f"{slug}_fallback", r, fb_jsonl, 1)
                if rec["status"] == "ok":
                    fb_ok += 1
            summary["arms"][slug] = {
                "requested_model": mid,
                "primary_ok": ok_cnt,
                "fallback_model": fb_mid,
                "fallback_ok": fb_ok,
            }
        else:
            summary["arms"][slug] = {
                "requested_model": mid,
                "arm_label": "open-weight extra arm",
                "target_requests": len(target_rows),
                "ok_requests": len(load_done_ids(out_jsonl) & {r["id"] for r in target_rows}),
                "new_errors_this_pass": err_cnt,
            }
        print(f"[{args.mode}] {mid} ({slug}):", json.dumps(summary["arms"][slug]), flush=True)

    summary["total_http_calls_this_process"] = TOTAL_HTTP_CALLS
    (args.out_dir / f"run_receipt_{args.mode}_12-02-2026.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("Run summary:", json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
