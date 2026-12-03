"""Shared paths and API helpers for Exp 46/47. Keys are read from ~/keys on the host and never written or printed."""
import json, os, pathlib, re, time, hashlib, threading, urllib.request
HERE = pathlib.Path(__file__).resolve().parents[1]
REPO = HERE.parents[1]
E23 = REPO / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026"
V1 = E23 / "expt_v1_tinyveribench256"
RUBRIC_PATH = REPO / "experiments/09_prepare_packets_and_collect_human_ratings_start_28Sep2026/rating_task_packet/human_judgements_prompt.md"
LEAN_PROJECT = os.environ.get("LEAN_PROJECT", "/lfs/skampere1/0/brando9/vb90_grading/lean_project")
GATEWAY = "https://aiapi-prod.stanford.edu/v1"
FRONTIER = ["gpt-6-astra", "gpt-6.1-sol", "claude-opus-5-5", "gemini-4-argon"]
OPEN_WEIGHT = ["Kimi K3", "GLM 5.3", "DeepSeek V4.1 Flash 1017"]
GENERATORS = ["DeepSeek V4.1 Flash 1017", "claude-sonnet-5-5"]  # GLM 5.3 replaced 12-02 21:40, see AMENDMENT_01
_lock = threading.Lock()


_KEYS = {}


def key(name):
    """Read a key file once per process (never printed or written). AFS home can lose access mid-run, so fall back to
    the host-local copy of the same key directory."""
    if name not in _KEYS:
        for d in [os.environ.get("KEYS_DIR", ""), os.path.expanduser("~/keys"), "/lfs/skampere1/0/brando9/keys"]:
            try:
                _KEYS[name] = open(os.path.join(d, name)).read().strip(); break
            except OSError:
                continue
        else:
            raise OSError("key file not readable: " + name)
    return _KEYS[name]


def slug(m):
    return re.sub(r"[^A-Za-z0-9]+", "_", m).strip("_").lower()


def call(model, prompt, max_tokens=16000, timeout=900):
    """Return (text, usage dict). Raises on HTTP/API error."""
    if model.startswith("gemini"):
        body = json.dumps({"contents": [{"role": "user", "parts": [{"text": prompt}]}],
                           "generationConfig": {"maxOutputTokens": max_tokens}}).encode()
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent?key={key('gemini_allen_key.txt')}"
        r = json.load(urllib.request.urlopen(urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"}), timeout=timeout))
        parts = r.get("candidates", [{}])[0].get("content", {}).get("parts", [])
        text = "".join(p.get("text", "") for p in parts if not p.get("thought"))
        u = r.get("usageMetadata", {})
        return text, dict(prompt_tokens=u.get("promptTokenCount"), completion_tokens=u.get("candidatesTokenCount"),
                          thinking_tokens=u.get("thoughtsTokenCount"))
    from openai import OpenAI
    c = OpenAI(base_url=GATEWAY, api_key=key("stanford_stair_bm_gateway_key.txt"), timeout=timeout, max_retries=0)
    if os.environ.get("JUDGE_STREAM") == "1":  # keeps the connection alive past the gateway's ~240 s idle cutoff (RELAUNCH_LOG 22:20)
        parts, usage = [], None
        for ch in c.chat.completions.create(model=model, messages=[{"role": "user", "content": prompt}], max_tokens=max_tokens,
                                            stream=True, stream_options={"include_usage": True}):
            if ch.choices and ch.choices[0].delta and ch.choices[0].delta.content: parts.append(ch.choices[0].delta.content)
            if getattr(ch, "usage", None): usage = ch.usage
        return "".join(parts), dict(prompt_tokens=getattr(usage, "prompt_tokens", None), completion_tokens=getattr(usage, "completion_tokens", None))
    r = c.chat.completions.create(model=model, messages=[{"role": "user", "content": prompt}], max_tokens=max_tokens)
    u = r.usage
    return (r.choices[0].message.content or ""), dict(prompt_tokens=getattr(u, "prompt_tokens", None),
                                                      completion_tokens=getattr(u, "completion_tokens", None))


def log_receipt(path, **row):
    row["utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    with _lock, open(path, "a") as f:
        f.write(json.dumps(row) + "\n")


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()
