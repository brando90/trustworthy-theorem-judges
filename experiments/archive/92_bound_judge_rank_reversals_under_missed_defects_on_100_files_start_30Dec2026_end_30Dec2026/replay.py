"""Replay original candidate sources with a read-only mathlib cache, never adjudicate by exit code."""

import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "scripts/check_project.py").exists())
PACKET = next(ROOT.glob("experiments/09_*/rating_task_packet/main_rating_task"))


def frozen():
    paths = {}
    for sha, num, name in re.findall(
        r"^    ([a-f0-9]{64})  (9[01])/(\S+)$", (HERE / "PREREG.md").read_text(), re.M
    ):
        (path,) = ROOT.glob(f"experiments/{num}_*/results/{name}")
        assert hashlib.sha256(path.read_bytes()).hexdigest() == sha, path
        paths[name] = path
    assert len(paths) == 6
    return paths


def sources():
    items = json.loads(frozen()["manifest100.json"].read_text())["items"]
    files = {}
    for row in items:
        for name, prefix in (("candidate", "cand"), ("python", "py"), ("gold", "gold")):
            path = ROOT / row["rel_" + name]
            assert path.resolve().is_relative_to(PACKET)
            assert (
                hashlib.sha256(path.read_bytes()).hexdigest() == row[prefix + "_sha256"]
            ), path
        files[row["item_id"].split("__")[-1]] = ROOT / row["rel_candidate"]
    assert len(items) == len(files) == len(set(files.values())) == 100
    return dict(sorted(files.items()))


def environment(build):
    version = subprocess.check_output(
        ["lean", "--version"], text=True, cwd=ROOT
    ).strip()
    assert "version 4.22.0," in version
    packages = build / ".lake/packages"
    pin = next(
        p["rev"]
        for p in json.loads((PACKET / "lake-manifest.json").read_text())["packages"]
        if p["name"] == "mathlib"
    )
    assert (
        subprocess.check_output(
            ["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True
        ).strip()
        == pin
    )
    libs = sorted(packages.glob("*/.lake/build/lib/lean"))
    assert any((lib / "Mathlib.olean").is_file() for lib in libs)
    env = {
        k: os.environ[k]
        for k in ("HOME", "PATH", "TMPDIR", "LANG", "ELAN_HOME")
        if k in os.environ
    }
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    return env, version, pin


def parse(out, rc):
    errors = []
    warnings = 0
    for line in out.splitlines():
        if not line.strip():
            continue
        try:
            message = json.loads(line)
        except ValueError:
            errors.append({"line": 0, "message": line, "false_eval": False})
            continue
        if message["severity"] == "warning":
            warnings += 1
        if message["severity"] != "error":
            continue
        data = message["data"]
        lead = bool(
            re.search(
                r"tactic '(?:native_)?decide'.*?(?:is false|to false|isFalse)",
                data,
                re.S,
            )
        )
        errors.append(
            {"line": message["pos"]["line"], "message": data, "false_eval": lead}
        )
    return dict(
        status="error" if rc or errors else "ok",
        rc=rc,
        warnings=warnings,
        errors=errors,
    )


def run(env, path=None, code=None):
    try:
        proc = subprocess.run(
            ["lean", "-j1", "--json", path.relative_to(ROOT) if path else "--stdin"],
            text=True,
            capture_output=True,
            env=env,
            cwd=ROOT,
            input=code,
            timeout=120,
        )
    except subprocess.TimeoutExpired:
        return dict(status="timeout", rc=None, warnings=None, errors=[])
    return parse(proc.stdout + "\n" + proc.stderr, proc.returncode)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("packet_build", type=Path)
    parser.add_argument("--out", type=Path, default=HERE / "replay.json")
    parser.add_argument(
        "--resume", action="store_true", help="Skip every recorded ID, even timeouts"
    )
    parser.add_argument("--workers", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    files = sources()
    env, version, pin = environment(args.packet_build.resolve())
    controls = [
        run(env, code=f"example : (2 : Nat) + 2 = {n} := by native_decide\n")
        for n in (4, 5)
    ]
    assert controls[0]["status"] == "ok" and controls[1]["rc"] == 1
    assert len(controls[1]["errors"]) == 1 and controls[1]["errors"][0]["false_eval"]
    data = dict(lean=version, mathlib=pin, controls=controls, files={})
    if args.resume:
        saved = json.loads(args.out.read_text())
        assert all(saved[k] == data[k] for k in ("lean", "mathlib", "controls"))
        assert list(saved["files"]) == list(files)[: len(saved["files"])]
        data = saved
        files = {i: path for i, path in files.items() if i not in data["files"]}
    print(version, pin, "controls OK", len(files), "pending", flush=True)
    with concurrent.futures.ThreadPoolExecutor(args.workers) as pool:
        for key, result in zip(files, pool.map(lambda p: run(env, p), files.values())):
            data["files"][key] = result
            print(key, result["status"], len(result["errors"]), flush=True)
            tmp = args.out.with_suffix(".partial")
            tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
            tmp.replace(args.out)


if __name__ == "__main__":
    main()
