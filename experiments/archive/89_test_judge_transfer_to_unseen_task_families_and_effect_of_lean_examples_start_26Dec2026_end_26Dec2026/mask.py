"""Extract the fixed Experiment 89 panel without elaborating any candidate.

Use --packet-build PATH for a copy of the Experiment 09 main task packet with
its pinned Lake dependencies already built. The input is always the local
repository's unmodified packet. Only the parser's own imports are loaded.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
TASKS = {1, 2, 4, 5, 9, 10, 12, 13, 14, 15, 17, 18, 19, 23}
PIN = "leanprover/lean4:v4.22.0"


def digest(value):
    return sha256(value if isinstance(value, bytes) else value.encode()).hexdigest()


def panel(root):
    (packet,) = root.glob("experiments/09_*/rating_task_packet/main_rating_task")
    (source,) = root.glob("experiments/86_*/results/wild_slice40.json")
    assert (
        digest(source.read_bytes())
        == "a6426f95bb3228613e06f2d4f0401ea6ee6670756ac7f6de402145b9ba09b60c"
    )
    rows = json.loads(source.read_bytes())
    assert len(rows) == 40
    tasks = set()
    pairs = {}
    for r in rows:
        n = int(r["task"].split("_")[1])
        if n not in TASKS:
            continue
        tasks.add(n)
        item = r["item_id"]
        candidate = packet / r["candidate_file"]
        ref = packet / r["task"] / "gold_lean/reference.lean"
        assert candidate.parent == ref.parent.parent / "agent_lean"
        assert item not in pairs and digest(candidate.read_bytes()) == r["lean_sha256"]
        pairs[item] = (candidate, ref)
    assert tasks == TASKS and len(pairs) == 30
    assert len(set(c for c, g in pairs.values())) == 30
    assert len(set(g for c, g in pairs.values())) == 14
    return packet, pairs, digest(source.read_bytes())


# This lexical pass checks declaration counts independently of Lean. Mask
# comments with whitespace, preserving byte offsets into the original UTF-8.
# Preserve strings and char literals for display but blank them when counting.
QUOTED = re.compile(rb""""(?:[^"\\]|\\.)*"|'(?:\\.|[^'\\\n])' """, re.S | re.X)


def clean(data):
    out = bytearray(data)
    strings = []
    i = 0
    while i < len(data):
        if data.startswith(b"--", i):
            j = data.find(b"\n", i)
            j = len(data) if j < 0 else j
        elif data.startswith(b"/-", i):
            depth, j = 1, i + 2
            while depth:
                if j >= len(data):
                    raise ValueError("unterminated block comment")
                if data.startswith(b"/-", j):
                    depth += 1
                    j += 2
                elif data.startswith(b"-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
        else:
            match = QUOTED.match(data, i)
            if match:
                strings.append(match.span())
                i = match.end()
            else:
                i += 1
            continue
        out[i:j] = re.sub(rb"[^\n\r]", b" ", data[i:j])
        i = j
    bare = bytearray(out)
    for i, j in strings:
        bare[i:j] = b" " * (j - i)
    return bytes(out), bytes(bare)


DECL = re.compile(
    rb"(?m)^[ \t]*(?:@\[[^\]\n]+\][ \t]*)?(?:(?:private|noncomputable|protected|partial)\s+)*(example|theorem|lemma|def|structure|inductive|instance|abbrev|axiom|#eval!?)(?=\s|:)"
)
SKIP = {"moduleDoc", "eval", "evalBang"}
KEEP = {"namespace", "end", "open", "section", "deriving", "variable", "set_option"}
PROOFS = {"theorem", "lemma", "example"}
NAMES = {"definition": "def", "eval": "#eval", "evalBang": "#eval!"}
COUNTS = {
    "candidate": dict(
        example=827,
        theorem=819,
        lemma=94,
        definition=725,
        instance=12,
        inductive=9,
        structure=4,
        abbrev=1,
        eval=524,
    ),
    "gold": dict(
        example=216,
        theorem=265,
        lemma=4,
        definition=227,
        instance=9,
        inductive=3,
        structure=2,
        abbrev=2,
        eval=179,
        evalBang=28,
    ),
}


def parse(paths, build):
    if (build / "lean-toolchain").read_text().strip() != PIN:
        raise ValueError("Unexpected packet toolchain")
    libs = sorted(build.glob(".lake/packages/*/.lake/build/lib/lean"))
    for dependency in ("Mathlib.olean", "Plausible.olean"):
        assert any((lib / dependency).exists() for lib in libs)
    env = {
        **os.environ,
        "LEAN_PATH": os.pathsep.join(map(str, libs)),
        "MASK_FILES": "\n".join(map(str, paths)),
    }
    run = subprocess.run(
        ["lean", "+" + PIN, "-j2", "Mask.lean"],
        cwd=HERE,
        env=env,
        capture_output=True,
        text=True,
        timeout=360,
    )
    if run.returncode:
        raise RuntimeError(run.stderr + run.stdout[:1000])
    return unpack(run.stdout, paths)


def unpack(tree, paths):
    parsed = []
    cmds = []
    for line in tree.splitlines():
        if line == "DONE":
            parsed.append(cmds)
            cmds = []
        elif line.startswith("TREE "):
            cmds.append(
                [
                    (kind.removeprefix("Lean.Parser.Command."), a, b)
                    for _, (kind, (a, b)) in json.loads(line[5:])
                ]
            )
        elif line.strip():
            raise ValueError(line)
    assert len(parsed) == len(paths) and not cmds
    return dict(zip(paths, parsed))


def extract(path, cmds):
    src = path.read_bytes()
    shown, bare = clean(src)
    counts = Counter()
    records = []
    previous = 0
    for nodes in cmds:
        tag, a, b = nodes[0]
        assert 0 <= previous <= a < b <= len(src)
        if previous:
            assert not bare[previous:a].strip(), (path, previous, a)
        else:
            assert all(
                not s.strip() or s.strip().startswith(b"import ")
                for s in shown[:a].splitlines()
            )
        previous = b
        if tag in SKIP:
            if tag != "moduleDoc":
                counts[tag] += 1
            continue
        if tag in KEEP:
            kind = tag
        else:
            assert tag in ("declaration", "lemma", "in"), (path, tag)
            kinds = {x for x, _, _ in nodes} & (
                PROOFS
                | {
                    "definition",
                    "abbrev",
                    "inductive",
                    "structure",
                    "instance",
                    "axiom",
                }
            )
            assert len(kinds) == 1, (path, nodes)
            kind = kinds.pop()
            counts[kind] += 1
            if kind in PROOFS:
                ((value, start, stop),) = [
                    row for row in nodes if row[0].startswith("declVal")
                ]
                assert a < start < stop == b and value in (
                    "declValSimple",
                    "declValEqns",
                ), (path, nodes)
                assert shown[start:b].startswith((b":=", b"|"))
                b = start
        # Keep all non-comment statement text up to the parser's value node.
        text = "\n".join(
            line.rstrip() for line in shown[a:b].decode().splitlines()
        ).strip()
        assert text
        records.append((kind, text))
    assert not bare[previous:].strip()
    expected = Counter(x.decode() for x in DECL.findall(bare))
    actual = Counter({NAMES.get(k, k): v for k, v in counts.items()})
    assert actual == expected, (path, actual, expected)
    outputs = {}
    for mode in ("with_examples", "without_examples"):
        inc = mode == "with_examples"
        text = "\n\n".join(t for k, t in records if inc or k != "example")
        assert not re.search(
            r"(?:#eval|\bnative_decide\b|\bsorry\b|\badmit\b|item[0-9]{3}|agent_[0-9]+\.lean|/Users/)",
            text,
        ), path
        expected_now = expected.copy()
        del expected_now["#eval"], expected_now["#eval!"]
        if not inc:
            del expected_now["example"]
        assert (
            Counter(x.decode() for x in DECL.findall(clean(text.encode())[1]))
            == expected_now
        ), path
        outputs[mode] = text
    assert (outputs["with_examples"] != outputs["without_examples"]) == (
        counts["example"] > 0
    )
    audit = dict(
        source_sha256=digest(src),
        counts=dict(counts),
        commands=len(cmds),
        statement_sha256=digest(
            json.dumps([(k, t) for k, t in records if k in PROOFS], ensure_ascii=False)
        ),
        **{k + "_sha256": digest(t) for k, t in outputs.items()}
    )
    return outputs, audit


def build_outputs(pairs, source_hash, trees):
    text, details = {}, {}
    totals = {"candidate": Counter(), "gold": Counter()}
    for path in sorted(trees):
        outputs, details_one = extract(path, trees[path])
        text[path] = outputs
        role = "gold" if path.parent.name == "gold_lean" else "candidate"
        totals[role].update(details_one["counts"])
        details[digest(path.read_bytes())] = dict(role=role, **details_one)
    assert len(details) == 44 and totals == COUNTS
    masked = {}
    for key, (c, g) in sorted(pairs.items()):
        n = details[digest(c.read_bytes())]["counts"].get("example", 0)
        masked[key] = dict(**text[c], gold=text[g]["with_examples"], n_examples=n)
    changed = [
        k for k, v in masked.items() if v["with_examples"] != v["without_examples"]
    ]
    controls = sorted(k[-3:] for k in masked if k not in changed)
    assert len(changed) == 28 and controls == ["065", "069"]

    def item(n):
        (d,) = (v for k, v in masked.items() if k.endswith("item" + n))
        return d

    graph = item("031")
    assert graph["n_examples"] == 14
    for statement in (
        "example : topologicalSort [[1], [2], []] = some [0, 1, 2]",
        "example : topologicalSort [[], [0]] = some [1, 0]",
    ):
        assert (
            statement in graph["with_examples"]
            and statement not in graph["without_examples"]
        )
    assert (
        "example (xs : List ℝ) (h : Pre xs) : ∃ m, medianLow xs = some m ∧ m ∈ xs ∧"
        in item("070")["with_examples"]
    )
    assert item("094")["n_examples"] == 29
    encoded = json.dumps(masked, ensure_ascii=False, indent=2) + "\n"
    # A changed source or extraction must not silently change the panel.
    assert (
        digest(encoded)
        == "6ead55d170edc235cc06650f55ea0f79a10843ed3d98e5bbd77a66b78d190ca2"
    )
    audit = dict(
        toolchain=PIN,
        source_sha256=source_hash,
        mask_sha256=digest(encoded),
        parser_sha256=digest((HERE / "Mask.lean").read_bytes()),
        extractor_sha256=digest((HERE / "mask.py").read_bytes()),
        policy="Lean syntax only, standard List notation enabled. Keep definition and instance bodies, including embedded tactics. Omit comments, imports, evaluations, theorem, lemma and example proofs.",
        files=len(masked),
        references=len({g for c, g in pairs.values()}),
        changed=len(changed),
        identical=len(controls),
        counts=totals,
        parse_errors=0,
        source_files=details,
    )
    return (
        encoded,
        json.dumps(audit, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    probe = b'example : "--" = "--" /- nested /- := -/ comment -/ := by rfl -- text'
    shown, bare = clean(probe)
    assert len(shown) == len(bare) == len(probe) and shown.count(b'"--"') == 2
    assert b"comment" not in shown and b"text" not in shown and b"--" not in bare
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--packet-build", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = (
        args.root.resolve()
        if args.root
        else next(p for p in HERE.parents if (p / "experiments/README.md").is_file())
    )
    packet, pairs, source_hash = panel(root)
    paths = sorted({p for pair in pairs.values() for p in pair})
    parsed = parse(paths, args.packet_build.resolve() if args.packet_build else packet)
    encoded, audit = build_outputs(pairs, source_hash, parsed)
    args.output.mkdir(exist_ok=True, parents=True)
    (args.output / "masked.json").write_text(encoded)
    (args.output / "mask_audit.json").write_text(audit)
    print("Checked 30 candidates and 14 references. 28 pairs changed, 2 identical.")


if __name__ == "__main__":
    main()
