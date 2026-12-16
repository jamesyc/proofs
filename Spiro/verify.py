#!/usr/bin/env python3
"""Reproducible source checks, regression examples and two independent comparisons."""
from itertools import product
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def run(*cmd, out=None):
    print("+", *map(str, cmd), flush=True)
    return subprocess.run(cmd, cwd=ROOT, check=True, stdout=out, text=True)


def sources():
    config = json.loads((ROOT / "comparator.json").read_text())
    assert config["challenge_module"] == "Challenge"
    assert config["solution_module"] == "Solution"
    assert config["theorem_names"] == ["Spiro.upper", "Spiro.attained"]
    assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()
    statement = (ROOT / "Spiro/Statement.lean").read_text()
    assert challenge.split("/- The first claim")[0].rstrip() == statement.rsplit("end Spiro", 1)[0].rstrip()
    assert len(re.findall(r"(?m)^  sorry$", challenge)) == 2
    for name in config["theorem_names"]:
        start = "theorem " + name.split(".")[-1] + " "
        assert challenge.split(start)[1].split(":= by")[0] == solution.split(start)[1].split(":= by")[0]
    for src in [ROOT / "Solution.lean", *(ROOT / "Spiro").glob("*.lean")]:
        text = src.read_text()
        assert text.startswith("module\n"), src
        assert not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|partial)\b|import Challenge",
                             re.sub(r"/-[\s\S]*?-/", "", text)), src
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    deps = {entry["name"]: entry["rev"] for entry in lock["packages"]}
    assert deps["mathlib"] == "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"
    assert len(deps) == 9 and all(re.fullmatch(r"[0-9a-f]{40}", rev) for rev in deps.values())
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0"
    print("Identical definitions and theorem types; proof-source and dependency checks passed.")
    return config


def sample(n, edges, signs):
    adj = [[] for _ in range(n)]
    for (u, v), s in zip(edges, signs, strict=True):
        adj[u].append((v, s))
        adj[v].append((u, s))
    def row(i):
        sums = {i: 0}
        todo = [i]
        while todo:
            v = todo.pop()
            for w, s in adj[v]:
                if w not in sums:
                    sums[w] = sums[v] + s
                    todo.append(w)
        assert len(sums) == n
        return sums
    matrix = [row(i) for i in range(n)]
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(n))
    assert all(matrix[i][i] == 0 for i in range(n))
    return sum(abs(matrix[i][j]) for i in range(n) for j in range(i + 1, n))


def examples():
    assert sample(2, [(0, 1)], [-1]) == 1
    assert sample(3, [(0, 1), (1, 2)], [1, -1]) == 2
    for name, edges, expected in [
        ("star", [(0, i) for i in range(1, 5)], 8),
        ("balanced double star", [(0, 1), (0, 2), (1, 3), (1, 4)], 8),
        ("path", [(i, i + 1) for i in range(4)], 6),
    ]:
        best = min(sample(5, edges, s) for s in product([-1, 1], repeat=4))
        assert best == expected
        print(f"Five-vertex {name}: minimum unordered score {best}")


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the assertions are active")
    config = sources()
    examples()
    if "--source-only" in sys.argv:
        return
    run("lake", "build", "Challenge")
    run("lake", "build", "Solution")
    output = run("lake", "env", "lean", "Audit.lean", out=subprocess.PIPE).stdout
    print(output)
    for name in config["theorem_names"]:
        matches = re.findall("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", output)
        assert len(matches) == 1 and set(matches[0].split(", ")) == set(config["permitted_axioms"])
    with tempfile.TemporaryDirectory(prefix="spiro-check-") as d:
        challenge, solution = [Path(d) / (s + ".ndjson") for s in ("Challenge", "Solution")]
        for path in (challenge, solution):
            with path.open("w") as out:
                run("lake", "env", "leanexport", path.stem, "--", *config["theorem_names"], out=out)
        for kernel in ("leanchecker", "leanchecker-paranoid"):
            run("lake", "env", kernel, "--from-export", solution)
        for checker in ("con-ron", "con-leche"):
            run("lake", "env", checker, "--verified", "--jobs=4", "--compare", challenge, solution)
    print("All checks passed.")


if __name__ == "__main__":
    main()
