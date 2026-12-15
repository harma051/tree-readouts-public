"""Rebuild the Lean proofs in isolation, audit axioms, then compare with Python."""

import ast
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from uuid import uuid4

from experiments import compact_cube, tree_cube

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "lean"
MODULES = (
    "TreeReadout",
    "WalkTree",
    "Switches",
    "Signals",
    "TreeCube",
    "Family",
    "Vertices",
    "GraphTheorem",
    "Certified",
    "Audit",
    "Dimension",
    "FourTrees",
)
REPORTS = {"TreeReadout": 4, "Audit": 30, "Dimension": 2, "FourTrees": 10}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def audit(name, output):
    lines = [
        line
        for line in output.splitlines()
        if "depends on axioms:" in line or "does not depend on any axioms" in line
    ]
    require(len(lines) == REPORTS.get(name, 0), f"{name}: incomplete axiom report")
    if name == "Audit":
        require(
            any("'WalkTree.certified'" in line for line in lines),
            "Missing main theorem",
        )
    for line in lines:
        if "depends on axioms:" in line:
            used = set(line.split("[")[1].rstrip("]").split(", "))
            require(used <= ALLOWED, line)
    return len(lines)


def compare(output):
    """Check every word at dimensions one through six in both layouts."""
    layouts = {"0": compact_cube, "1": tree_cube}
    expected = {(p, d, w) for p in layouts for d in range(1, 7) for w in range(1 << d)}
    for line in output.splitlines():
        prefix, d, word, t, base, total, values = line.split(" ", 6)
        d, word, t, base, total = map(int, (d, word, t, base, total))
        key = prefix, d, word
        require(key in expected, f"{key}: duplicate or unexpected case")
        expected.remove(key)
        require(t == tree_cube.height(d) + 1 + int(prefix), f"{key}: depth")
        graph, left, right, _ = layouts[prefix].tree(d, word)
        scores = [1] * len(graph)
        for k in range(1, 2 * t + 1):
            scores = tree_cube.walk(graph, scores)
            if k == t - 1:
                for bank in (left, right):
                    require(
                        [scores[i] for i in bank] == list(range(base, base + 2 * d)),
                        f"{key}: port scores",
                    )
            if k == t:
                require(
                    sorted(scores) == sorted(ast.literal_eval(values)), f"{key}: scores"
                )
        require(sum(scores) == total, f"{key}: total")
    require(not expected, f"Missing cases: {sorted(expected)}")
    print(
        "PASS: 252 trees across both layouts. Depth, ports, sorted scores and totals agree."
    )


def verify(lean, build):
    shutil.copyfile(ROOT / "lean-toolchain", build / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(build))

    def run(*args):
        result = subprocess.run(
            [lean, *args],
            env=env,
            cwd=build,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf8",
            errors="replace",
        )
        if result.returncode:
            print(result.stdout)
            raise SystemExit(result.returncode)
        return result.stdout

    version = run("--version").strip()
    print(version, flush=True)
    require("version 4.19.0," in version, "Expected Lean 4.19.0")
    reports = 0
    for name in MODULES:
        file = name + ".lean"
        data = (SOURCE / file).read_bytes()
        print(file, hashlib.sha256(data).hexdigest(), flush=True)
        require(
            not re.search(
                rb"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", data
            ),
            f"{file}: forbidden keyword",
        )
        (build / file).write_bytes(data)
        output = run("-DwarningAsError=true", "-o", name + ".olean", file)
        print(output, end="", flush=True)
        reports += audit(name, output)
    print(
        f"PASS: {len(MODULES)} proof and audit modules, {reports} dependency reports.",
        flush=True,
    )

    # Compare.lean runs only after the proof build and cannot affect it.
    shutil.copyfile(SOURCE / "Compare.lean", build / "Compare.lean")
    compare(run("-DwarningAsError=true", "Compare.lean"))


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python verify.py [path-to-lean]")
    executable = shutil.which(sys.argv[1] if len(sys.argv) == 2 else "lean")
    if not executable:
        raise SystemExit("Install Lean 4.19.0 or supply its path as an argument.")
    build = ROOT / (".proof-" + uuid4().hex)
    build.mkdir()
    try:
        verify(os.path.abspath(executable), build)
    finally:
        for file in build.iterdir():
            file.unlink()
        build.rmdir()
