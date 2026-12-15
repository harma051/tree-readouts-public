"""Independently enumerate the 4 labelled examples and generate a Lean certificate.
Indices here put centers first. Edges are built from explicit binary heap addresses.
Only used to regenerate FourTrees.lean, not relied on by TreeReadout.lean.
"""

from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def adjacency(bits):
    edge = []

    def link(a, b):
        edge.append((a, b))

    for q in range(3):
        link(("s", q), ("s", q + 1))
    for bank in "LR":
        for q in range(4):

            def branch(i):
                return (bank, q, i)

            for j in range(1, 8):
                link(branch(j // 2), branch(j))
            for j in range(q):
                link(branch(4 + j), branch(8 + j))
            for j in range(3):
                link(branch(-j), branch(-j - 1))
            link(branch(-3), ("s", q) if bank == "L" else branch(-4))
            port = q if bank == "L" or bits[q // 2] else q ^ 1
            link(port, branch(0))
    keys = sorted({v for e in edge for v in e if not isinstance(v, int)})
    vertices = list(range(4)) + keys
    assert len(vertices) == 112 and len(edge) == 111
    ix = {v: i for i, v in enumerate(vertices)}
    return [
        sorted(ix[b] for a, b in edge + [(y, x) for x, y in edge] if a == v)
        for v in vertices
    ]


def write():
    s = [
        "import TreeReadout",
        "open TreeReadout",
        "namespace FourTrees",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 16000",
        "def init := List.replicate 112 1",
        "def step (g : List Scores) (x : Scores) : Scores :=",
        "  g.map fun row => (row.map fun i => x[i]?.getD 0).sum",
    ]
    for bits in product((0, 1), repeat=2):
        w = "".join(map(str, bits))
        g = adjacency(bits)
        line = "def g" + w + " : List Scores := " + str(g)
        s.append(line)
        s.append("def v" + w + " := run (step g" + w + ") init 5")
    s.append("def bg := v00.drop 4")
    for w in ("00", "01", "10", "11"):
        b = "[" + ", ".join("true" if i == "1" else "false" for i in w) + "]"
        s.append(
            "theorem front"
            + w
            + " : v"
            + w
            + " = centers 42 "
            + b
            + " ++ bg := by decide +kernel"
        )
    s += [
        "#print axioms front00",
        "#print axioms front01",
        "#print axioms front10",
        "#print axioms front11",
    ]
    from itertools import combinations

    for u, v in combinations(("00", "01", "10", "11"), 2):

        def bit(w):
            return "[" + ", ".join("true" if i == "1" else "false" for i in w) + "]"

        d = 2 * sum(a != b for a, b in zip(u, v))
        name = "pair" + u + "_" + v
        s += [
            f"theorem {name} : D v{u} v{v} = {d} ∧",
            f"    cost (readout 42 v{u} 2) (readout 42 v{v} 2) = {d} := by",
            f"  rw [front{u}, front{v}]",
            "  constructor",
            f"  · exact cube 42 bg {bit(u)} {bit(v)} rfl (.refl _) (.refl _)",
            f"  · exact read_cost 42 bg {bit(u)} {bit(v)} rfl",
            f"#print axioms {name}",
        ]
    s.append("end FourTrees")
    (ROOT.parent / "lean" / "FourTrees.lean").write_text(
        "\n".join(s) + "\n", encoding="utf8", newline="\n"
    )


if __name__ == "__main__":
    write()
