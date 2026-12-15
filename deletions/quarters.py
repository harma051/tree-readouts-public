"""Check the quarter counts of the recursive minimum pairs and draw r=2."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from centers import halves, join
from distance import step


def partition(g):
    """Return the two central vertices and assign every other vertex a side."""
    centers = (0, g[0][-1])
    side = {}

    def visit(x, parent, k):
        if x not in centers:
            side[x] = k
        for y in g[x]:
            if y != parent:
                visit(y, x, k)

    visit(*centers, 0)
    visit(*reversed(centers), 1)
    return centers, side


def audit(r):
    graphs = [join(forest) for forest in halves(r)]
    colors = [[0] * len(g) for g in graphs]
    for _ in range(r):
        palette = {}
        colors = [step(g, c, palette) for g, c in zip(graphs, colors)]
        assert Counter(colors[0]) == Counter(colors[1])
    counts = []
    centers = []
    for g, c in zip(graphs, colors):
        edge, sides = partition(g)
        assert max(map(len, g)) == 5 and all(len(g[x]) == 5 for x in edge)
        centers.extend(c[x] for x in edge)
        counts.append([Counter(c[x] for x, s in sides.items() if k == s)
                       for k in (0, 1)])
    assert len(set(centers)) == 1
    assert all(centers[0] not in side for tree in counts for side in tree)

    # Independently minimize and maximize each cell over all matchings.
    # Within a color of multiplicity t the intersection of sets of
    # cardinalities a,b ranges between max(0,a+b-t) and min(a,b).
    total = counts[0][0] + counts[0][1]
    quarter = (14 * 4**(r-1) - 2) // 3
    for left in counts[0]:
        for right in counts[1]:
            least = sum(max(0, left[c] + right[c] - t) for c, t in total.items())
            most = (left & right).total()
            assert least == most == quarter
    print(f"r={r}, order {len(graphs[0])}, all four cells forced to {quarter}")


def draw():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1100 538" '
           'role="img" aria-labelledby="title desc">',
           '<title id="title">How a matching redistributes four groups of 18</title>',
           '<desc id="desc">The two 74-vertex trees. P and Q occupy the upper half '
           'of the left tree, R and S the lower half. The right tree groups P with R '
           'and Q with S. Letters show one possible matching.</desc>',
           '<rect width="1100" height="538" rx="16" fill="#f7f8f5"/>',
           '<path d="M550 18V520" stroke="#bccbc6" stroke-width="2"/>',
           '<g font-family="sans-serif" text-anchor="middle">']
    ink = "#193541"
    colors = {"P": "#006b62", "Q": "#6846a1", "R": "#b3421b", "S": "#1f659b"}
    blocks = {}
    links, points = [], []

    def edge(x, y, a, b):
        links.append(f'<path d="M{x} {y}L{a} {b}" stroke="#85969f" stroke-width="2.6"/>')

    def point(x, y, color, size):
        points.append(f'<circle cx="{x}" cy="{y}" r="{size}" fill="{color}"/>')

    def branch(tree, x, y, step_y, span, label):
        point(x, y, colors[label], 5.8)
        for i, child in enumerate(tree):
            xx = x + (i + 0.5 - len(tree) / 2) * span / len(tree)
            edge(x, y, xx, y + step_y)
            branch(child, xx, y + step_y, step_y, span / len(tree), label)

    for col, (tree, groups) in enumerate(zip(halves(2), ("PQRS", "PRQS"))):
        mid = 275 + col * 550
        edge(mid, 241, mid, 297)
        out.append(f'<text x="{mid - 190}" y="277" font-size="19" font-weight="bold" '
                   f'fill="{ink}">TREE {col + 1}</text>')
        for k, sign in enumerate((-1, 1)):
            cy = 269 + sign * 28
            point(mid, cy, ink, 8)
            for j in range(2):
                label = groups[2 * k + j]
                forest = tree[k][2*j:2*j+2]
                assert blocks.setdefault(label, forest) == forest
                cx = mid + (2*j - 1)*128
                out.append(f'<text x="{cx}" y="{276 + sign*239}" fill="{colors[label]}" '
                           f'font-size="19" font-weight="bold">{label} · 18</text>')
                before = len(points)
                for offset, root in zip((-64, 64), forest):
                    edge(mid, cy, cx+offset, cy + sign*58)
                    branch(root, cx+offset, cy + sign*58, sign*58, 120, label)
                assert len(points) - before == 18
    assert len(links) == 146 and len(points) == 148
    out.extend(links + points)
    out.append("</g></svg>")
    Path(__file__).with_suffix(".svg").write_text(
        "\n".join(out) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--draw", action="store_true")
    if parser.parse_args().draw:
        draw()
    for n in range(2, 5):
        audit(n)
