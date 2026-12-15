"""Reproduce the local and global overlap examples with rerooted histograms."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from centers import halves, join
from distance import shells, step


def price(r):
    return (14 * 4**r - 2) // 3


def graft(g, a, b):
    g[a].append(b)
    g[b].append(a)


def stretch(pair, distance):
    g = join(pair)
    y = g[0].pop()
    g[y].remove(0)
    v = 0
    for _ in range(distance - 1):
        g.append([])
        graft(g, v, len(g) - 1)
        v = len(g) - 1
    graft(g, v, y)
    return g, y


def padded(pair, extra):
    if not extra:
        return join(pair)
    g, _ = stretch(pair, 2)
    center = len(g) - 1
    for _ in range(extra - 1):
        g.append([])
        graft(g, center, len(g) - 1)
    return g


def check(r, d, extra):
    single, y = stretch(halves(r - 1), d)
    colors = [0] * len(single)
    for _ in range(r):
        colors = step(single, colors, {})
        assert colors[0] == colors[y]
    h = shells(single, colors)
    assert (h[0] - h[y]).total() == (h[y] - h[0]).total() == 2 * price(r - 1)
    assert (h[0] & h[y]).total() == d + 1

    graphs = [padded(pair, extra) for pair in halves(r - 1)]
    n = price(r - 1) + extra
    assert all(len(g) == n for g in graphs)
    rows = [[0] * n for _ in graphs]
    for i in range(1, r + 2):
        palette = {}
        rows = [step(g, c, palette) for g, c in zip(graphs, rows)]
        matched = (Counter(rows[0]) & Counter(rows[1])).total()
        assert matched == (n if i < r else extra if i == r else 0)
        if i == r and extra:
            center = price(r - 1)
            assert rows[0][center] == rows[1][center]
            a, b = [shells(g, c)[center] for g, c in zip(graphs, rows)]
            assert (a - b).total() == (b - a).total() == price(r - 1)


def census(limit):
    """Optional independent audit of the first-round distance exception."""
    import networkx as nx
    minima = {}
    for n in range(2, limit + 1):
        count = 0
        for g in nx.nonisomorphic_trees(n):
            count += 1

            def rooted(x, parent=None):
                return tuple(sorted(rooted(z, x) for z in g[x] if z != parent))

            lengths = dict(nx.all_pairs_shortest_path_length(g))
            rows = {x: sorted(d.values()) for x, d in lengths.items()}
            for x, y in combinations(g, 2):
                if rows[x] == rows[y] and rooted(x) != rooted(y):
                    d = lengths[x][y]
                    assert n >= d + (7 if d >= 3 and d % 2 else 9)
                    minima.setdefault(d, n)
        print(f"Order {n}, {count} trees checked")
    expected = {d: d + (7 if d >= 3 and d % 2 else 9) for d in range(1, limit)}
    assert minima == {d: m for d, m in expected.items() if m <= limit}
    print("Observed minimum orders by distance", dict(sorted(minima.items())))


def draw():
    """The two 19-vertex trees, with and without the edge joining their roots."""
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 464" '
           'role="img" aria-labelledby="title desc">',
           '<title id="title">The two sharp costs in round three</title>',
           '<desc id="desc">Joining two 19-vertex trees by an edge between '
           'their centers doubles the loss per input row from 18 to 36.</desc>',
           '<rect width="960" height="464" rx="16" fill="#f7f8f5"/>',
           '<path d="M22 232H938" stroke="#c7d1cf" stroke-width="2"/>',
           '<g font-family="sans-serif" fill="#152d35">']

    for row, (title, subtitle) in enumerate([
        ("One tree on 38 vertices", "36 unmatched entries per row"),
        ("Two trees on 19 vertices each", "18 unmatched entries per row"),
    ]):
        mid = 116 + 232 * row
        out += [f'<text x="24" y="{mid-13}" font-size="19" font-weight="bold">{title}</text>',
                f'<text x="24" y="{mid+17}" font-size="18" fill="#a03821">{subtitle}</text>']
        lines, dots = [], []

        def edge(x, y, u, v, color="#81949b"):
            lines.append(f'<path d="M{x} {y}L{u} {v}" stroke="{color}" stroke-width="3"/>')

        def paint(tree, x, y, height, sign, label=""):
            color = "#006b62" if label else "#b64024"
            radius = 10 if label else 6
            dots.append(f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{color}"/>')
            if label:
                dots.append(f'<text x="{x}" y="{y-17}" text-anchor="middle" '
                            f'font-size="20" font-style="italic">{label}</text>')
            for i, child in enumerate(tree):
                u = x + sign * 77
                v = y + height * ((i + 0.5) / len(tree) - 0.5)
                edge(x, y, u, v)
                paint(child, u, v, height / len(tree), sign)

        if not row:
            edge(595, mid, 675, mid, "#006b62")
        a, b = halves(1)
        paint(a, 595, mid, 208, -1, "x")
        paint(b, 675, mid, 208, 1, "y")
        assert len(lines) == 37 - row and len(dots) == 40
        out.extend(lines + dots)
    out.append("</g></svg>")
    Path(__file__).with_suffix(".svg").write_text(
        "\n".join(out) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=int, help="Enumerate through this order with NetworkX")
    parser.add_argument("--draw", action="store_true")
    args = parser.parse_args()
    for r in range(2, 5):
        for d, extra in [(1, 0), (2, 1), (3, 2), (8, 26), (11, 30)]:
            check(r, d, extra)
        print(f"After {r} ties, losses {2 * price(r-1)} and {price(r-1)} verified")
    if args.draw:
        draw()
    if args.census:
        census(args.census)
