"""Draw and check the four trees in Eighteen.lean. Python 3.10+."""

import argparse
from collections import Counter
from pathlib import Path
from centers import halves, join
from distance import compare


def seven():
    leaf = ()
    edge = (leaf,)
    fork = (leaf, leaf)
    path = (edge,)
    a = (fork, edge, leaf)
    b = (edge, edge, leaf)
    c = (edge, edge, edge)
    d = (fork, leaf, leaf)
    return ((a,), (b, path)), ((c,), (d, path))


def profiles(graph):
    """One exact polynomial per vertex, evaluated at a base above the order."""
    n = len(graph)
    base = n+1
    parent = [-1]*n
    order = [0]
    for x in order:
        for y in graph[x]:
            if y != parent[x]:
                parent[y] = x
                order.append(y)
    values = [1]*n
    for y in reversed(order[1:]):
        values[parent[y]] += base*values[y]
    for y in order[1:]:
        values[y] += base*(values[parent[y]]-base*values[y])
    return tuple(sorted(values))


def check_match_1997():
    """Diudea et al., MATCH 35 (1997), p. 136, Fig. 2(a), graphs 2 and 3.

    Number the bottom zigzag from 0 through 7, left to right. The extra
    edges list every bend, junction and tip. Images use join() numbering.
    """
    zigzag = [(i, i+1) for i in range(7)]
    for number, branches, images, side in (
        (2, [(3,8), (8,9), (8,10), (8,11), (11,12), (11,13),
             (5,14), (14,15), (5,16), (16,17)],
         [17,16,15,8,0,1,4,5,9,13,14,10,11,12,6,7,2,3], 1),
        (3, [(3,8), (8,9), (8,10), (10,11), (8,12), (12,13),
             (5,14), (5,15), (15,16), (15,17)],
         [17,16,15,8,0,1,5,6,9,14,10,11,12,13,7,2,3,4], 0),
    ):
        graph = join(seven()[side])
        assert sorted(images) == list(range(len(graph)))
        mapped = {tuple(sorted((images[i], images[j]))) for i, j in zigzag + branches}
        assert len(mapped) == 17
        assert mapped == {(i, j) for i, ns in enumerate(graph) for j in ns if i < j}
        print(f"MATCH graph {number} matches the {('left', 'right')[side]} tree (17 edges)")


def twenty():
    leaf = ()
    edge = (leaf,)
    a = (leaf, (leaf, leaf))
    b = (edge, edge)

    def halves_at(x, y):
        return ((edge, x),), ((edge,), (leaf, y))

    return halves_at(a, b), halves_at(b, a)


def next_cases():
    """Check all 19-vertex trees and all subcubic trees of orders 20 and 21."""
    import networkx as nx
    first, second = halves(1)
    # Attach one center above each of the two forests in turn.
    nineteen = [join(((x,), y)) for x, y in (first, second)]
    subcubic = [join(pair) for pair in twenty()]
    for graphs in (nineteen, subcubic):
        assert profiles(graphs[0]) == profiles(graphs[1])
        assert compare(graphs, 2) == 2
    for n, cap, expected in (
        (19, 18, {profiles(nineteen[0]): 2}),
        (20, 3, {profiles(subcubic[0]): 2}),
        (21, 3, {}),
    ):
        seen = Counter()
        for g in nx.nonisomorphic_trees(n):
            if cap < n-1 and any(v > cap for _, v in g.degree()):
                continue
            seen[profiles([list(g[i]) for i in range(n)])] += 1
        hits = {p: m for p, m in seen.items() if m > 1}
        print(n, cap, sum(seen.values()), len(hits), flush=True)
        assert hits == expected


def census():
    """Independent diagnostic. Lean verifies both pairs without enumeration."""
    import networkx as nx
    for n in range(2, 19):
        seen = Counter()
        for g in nx.nonisomorphic_trees(n):
            seen[profiles([list(g[i]) for i in range(n)])] += 1
        hits = {p: m for p, m in seen.items() if m > 1}
        print(n, sum(seen.values()), len(hits), flush=True)
        if n < 18:
            assert not hits
        else:
            assert hits == {profiles(join(pair[0])): 2 for pair in (halves(1), seven())}


def draw():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 634" role="img" '
           'aria-labelledby="title desc">',
           '<title id="title">Two pairs of trees on 18 vertices</title>',
           '<desc id="desc">Each row has identical distance degree sequences. '
           'The upper pair has diameter five and the lower pair diameter seven.</desc>',
           '<rect width="1080" height="634" rx="18" fill="#f6f7f5"/>',
           '<path d="M540 57V285 M540 368V596" stroke="#d2d9dc" stroke-width="2"/>']

    def paint(pair, x, y):
        vertices, lines = [], []

        def line(u, v):
            lines.append(f'<line x1="{u[0]}" y1="{u[1]}" x2="{v[0]}" y2="{v[1]}"/>')

        def weight(t):
            return sum(map(weight, t)) if t else 1

        def add(t, depth, side, pos):
            point = (x+side*(29+depth*67), round(pos, 2))
            vertices.append((point, depth, len(t)+1))
            scale = 194 / weight(pair[0 if side < 0 else 1])
            top = pos-weight(t)*scale/2
            for child in t:
                height = weight(child)*scale
                line(point, add(child, depth+1, side, top+height/2))
                top += height
            return point

        line(add(pair[0], 0, -1, y), add(pair[1], 0, 1, y))
        assert len(vertices) == 18 and len(lines) == 17
        out.append('<g stroke="#536c80" stroke-width="3.5">')
        out.extend(lines)
        out.append('</g>')
        for (cx, cy), depth, degree in vertices:
            color = '#b54621' if degree >= 4 else '#103e55' if depth == 0 else '#237d79'
            radius = 9 if degree >= 4 else 7
            out.append(f'<circle cx="{cx}" cy="{cy}" r="{radius}" fill="{color}"/>')

    for i, pair in enumerate((halves(1), seven())):
        y = 38+i*308
        out.append(f'<text x="32" y="{y}" font-family="sans-serif" font-weight="bold" '
                   f'font-size="22" fill="#15374a">Diameter {5+i*2}</text>')
        paint(pair[0], 270, y+132)
        paint(pair[1], 810, y+132)
    out += ['<circle cx="40" cy="606" r="7" fill="#b54621"/>',
            '<text x="58" y="612" font-family="sans-serif" font-size="18" '
            'fill="#15374a">Vertices of maximum degree in each tree</text>', '</svg>']
    Path(__file__).with_suffix(".svg").write_text("\n".join(out)+"\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draw", action="store_true")
    parser.add_argument("--census", action="store_true")
    parser.add_argument("--extended", action="store_true",
                        help="also check order 19 and subcubic orders 20 and 21")
    args = parser.parse_args()
    for pair in (halves(1), seven()):
        left, right = map(join, pair)
        assert len(left) == len(right) == 18
        assert profiles(left) == profiles(right)
        assert compare([left, right], 2) == 2
    check_match_1997()
    if args.draw:
        draw()
    if args.census:
        census()
    if args.extended:
        next_cases()
