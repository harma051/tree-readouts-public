"""Check the first diagonal and trace discrepancies by integer walk counts."""

from argparse import ArgumentParser
from collections import Counter

from centers import first, halves, join
from distance import shells
from eighteen import seven


def diagonal(graph, length):
    rows = []
    for v in range(len(graph)):
        counts = [int(i == v) for i in range(len(graph))]
        row = [1]
        for _ in range(length):
            counts = [sum(counts[y] for y in nbrs) for nbrs in graph]
            row.append(counts[v])
        rows.append(row)
    return rows


def cutoffs(r, graphs, rows, j, starts=(False, True)):
    """Test both ends of every interval for the requested initial labels."""
    ecc = [[max(d for d, _ in row) for row in shells(g, [0]*len(g))]
           for g in graphs]
    ends = {0, j, j+1}
    for k in range(r+1):
        threshold = 4*2**(r-k)-2
        ends.update([threshold-1, threshold])
    for limit in sorted(ends):
        expected = next(k for k in range(r+2)
                        if k > r or limit >= 4*2**(r-k)-2)
        for supplied in starts:
            colors = [[(e if supplied else 0, tuple(v[:limit+1]))
                       for e, v in zip(es, vs)] for es, vs in zip(ecc, rows)]
            assert first(graphs, colors, r+1) == expected, (r, limit, supplied)


def balance(rows, j):
    """Signed comparison of trace and squared diagonal sums."""
    for i in range(j+1):
        traces = [sum(v[2*i] for v in t) for t in rows]
        squares = [sum(v[i]**2 for v in t) for t in rows]
        assert traces[0]-traces[1] == i*(squares[0]-squares[1])


def check_orbit(graph, x, y, j, c):
    rows = diagonal(graph, j)
    assert rows[x][:j] == rows[y][:j]
    assert abs(rows[x][j]-rows[y][j]) == c


def long_arm_tree():
    # A path of seven edges with a two-edge branch at vertex three.
    g = [[] for _ in range(10)]
    for x, y in [(i, i+1) for i in range(7)] + [(3, 8), (8, 9)]:
        g[x].append(y)
        g[y].append(x)
    return g


def diameter_seven():
    graphs = [join(pair) for pair in seven()]
    rows = [diagonal(g, 12) for g in graphs]
    cutoffs(1, graphs, rows, 6, starts=(False,))
    balance(rows, 6)
    a, b = [Counter(v[6] for v in t) for t in rows]
    assert a-b == Counter([104, 104]) and b-a == Counter([102, 106])
    assert all(sum(v[i] for v in rows[0]) == sum(v[i] for v in rows[1])
               for i in range(12))
    assert sum(v[12] for v in rows[1])-sum(v[12] for v in rows[0]) == 48
    g = long_arm_tree()
    check_orbit(g, 5, 8, 6, 2)
    print("diameter seven   [104, 104] -> [102, 106]   first trace gap=48 at 12")


def check(r):
    j, c = 4*2**r-2, 2**(2**r-1)
    graphs = [join(pair) for pair in halves(r)]
    rows = [diagonal(g, 2*j) for g in graphs]
    cutoffs(r, graphs, rows, j)
    balance(rows, j)
    single = join(halves(r-1))
    check_orbit(single, 0, single[0][-1], j, c)
    short = [Counter(tuple(v[:j]) for v in a) for a in rows]
    assert short[0] == short[1]
    changes = []
    for g, a in zip(graphs, rows):
        centers = (0, g[0][-1])
        changes.append([a[x][j] for x in centers])
    x, y = changes[1]
    assert x == y and changes[0] == [x+c, x-c]
    h, k = [Counter(v[j] for v in a) for a in rows]
    assert h-k == Counter([x+c, x-c]) and k-h == Counter([x, x])
    traces = [[sum(col) for col in zip(*a)] for a in rows]
    assert traces[0][:-1] == traces[1][:-1]
    gap = traces[0][-1]-traces[1][-1]
    assert gap == 2*j*c*c
    print(f"r={r}   n={len(graphs[0])}   length {j}: {changes[1]} -> "
          f"{changes[0]}   first trace gap={gap} at {2*j}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=3)
    diameter_seven()
    for index in range(1, parser.parse_args().rounds+1):
        check(index)
