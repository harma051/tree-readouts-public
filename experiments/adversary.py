"""Second implementation, stdlib. No calls to tree_cube or its distance function."""

from itertools import combinations, product
from math import comb
from random import Random

from finite_check import adjacency


def generate(d, mask, twist=False, shorten=False):
    h = (2 * d - 2).bit_length() + 1
    # Construct the graph via an edge list, indexing each binary branch as a heap.
    edges = []

    def link(a, b):
        edges.append((a, b))

    for i in range(1, 2 * d):
        link(("spine", i - 1), ("spine", i))
    for j in range(2 * d):
        for bank in (0, 1):

            def v(i):
                return (bank, j, i)

            for i in range(1, 2**h):
                link(v(i // 2), v(i))
            last = list(range(2 ** (h - 1), 2**h))
            if twist:
                Random(100 * j + bank).shuffle(last)
            for i in last[:j]:
                link(v(i), v(2 * i))
            end = h - int(shorten)
            for p in range(end):
                link(v(-p), v(-p - 1))
            link(v(-end), v(-end - 1) if bank else ("spine", j))
            link(v(0), j if not bank or mask >> (j // 2) & 1 else j ^ 1)
    nodes = list(range(2 * d)) + sorted(
        {v for e in edges for v in e if not isinstance(v, int)}, key=str
    )
    ix = {v: i for i, v in enumerate(nodes)}
    edges = [(ix[u], ix[v]) for u, v in edges]
    rows = [set() for _ in nodes]
    for u, v in edges:
        assert u != v and u not in rows[v]
        rows[u].add(v)
        rows[v].add(u)
    assert len(edges) == len(rows) - 1 and max(map(len, rows)) == 3
    q = [0]
    seen = {0}
    for i in q:
        q.extend(rows[i] - seen)
        seen.update(rows[i])
    assert len(seen) == len(nodes)
    return edges, len(nodes), h + 2


def score(d, w, twist=False, shorten=False):
    edges, n, t = generate(d, w, twist, shorten)
    x = [1] * n
    totals = []
    for k in range(1, 2 * t + 1):
        y = [0] * n
        for a, b in edges:
            y[a] += x[b]
            y[b] += x[a]
        x = y
        totals.append(sum(x))
        if k == t:
            target = sorted(x)
    return target, totals


def exhaustive_or_sample(d):
    if d <= 5:
        return list(range(2**d))
    rnd = Random(31415 + d)
    return sorted(
        {
            0,
            2**d - 1,
            *[1 << i for i in range(d)],
            *[rnd.getrandbits(d) for _ in range(8)],
        }
    )


def stress():
    total = 0
    for d in (1, 2, 3, 4, 5, 9, 16, 32):
        words = exhaustive_or_sample(d)
        for twist in (False, True):
            rows = {w: score(d, w, twist) for w in words}
            for a, b in combinations(words, 2):
                x, s = rows[a]
                y, u = rows[b]
                assert (
                    sum(abs(p - q) for p, q in zip(x, y, strict=True))
                    == 2 * (a ^ b).bit_count()
                )
                assert s[:-1] == u[:-1]
                assert s[-1] - u[-1] == 2 * (a.bit_count() - b.bit_count())
                total += 1
        print(d, len(words), "per layout", len(x), "vertices")
    print("Paired checks", total)
    # The branch-type geometry in the proof needs disjoint intervals.
    # Two equal switches with the same center levels have colliding mixed words.
    assert sorted([0, 2, 1, 1]) == sorted([1, 1, 0, 2])
    for bits in product((0, 1), repeat=2):
        g = adjacency(bits)
        assert len(g) == 112 and sum(map(len, g)) == 222
        assert max(map(len, g)) == 3 and all(len(row) == len(set(row)) for row in g)
        assert all(i != j and i in g[j] for i, row in enumerate(g) for j in row)
        seen = {0}
        for _ in range(112):
            seen |= {j for i in seen for j in g[i]}
        assert len(seen) == 112
    print("All four explicit Lean inputs are simple trees.")

    # A later difference certifies nonisomorphism without a graph library.
    def short(w):
        edges, n, t = generate(2, w, shorten=True)
        x = [1] * n
        for k in range(1, t + 2):
            y = [0] * n
            for a, b in edges:
                y[a] += x[b]
                y[b] += x[a]
            x = y
            if k == t:
                centers = x[:4]
        return centers, sorted(x)

    x, u = short(0)
    y, v = short(2)
    assert x == [84, 85, 89, 88] and y == [84, 85, 88, 89]
    assert sum(abs(a - b) for a, b in zip(u, v)) == 4
    print("At round five", x, y, "and round-six distance 4")
    # Look for failure after bringing the spine one step closer.
    for d in (2, 3, 4):
        r = [score(d, w, shorten=True) for w in range(1 << d)]
        for a, b in combinations(range(1 << d), 2):
            dist = sum(abs(x - y) for x, y in zip(r[a][0], r[b][0]))
            if dist != 2 * (a ^ b).bit_count():
                print(
                    "Short-tail counterexample", d, a, b, dist, 2 * (a ^ b).bit_count()
                )
                return
    print("No short-tail failure in this grid")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    stress()
    for d in (2, 4, 6, 8, 12):
        bw = sum(comb(i, i // 2) for i in range(d))
        print("d", d, "bandwidth", bw, "odd lower bound", bw | 1)
