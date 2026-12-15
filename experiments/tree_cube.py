"""Explicit degree-three trees. Python 3.10+ standard library. Run without -O."""

from collections import Counter
from itertools import combinations


def height(d):
    assert d >= 1
    return 1 + (2 * d - 2).bit_length()


def size(d):
    h = height(d)
    return 2 * d * (2 ** (h + 1) + 2 * h + 3) + 2 * d * (2 * d - 1)


def tree(d, word):
    """word uses low bit first. Indices are fixed across switches."""
    assert d >= 1 and 0 <= word < 1 << d
    h = height(d)
    g = []

    def join(u, v):
        g[u].append(v)
        g[v].append(u)

    def new(parent=None):
        i = len(g)
        g.append([])
        if parent is not None:
            join(i, parent)
        return i

    spine = [new() for _ in range(2 * d)]
    for j in range(1, len(spine)):
        join(spine[j - 1], spine[j])

    def port(q, left):
        a = new()
        layer = [new(a)]
        for depth in range(1, h):
            layer = [new(v) for v in layer for _ in range(2)]
        for v in layer[:q]:
            new(v)
        v = a
        for _ in range(h):
            v = new(v)
        if left:
            join(v, spine[q])
        else:
            new(v)
        return a

    L = [port(q, True) for q in range(2 * d)]
    R = [port(q, False) for q in range(2 * d)]
    C = [new(a) for a in L]
    for q, v in enumerate(C):
        # Bit zero means crossed. Bit one means matched.
        join(v, R[q if (word >> (q // 2)) & 1 else q ^ 1])
    assert len(g) == size(d) and max(map(len, g)) == 3
    assert sum(map(len, g)) == 2 * (len(g) - 1)
    seen = {0}
    order = [0]
    for v in order:
        for u in g[v]:
            if u not in seen:
                seen.add(u)
                order.append(u)
    assert len(seen) == len(g)
    return g, L, R, C


def walk(g, x):
    return [sum(x[j] for j in row) for row in g]


def bands(same, mixed):
    result = []
    for i in range(0, len(same), 2):
        a, c = sorted(same[i : i + 2])
        m = mixed[i]
        assert a < m < c and mixed[i + 1] == m
        result.append((a, m, c))
    ordered = sorted(result)
    assert all(b[2] <= e[0] for b, e in zip(ordered, ordered[1:]))
    return result


def pool(counts, intervals):
    # Generic clipped absolute deviation readout. No node identities needed.
    return tuple(
        sum(n * abs(max(a, min(c, x)) - m) for x, n in counts.items())
        for a, m, c in intervals
    )


def distance(x, y):
    # Fast sorted matching using cumulative counts.
    d = prev = balance = 0
    for z in sorted(x.keys() | y.keys()):
        d += abs(balance) * (z - prev)
        balance += x[z] - y[z]
        prev = z
    assert balance == 0
    return d


def check(d):
    t = height(d) + 2
    g, L, R, C = tree(d, (1 << d) - 1)
    reference = [[1] * len(g)]
    for _ in range(t):
        reference.append(walk(g, reference[-1]))
    same = reference[t][-2 * d :]
    mixed = [
        sum(same[j : j + 2]) // 2 for j in range(0, len(same), 2) for _ in range(2)
    ]
    intervals = bands(same, mixed)
    assert all(c - a == 2 for a, m, c in intervals)
    hist = []
    vectors = []
    totals = set()
    for w in range(1 << d):
        g, L, R, C = tree(d, w)
        x = [1] * len(g)
        total = []
        for r in range(1, 2 * t + 1):
            x = walk(g, x)
            total.append(sum(x))
            if r < t:
                assert x == reference[r]
            if r == t:
                assert x[: -2 * d] == reference[t][: -2 * d]
                assert x[-2 * d :] == [
                    same[q] if w >> (q // 2) & 1 else mixed[q] for q in range(2 * d)
                ]
                hist.append(Counter(x))
                vectors.append(pool(hist[-1], intervals))
                assert sum(v * v for v in x) == sum(v * v for v in reference[t]) - 2 * (
                    d - w.bit_count()
                )
        totals.add(tuple(total[:-1]))
        assert total[-1] == sum(v * v for v in reference[t]) - 2 * (d - w.bit_count())
    assert len(totals) == 1
    for a, b in combinations(range(1 << d), 2):
        D = 2 * (a ^ b).bit_count()
        assert distance(hist[a], hist[b]) == D
        assert sum(abs(x - y) for x, y in zip(vectors[a], vectors[b])) == D
    return dict(
        d=d,
        n=len(g),
        round=t,
        trees=1 << d,
        pairs=(1 << d) * ((1 << d) - 1) // 2,
        first_band=intervals[0][0],
        last_band=intervals[-1][-1],
        sum_at_t=next(iter(totals))[t - 1],
        common_totals_through=2 * t - 1,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    for d in range(1, 9):
        print(check(d), flush=True)
