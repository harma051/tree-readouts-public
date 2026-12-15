"""Independent q=3 check on every unordered pair in each 119-vertex tree.
Use exact integer matrix powers, no pairing algorithm from the proof.
"""
from collections import Counter
from itertools import combinations
from threshold import tree


def signatures():
    graphs = [tree(3, y) for y in (0, 1)]
    n = len(graphs[0][0])
    # One column per vertex plus the all-ones column.
    a = [[[int(i == j) for j in range(n)] + [1] for i in range(n)]
         for _ in graphs]
    labels = [[[0] * (n + 1) for _ in range(n + 1)] for _ in graphs]
    for _ in range(2 * n):
        # Joint lossless interning of all walk sequences so far.
        ids = {}
        for s, (g, _) in enumerate(graphs):
            rows = a[s]
            sums = [sum(col) for col in zip(*rows)]
            for i, row in enumerate(rows + [sums]):
                prev = labels[s][i]
                for j, x in enumerate(row):
                    prev[j] = ids.setdefault((prev[j], x), len(ids))
            a[s] = [[sum(col) for col in zip(*(rows[j] for j in nbr))]
                    for nbr in g]
    for (_, root), codes in zip(graphs, labels):
        def record(v, w):
            z = (root, n, v, w)
            return tuple(codes[i][j] for i in z for j in z)

        yield Counter(min(record(i, j), record(j, i))
                      for i, j in combinations(range(n), 2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    left, right = signatures()
    assert left == right and sum(left.values()) == 7021
    print("All 7021 pairs agree in multiplicity, including root and ones.")
    print(len(left), "different signatures using 238 exact matrix powers.")
