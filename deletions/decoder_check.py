"""Direct exact characteristic polynomials for every deletion of 0, 1 and
2 vertices on both 39-vertex example trees. No determinant recurrence.
The only code reused from the repository generates the two input trees.
"""

from collections import Counter
from itertools import combinations
from sympy import Matrix
import networkx as nx

from families import limb


def as_graph(t):
    g = nx.Graph()

    def add(t, p=None):
        if t is None:
            return
        i = len(g)
        g.add_node(i)
        if p is not None:
            g.add_edge(p, i)
        for a in t:
            add(a, i)

    add(t)
    return g


def deck(g, k):
    n = len(g)
    A = Matrix(n, n, lambda i, j: int(g.has_edge(int(i), int(j))))
    P = Counter()
    for S in combinations(range(n), k):
        keep = [v for v in g if v not in S]
        P[tuple(map(int, A.extract(keep, keep).charpoly().all_coeffs()))] += 1
    return P


def stats(P, z):
    def poly(p):
        y = 0
        for a in p:
            y = y * z + a
        return y

    return sum(n * poly(p) ** 2 for p, n in P.items())


if __name__ == "__main__":
    a, b = [as_graph(limb(2, i, False)) for i in (0, 1)]
    assert len(a) == len(b) == 39 and not nx.is_isomorphic(a, b)
    for k in range(3):
        P, Q = deck(a, k), deck(b, k)
        print(
            k,
            "cards",
            P.total(),
            Q.total(),
            "equal?",
            P == Q,
            "unmatched",
            (P - Q).total(),
        )
        assert (P == Q) == (k < 2)
    for z in [0, 1, 2, 3]:
        print("argument", z, "second moments", stats(P, z), stats(Q, z))
    assert (P - Q).total() == (Q - P).total() == 196
    assert stats(P, 2) == stats(Q, 2) == 7241868509184
    assert stats(P, 3) != stats(Q, 3)
