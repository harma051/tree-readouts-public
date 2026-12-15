"""Subcubic switches with a common walk matrix. No third-party packages."""

from itertools import combinations_with_replacement, islice

# Two rootings of a single eleven-vertex tree. The path 3--8 has two
# pendant leaves at 8 and one at 4. Either 0 or 7 receives the outside edge.
EDGES = (
    (0, 1),
    (1, 2),
    (2, 3),
    (0, 4),
    (4, 5),
    (4, 6),
    (6, 7),
    (7, 8),
    (8, 9),
    (8, 10),
)
ROOTS = (0, 7)


def shapes(d):
    """Unordered binary trees full through r-1, zero or two children thereafter."""
    bank = [(), ((), ())]
    r = 1
    while len(bank) < d or r < 2:
        bank = list(islice(combinations_with_replacement(bank, 2), d))
        r += 1
    return bank[:d], r


def build(d, word, *, short=False, test_tags=None):
    """Keep all vertex indices fixed across words. Bit zero is the low bit."""
    if d < 1 or not 0 <= word < 1 << d:
        raise ValueError("Bad dimension or word")
    tags, r = shapes(d)
    if test_tags is not None:  # Negative controls only
        tags = test_tags
    t = r + 4
    g = []

    def edge(a, b):
        g[a].append(b)
        g[b].append(a)

    def vertex(parent=None):
        v = len(g)
        g.append([])
        if parent is not None:
            edge(v, parent)
        return v

    def tag(parent, shape):
        u = vertex(parent)
        for child in shape:
            tag(u, child)

    def limb(parent, length, b):
        for _ in range(length - 1):
            parent = vertex(parent)
        block = [vertex() for _ in range(11)]
        for x, y in EDGES:
            edge(block[x], block[y])
        edge(parent, block[ROOTS[b]])

    # short=True keeps a deliberately broken alternative for the regression test.
    pad = t if short else 0
    spine = [vertex() for _ in range(d + 2 * pad)]
    for a, b in zip(spine, spine[1:]):
        edge(a, b)
    centers = []
    for i, shape in enumerate(tags):
        p = spine[pad + i]
        for _ in range(1 if short else r + 1):
            p = vertex(p)
        tag(p, shape)
        j = vertex(p)
        pair = []
        for b in range(2):
            arm = vertex(j)
            pair.append(vertex(arm))
            limb(arm, r, b)
        centers.extend(pair)
        for b in range(2):
            limb(pair[b ^ (word >> i & 1)], r + 1, b)
    assert max(map(len, g)) == 3 and sum(map(len, g)) == 2 * (len(g) - 1)
    return g, centers, t
