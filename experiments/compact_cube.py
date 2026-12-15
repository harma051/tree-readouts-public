"""Independent adjacency-list implementation of the compact integer trees."""


def tree(d, word):
    assert d > 0 and 0 <= word < 1 << d
    h = (2 * d - 2).bit_length()
    g = []

    def edge(i, j):
        g[i].append(j)
        g[j].append(i)

    def vertex():
        g.append([])
        return len(g) - 1

    spine = [vertex() for _ in range(2 * d)]
    for j in range(1, 2 * d):
        edge(j - 1, j)

    def arm(q, left):
        # The port has index 0 in the local binary heap. Vertex 1 is its
        # only branch child. q extra vertices fill the next level in order.
        base = len(g)
        for j in range((1 << h) + q):
            i = vertex()
            if j:
                edge(i, base + j // 2)
        v = base
        for _ in range(h):
            u = vertex()
            edge(u, v)
            v = u
        edge(v, spine[q] if left else vertex())
        return base

    left = [arm(i, True) for i in range(2 * d)]
    right = [arm(i, False) for i in range(2 * d)]
    centers = []
    for i in range(2 * d):
        c = vertex()
        centers.append(c)
        edge(c, left[i])
        edge(c, right[i if word >> (i // 2) & 1 else i ^ 1])
    assert len(g) == 2 * d * ((1 << (h + 1)) + 2 * h + 3 + 2 * d - 1)
    assert max(map(len, g)) == 3 and sum(map(len, g)) == 2 * (len(g) - 1)
    return g, left, right, centers
