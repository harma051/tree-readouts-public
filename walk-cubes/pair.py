"""Standalone 47-vertex example for the question on p. 131.
Only integer arithmetic. No dependency on the main construction.
"""
def example(cross):
    # One central vertex 0, two arms 1 and 2, four identical 11-vertex blocks.
    g = [[] for _ in range(47)]

    def link(a, b):
        g[a].append(b)
        g[b].append(a)

    link(0, 1)
    link(0, 2)
    for block in range(4):
        s = 3 + 11 * block
        for a, b in [(3, 2), (2, 1), (1, 0), (0, 4), (4, 5),
                     (4, 6), (6, 7), (7, 8), (8, 9), (8, 10)]:
            link(s + a, s + b)
        branch = block % 2
        arm = branch ^ (cross and block >= 2)
        link(1 + arm, s + 7 * branch)
    return g


def rooted(g, v, parent=-1, depth=47):
    if depth == 0:
        return ()
    return tuple(sorted(rooted(g, w, v, depth - 1) for w in g[v] if w != parent))


def signature(g, v):
    return sorted(len(g[w]) for w in g[v])


def moments(g, v):
    col = [int(i == v) for i in range(len(g))]
    for _ in range(2 * len(g)):
        yield sum(col), col[v]
        col = [sum(col[w] for w in nbr) for nbr in g]


def main():
    a, b = example(False), example(True)
    assert all(rooted(a, 0) != rooted(b, w) for w in range(47))
    for v in range(47):
        assert signature(a, v) == signature(b, v)
        assert list(moments(a, v)) == list(moments(b, v))
        assert rooted(a, v, depth=3) == rooted(b, v, depth=3)
    assert [v for v in range(47) if rooted(a, v, depth=4) !=
            rooted(b, v, depth=4)] == [1, 2]
    print("47 vertices, nonisomorphic. All 47 neighbor-degree lists, radius-3 balls")
    print("and 94 pairs of moments per vertex agree. Radius 4 changes only at 1 and 2.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
