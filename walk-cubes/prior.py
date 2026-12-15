"""Optional literature cross-check. Requires NetworkX. Run one order per process."""
from hashlib import blake2b
import sys
from networkx.generators.nonisomorphic_trees import nonisomorphic_trees
from pair import moments, signature, rooted


def key(g):
    # On a tree D(u->v)=det(zI-A) of u's component after cutting uv.
    # E(u->v) is the determinant after also deleting u. Expand along u.
    # Evaluate modulo a prime to filter, then check collisions exactly.
    p = 2147483647
    z = 17081989
    memo = {}

    def dp(u, parent):
        if (u, parent) in memo:
            return memo[u, parent]
        a, b = z, 1
        for v in g[u]:
            if v != parent:
                c, d = dp(v, u)
                a, b = (a*c - b*d) % p, (b*c) % p
        memo[u, parent] = a, b
        return a, b

    values = sorted(dp(i, -1)[1] for i in range(len(g)))
    return blake2b(repr((dp(0, -1)[0], values)).encode(), digest_size=16).digest()


def graphs(n):
    for t in nonisomorphic_trees(n):
        yield [list(t[v]) for v in range(n)]


def profile(g, degree=False, starts=False):
    return sorted((tuple(signature(g, i)) if degree else (),
                   tuple((w if starts else 0, r) for w, r in moments(g, i)))
                  for i in range(len(g)))


def main(n):
    seen, repeat = set(), set()
    for g in graphs(n):
        h = key(g)
        if h in seen:
            repeat.add(h)
        seen.add(h)
    print(n, "distinct filters", len(seen), "repeated filters", len(repeat), flush=True)
    if not repeat:
        return
    del seen
    old = {}
    pairs = 0
    for g in graphs(n):
        h = key(g)
        if h not in repeat:
            continue
        for f in old.get(h, []):
            if profile(g) != profile(f):
                continue
            assert all(rooted(g, 0) != rooted(f, j) for j in range(n))
            pairs += 1
            print("Exact return-profile pair", pairs, flush=True)
            print("neighbor degrees also match?", profile(g, degree=True) == profile(f, degree=True))
            print("walk starts also match?", profile(g, starts=True) == profile(f, starts=True))
            for graph in (f, g):
                print([(i, j) for i, row in enumerate(graph) for j in row if i < j])
        old.setdefault(h, []).append(g)
    print(n, "exact pairs", pairs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 19)
