"""An exact four-tree demonstration of the all-length switch."""

from functools import cache
from itertools import permutations

from check import assignment, returns, views, walks
from cube import build


def main():
    d = 2
    words = [0, 2, 1, 3]
    labels = ["00", "01", "10", "11"]
    children, roots, t = views(d, words)

    @cache
    def cost(a, b):
        if a == b:
            return 0
        x, y = children[a], children[b]
        k = max(len(x), len(y))
        x = x + (0,) * (k - len(x))
        y = y + (0,) * (k - len(y))
        return int(a == 0 or b == 0) + min(
            sum(cost(u, v) for u, v in zip(x, perm)) for perm in permutations(y)
        )

    g = build(d, 0)[0]
    start = list(walks(g))
    closed = list(returns(g))
    print(f"{len(g)} vertices per tree. Identical depth-{t} computation-tree lists.")
    for w in words[1:]:
        graph = build(d, w)[0]
        assert start == list(walks(graph)) and closed == list(returns(graph))
    print(
        f"Open and return counts agree for the first {2 * len(g)} lengths at every vertex."
    )
    print("Cayley-Hamilton extends these equalities to all lengths.")
    print(f"Unit-weight Tree Mover's Distance at depth {t + 1}")
    print("     " + "  ".join(labels))
    for i, a in enumerate(roots):
        row = [assignment([[cost(x, y) for y in b] for x in a]) for b in roots]
        assert row == [4 * (words[i] ^ v).bit_count() for v in words]
        print(labels[i] + "  " + "  ".join(f"{x:2d}" for x in row))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
