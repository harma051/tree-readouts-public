"""Independent checks of a short-walk distinguishing rule."""
from threshold import tree


def mark(g, rounds):
    def move(v):
        return [sum(v[j] for j in row) for row in g]
    v = [int(len(row) == 1) for row in g]
    a = move(v)
    b = move(a)
    c = move(b)
    v = [int((i, j, k, l) == (0, 0, 0, 4)) for i, j, k, l in zip(v, a, b, c)]
    result = [sum(v)]
    for _ in range(rounds-1):
        v = [int(i == 0 and j == 2) for i, j in zip(v, move(move(v)))]
        result.append(sum(v))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for h in range(1, 8):
        g, _ = tree(2**h, 0)
        t, _ = tree(2**h, 1)
        p = mark(g, h)
        q = mark(t, h)
        assert p[:-1] == q[:-1]
        assert (p[-1], q[-1]) == (1, 0)
        print(f"Rounds {h}, vertices {len(g)}, totals {p} and {q}.")
