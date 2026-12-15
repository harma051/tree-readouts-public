"""Independent finite checks for the three new theorems. Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from threshold import tree

# A nonempty tree is the pair of branches at its root.
leaf = (None, None)
tip = (leaf, leaf)
path2 = (leaf, None)
bulb = (path2, path2)
path3 = (path2, None)
path5 = ((path3, None), None)
small = ((path3, ((leaf, path2), None)), (leaf, (leaf, path5)))


def old_seed(side):
    graph, root = tree(1, side)

    def visit(i, parent):
        kids = [visit(j, i) for j in graph[i] if j != parent]
        return tuple(kids + [None] * (2 - len(kids)))

    return visit(root, None)


def norm(t):
    return ((t, tip), None)


@cache
def limb(q, side, signal):
    if q == 1:
        if signal:
            return ((norm((old_seed(side), None)), None), None)
        return small[side]
    a, b = q // 2, q - q // 2
    t = ((limb(a, 0, signal), limb(b, side, signal)),
         (limb(a, 1, signal), limb(b, 1 - side, signal)))
    return norm(t) if signal else t


def build(q, bits, signal):
    t = leaf if signal else None
    for j in reversed(range(len(bits))):
        t = (t, limb(q if signal else q + j, bits[j], signal))
    return (t, bulb) if signal else t


@cache
def size(t):
    return 0 if t is None else 1 + size(t[0]) + size(t[1])


@cache
def scores(t, z, limit):
    """Exact integer second moments on all layers, including the root cut."""
    if t is None:
        return [(1, 0, 0)]
    l, r = [scores(w, z, limit) for w in t]
    result = [[0, 0, 0] for _ in range(min(limit + 1, len(l) + len(r)))]
    for i, (a, b, c) in enumerate(l):
        for j, (d, e, f) in enumerate(r):
            k = i + j
            if k > limit:
                break
            result[k][0] += z*z*a*d - 2*z*(b*d+a*e) + c*d + a*f + 2*b*e
            result[k][1] += z*a*d - b*d - a*e
            result[k][2] += a*d
            if k < limit:
                result[k+1][0] += a*d
    return result


@cache
def decks(t, z, limit):
    """Count each determinant pair directly, without taking moments."""
    if t is None:
        return [Counter({(1, 0): 1})]
    l, r = [decks(w, z, limit) for w in t]
    out = [Counter() for _ in range(min(limit + 1, len(l) + len(r)))]
    for i, row in enumerate(l):
        for j, col in enumerate(r):
            k = i+j
            if k > limit:
                break
            for (a, b), m in row.items():
                for (c, d), n in col.items():
                    out[k][z*a*c-b*c-a*d, a*c] += m*n
                    if k < limit:
                        out[k+1][a*c, 0] += m*n
    return out


def ordinary(t, z, k):
    out = Counter()
    for (a, _), n in decks(t, z, k)[k].items():
        out[a] += n
    return out


def check_small():
    for q in (2, 3):
        x, y = [limb(q, i, False) for i in range(2)]
        n = size(x)
        assert size(y) == n == {2: 39, 3: 99}[q]
        # Every coefficient counts signed edge matchings. Its absolute value
        # is <= 2^n. A larger base than 2^(n+1) separates these polynomials.
        z = 1 << (n+2)
        assert decks(x, z, q-1) == decks(y, z, q-1)
        assert ordinary(x, 3, q) != ordinary(y, 3, q)
        for t in (x, y):
            counts = ordinary(t, 3, q)
            assert sum(a*a*m for a, m in counts.items()) == scores(t, 3, q)[q][0]
        print(f"q={q}, n={n}: exact lower decks and a direct separating deck")
        decks.cache_clear()


def check_words(q, d, signal):
    z = 2 if signal else 3
    limit = q if signal else q + d - 1
    data = {}
    sizes = set()
    for word in product((0, 1), repeat=d):
        t = build(q, word, signal)
        sizes.add(size(t))
        data[word] = [a for a, _, _ in scores(t, z, limit)]
    assert len(sizes) == 1
    if signal:
        base = data[(0,)*d][-1]
        step = data[(0,)*(d-1)+(1,)][-1] - base
        assert step
        for bits, row in data.items():
            assert row[-1] == base + step*int("".join(map(str, bits)), 16)
    for x, y in combinations(data, 2):
        j = 0 if signal else next(i for i in range(d) if x[i] != y[i])
        assert data[x][:q+j] == data[y][:q+j]
        assert data[x][q+j] != data[y][q+j]
    mode = "simultaneous" if signal else "hierarchy"
    print(f"{mode}: q={q}, d={d}, n={sizes.pop()}, {len(data)} words")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    check_small()
    for q in range(1, 9):
        check_words(q, 5, True)
    for q in (2, 3, 5):
        check_words(q, 4, False)
    check_words(2, 3, False)
