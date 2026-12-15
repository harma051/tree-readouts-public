"""Reproduce the collective cancellations and the two-message code."""
from collections import Counter
from functools import cache
from itertools import combinations, product

from families import bulb, leaf, limb, old_seed, scores, size

ROWS = (
    ("0000010101110111", "0001000101011111"),
    ("0000011100110111", "0001001100011111"),
    ("0000011101010111", "0001010100011111"),
)


def canonical(word):
    if len(word) == 1:
        return word
    m = len(word) // 2
    return "".join(sorted((canonical(word[:m]), canonical(word[m:]))))


def profiles(row, k):
    active = [i for i, ch in enumerate(row) if ch == "1"]
    out = Counter()
    for group in combinations(active, k):
        word = "".join("1" if i in group else "0" for i in range(len(row)))
        out[canonical(word)] += 1
    return out


def check_patterns():
    for a, b in ROWS:
        assert a.count("1") == b.count("1") == 8
        assert profiles(a, 2) == profiles(b, 2)
        assert profiles(a, 3) != profiles(b, 3)
        def quarters(row):
            return sorted(row[j:j+4].count("1") for j in range(0, 16, 4))
        assert quarters(a) != quarters(b)
    (a, b), (c, d), _ = ROWS
    assert profiles(b, 3) + profiles(c, 3) == profiles(a, 3) + profiles(d, 3)
    print("All singleton, pair and signed triple checks passed.")


@cache
def plain(q, side):
    if q == 1:
        return old_seed(side)
    a = q // 2
    return ((plain(a, 0), plain(q-a, side)), (plain(a, 1), plain(q-a, 1-side)))


@cache
def block(q, row, normalized):
    def slot(bit):
        side = 1-int(bit)
        return limb(q, side, True) if normalized else plain(q, side)
    level = [slot(b) for b in row]
    while len(level) > 1:
        level = list(zip(level[::2], level[1::2]))
    return level[0]


def check_six(q):
    values = {}
    for i, pair in enumerate(ROWS):
        for j, row in enumerate(pair):
            t = block(q, row, False)
            values[i, j] = [a for a, _, _ in scores(t, 2, 3*q)]
    for u, w in combinations(values, 2):
        sep = 2*q if u[0] != w[0] else 3*q
        assert values[u][:sep] == values[w][:sep]
        assert values[u][sep] != values[w][sep]
    print(f"Six trees, q={q}, n={size(t)}, all 15 pairs passed.")


def build(q, first, second):
    assert len(first) == len(second)
    t = leaf
    for a, b in zip(first[::-1], second[::-1]):
        t = (t, block(q, ROWS[int(a)][int(b)], True))
    return t, bulb


def check_messages(q, d):
    words = ["".join(w) for w in product("01", repeat=d)]
    data = {}
    orders = set()
    for a, b in product(words, repeat=2):
        t = build(q, a, b)
        orders.add(size(t))
        data[a, b] = [x for x, _, _ in scores(t, 2, 3*q)]
    assert len(orders) == 1
    z, u = words[:2]
    base = data[z, z][2*q]
    coarse = data[u, z][2*q] - base
    fine = data[z, u][3*q] - data[z, z][3*q]
    assert coarse and fine
    for (a, b), row in data.items():
        assert row[:2*q] == data[z, z][:2*q]
        assert row[:3*q] == data[a, z][:3*q]
        assert row[2*q] == base + coarse*int(a, 16)
        assert row[3*q] == data[a, z][3*q] + fine*int(b, 16)
    print(f"Two messages, q={q}, d={d}, n={orders.pop()}, {len(data)} words passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_patterns()
    for q in range(1, 7):
        check_six(q)
    for q, d in [(1, 4), (2, 3), (3, 2)]:
        check_messages(q, d)
