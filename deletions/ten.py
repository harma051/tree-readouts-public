"""Check the 32-slot correlation switch and the three readings with exact integers."""
from itertools import combinations_with_replacement, product

from collective import ROWS, block, profiles
from families import bulb, leaf, scores, size, tip

SYMBOLS = list(combinations_with_replacement(range(4), 2))
ROWS4 = ROWS[0] + ROWS[1]


def readings(a, b):
    return a//2 + b//2, a%2 + b%2, int((a, b) == (0, 3))


def pair(q, symbol, normalized):
    a, b = symbol
    return block(q, ROWS4[a], normalized), block(q, ROWS4[b], normalized)


def check_switch():
    a, b, c, d = ROWS4
    for k in range(6):
        left = profiles(a+d, k)
        right = profiles(b+c, k)
        assert (left == right) == (k < 5)
        print(f"Degree {k}, {left.total()} choices, {sum((left-right).values())} unmatched.")
    for q in range(1, 6):
        x, y = [pair(q, s, False) for s in [(0, 3), (1, 2)]]
        assert size(x) == size(y)
        u, v = [[j[0] for j in scores(t, 2, 5*q)] for t in (x, y)]
        assert u[:-1] == v[:-1] and u[-1] != v[-1]
        print(f"Pair q={q}, order {size(x)}, first split {5*q}.")


def build(q, word):
    t = leaf
    for s in reversed(word):
        u = pair(q, s, True)
        t = (t, ((((u, None), None), tip), leaf))
    return t, bulb


def check_readings(make, length, levels):
    orders = set()
    data = {}
    for w in product(SYMBOLS, repeat=length):
        t = make(w)
        orders.add(size(t))
        key = tuple(int("".join(map(str, stream)), 16)
                    for stream in zip(*(readings(*s) for s in w)))
        data[key] = [j[0] for j in scores(t, 2, levels[-1])]
    assert len(orders) == 1 and len(data) == 10**length
    counts = []
    for j, level in enumerate(levels):
        groups = {}
        step = None
        for key, row in data.items():
            digit, ref = groups.setdefault(key[:j], (key[j], row))
            assert row[:level] == ref[:level]
            if key[j] != digit:
                change = row[level] - ref[level]
                if step is None:
                    step = change // (key[j]-digit)
                assert step and change == step*(key[j]-digit)
            else:
                assert row[level] == ref[level]
        counts.append(len(groups))
    assert counts == [1, 3**length, 9**length]
    print(f"Levels {levels}, length {length}, order {orders.pop()}, class counts {counts + [len(data)]}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    check_switch()
    for q, length in [(1, 3), (2, 2), (3, 1)]:
        check_readings(lambda w: build(q, w), length, (2*q, 3*q, 5*q))
