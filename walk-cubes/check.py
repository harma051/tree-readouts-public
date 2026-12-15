"""Exact checks for the all-length construction. Python 3.10+, no packages."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import prod
from random import Random

from cube import build
from matching import assignment


def step(graph, x):
    return [sum(map(x.__getitem__, nb)) for nb in graph]


def walks(graph):
    # Equality of the first 2n terms across two n-vertex matrices proves
    # equality forever by the common 2n-dimensional block diagonal recurrence.
    n = len(graph)
    x = [1] * n
    for k in range(2 * n):
        yield x
        x = step(graph, x)


def returns(graph):
    n = len(graph)
    # diag(A^(2k))_v = ||A^k e_v||^2. Odd entries vanish on trees.
    for v in range(n):
        x = [0] * n
        x[v] = 1
        for _ in range(n):
            yield sum(u * u for u in x)
            x = step(graph, x)


def views(d, words, short=False):
    children = [(), ()]
    ids = {(): 1}

    def encode(key):
        if key not in ids:
            ids[key] = len(children)
            children.append(key)
        return ids[key]

    all_views = []
    groups = []
    for word in words:
        g, centers, t = build(d, word, short=short)
        seen = {0}
        order = [0]
        for v in order:
            assert len(set(g[v])) == len(g[v]) and v not in g[v]
            for u in g[v]:
                assert v in g[u]
                if u not in seen:
                    seen.add(u)
                    order.append(u)
        assert len(seen) == len(g)
        x = [1] * len(g)
        previous = []
        for k in range(t):
            previous.append(x)
            x = [encode(tuple(sorted(x[v] for v in row))) for row in g]
        if not all_views:
            prev = previous
            base = x
        assert previous == prev
        changed = {i for i in range(len(g)) if x[i] != base[i]}
        assert changed == {v for j, v in enumerate(centers) if word >> (j // 2) & 1}
        groups.append([x[v] for v in centers])
        all_views.append(x)
    for i in range(d):
        a, b = groups[0][2 * i : 2 * i + 2]
        c, e = groups[-1][2 * i : 2 * i + 2]
        assert a != b and c != e and len({a, b, c, e}) == 4
    assert len(set(groups[0] + groups[-1])) == 4 * d
    return children, all_views, t


def matching_test(d, words, mode, full, short=False):
    children, roots, t = views(d, words, short)

    @cache
    def ratio(level):
        if mode == "shrink":
            return 1, level
        if mode == "grow":
            return level, 1
        if mode == "mixed":
            return (2, 3) if level % 2 else (5, 2)
        return 1, 1

    @cache
    def distance(a, b, level):
        # Exact cost multiplied by the product of all denominators up to level.
        if a == b:
            return 0
        root = int(a == 0 or b == 0)
        if level == 1:
            return root
        left, right = children[a], children[b]
        m = max(len(left), len(right))
        left = left + (0,) * (m - len(left))
        right = right + (0,) * (m - len(right))
        cost = min(
            sum(distance(x, y, level - 1) for x, y in zip(left, pi))
            for pi in permutations(right)
        )
        return (
            root * prod(ratio(k)[1] for k in range(2, level + 1))
            + ratio(level)[0] * cost
        )

    factor = prod(ratio(k)[0] for k in range(2, t + 2))
    rng = Random(1789 + d)
    cases = 0
    for i, j in combinations(range(len(words)), 2):
        a, b = roots[i][:], roots[j][:]
        if not full:
            A, B = Counter(a), Counter(b)
            a, b = list((A - B).elements()), list((B - A).elements())
        rng.shuffle(a)
        rng.shuffle(b)
        cost = [[distance(x, y, t + 1) for y in b] for x in a]
        result = assignment(cost)
        expected = 4 * factor * (words[i] ^ words[j]).bit_count()
        if short and (words[i], words[j]) == (2, 4):
            assert (result, expected) == (4, 8)
            print("Negative control: short stem gives 4 instead of 8.", flush=True)
            return 0
        assert result == expected, (d, mode, i, j, result, expected)
        cases += 1
    distance.cache_clear()
    return cases


def main():
    matching_test(3, [0, 2, 4, 7], "unit", True, short=True)
    count = 0
    for d in (1, 2, 3):
        words = list(range(1 << d))
        g, _, t = build(d, 0)
        lens = list(walks(g))
        ret = list(returns(g))
        for word in words[1:]:
            h = build(d, word)[0]
            assert lens == list(walks(h))
            assert ret == list(returns(h))
        print(
            f"d={d}, n={len(g)}, t={t}: full walk matrix for {len(words)} words, "
            f"all diagonal sequences checked via first {2 * len(g)} terms",
            flush=True,
        )
        count += matching_test(d, words, "unit", True)
        for mode in ("grow", "shrink", "mixed"):
            count += matching_test(d, words, mode, d <= 2)
    print(
        "Small cases:",
        count,
        "assignments (56 full, 84 after histogram cancellation).",
        flush=True,
    )
    for d in (4, 8, 32, 256):
        mask = (1 << d) - 1
        words = [0, 1, mask // 3, mask ^ 1, mask]
        g, _, t = build(d, 0)
        c = matching_test(d, words, "mixed", False)
        count += c
        print(f"d={d}, n={len(g)}, t={t}: {c} reduced assignments", flush=True)
    print("PASS", count, "exact assignments")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
