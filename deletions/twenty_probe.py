"""Explore the 20-vertex obstruction. This search is separate from Lean."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

from masks import profile, rows, trees
from spectrum import add, matching, mul
from center_test import trim


def key(t):
    return tuple(sorted(rows(t, 1)))


def residual(x, y):
    return tuple(sorted((Counter(x) - Counter(y)).items()))


@cache
def moves(n):
    groups = defaultdict(list)
    for t in trees(n):
        groups[profile(t)].append(t)
    return [(x, y) for group in groups.values() for x, y in permutations(group, 2)
            if key(x) != key(y)]


def pairs(n):
    """Match signed changes in the row inventories. The larger side is streamed."""
    m = 20 - n
    needed = defaultdict(list)
    for x, y in moves(n):
        a, b = key(x), key(y)
        needed[residual(b, a), residual(a, b)].append((x, y))
    # Any changed row must occur on at least one side of the larger move.
    available = {v for t in trees(m) for v in rows(t, 1)}
    needed = {k: v for k, v in needed.items()
              if all(r in available for side in k for r, _ in side)}
    if not needed:
        return
    # For x -> y on the smaller side and u -> v on the larger one,
    # the multiset of rows of v is determined by x, y and u.
    by_key = defaultdict(list)
    for t in trees(m):
        by_key[profile(t), key(t)].append(t)
    index = defaultdict(list)
    for d, tags in by_key:
        for r in set(tags):
            index[r].append((d, tags))
    for (p, q), changes in needed.items():
        plus, minus = Counter(dict(p)), Counter(dict(q))
        rare = min(plus, key=lambda r: len(index[r]))
        for d, tags in index[rare]:
            us = by_key[d, tags]
            bag = Counter(tags)
            if not plus <= bag:
                continue
            target = tuple(sorted((bag - plus + minus).elements()))
            for (x, y), u, v in product(changes, us, by_key.get((d, target), ())):
                yield (x, u), (y, v)


def many(ns):
    for choices in product(*(moves(n) for n in ns)):
        left, right = zip(*choices)
        if sorted(r for t in left for r in key(t)) == sorted(r for t in right for r in key(t)):
            yield left, right


def response(forest):
    # Sum the root-deleted / original matching-polynomial ratios exactly.
    p, q = (0,), (1,)
    for t in forest:
        d, e = matching(t)
        p, q = add(mul(p, d), mul(q, e)), mul(q, d)
    return p, q


def check(ns):
    trials = pairs(ns[0]) if len(ns) == 2 else many(ns)
    seen = set()
    for left, right in trials:
        if set(map(key, left)) & set(map(key, right)):
            continue
        assert sorted(r for t in left for r in key(t)) == sorted(r for t in right for r in key(t))
        pair = tuple(sorted([tuple(sorted(left)), tuple(sorted(right))]))
        if pair in seen:
            continue
        seen.add(pair)
        p, q = response(left)
        a, b = response(right)
        if trim(mul(p, b)) == trim(mul(a, q)):
            raise AssertionError(f"Investigate this return tie: {pair}")
    print(ns, len(seen), "row ties tested")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for n in range(5, 11):
        check((n, 20-n))
    for sizes in ((5, 5, 10), (5, 6, 9), (5, 7, 8), (6, 6, 8), (6, 7, 7), (5, 5, 5, 5)):
        check(sizes)
