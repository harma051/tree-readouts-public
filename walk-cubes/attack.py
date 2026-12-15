"""Try to undercut the formula. No optimizer or view code from check.py."""
from functools import cache
from itertools import combinations, permutations
from cube import build

def attack(d, tags=None):
    # Intern padded unrollings jointly. ID 0 is a blank at any depth.
    table = [(0, 0, 0), None]  # 1 is a real terminal
    ids = {}

    def intern(row):
        key = tuple(sorted(row + [0] * (3 - len(row))))
        if key not in ids:
            ids[key] = len(table)
            table.append(key)
        return ids[key]

    def roots(word):
        g, centers, t = build(d, word, test_tags=tags)
        layer = [1] * len(g)
        for _ in range(t):
            layer = [intern([layer[j] for j in nbr]) for nbr in g]
        return layer, centers

    @cache
    def bottom(a, b):
        # Make all earlier edits FREE, even deleting a whole child.
        if a == b:
            return 0
        if a == 1 or b == 1:
            assert {a, b} == {0, 1}
            return 1
        return min(sum(bottom(x, y) for x, y in zip(table[a], p))
                   for p in permutations(table[b]))

    @cache
    def clean(a, b):
        # Only final-level edits allowed. Every earlier match is real-real
        # or blank-blank. No dummy padding beyond the shorter list.
        if a == b:
            return 0
        if a == 1 or b == 1:
            return 1
        if not a or not b:
            return float("inf")
        left, right = table[a], table[b]
        m = min(left.count(0), right.count(0))
        return min(sum(clean(x, y) for x, y in zip(left[m:], p))
                   for p in permutations(right[m:]))

    data = [roots(w) for w in range(2 ** d)]
    tested = 0
    for i, j in combinations(range(len(data)), 2):
        x, centers = data[i]
        y, _ = data[j]
        goal = 4 * (i ^ j).bit_count()
        assert sum(clean(a, b) for a, b in zip(x, y)) == goal
        plus = {x[c] for c in centers if x[c] != y[c]}
        minus = {y[c] for c in centers if x[c] != y[c]}
        def score(a):
            return int(a in plus) - int(a in minus)
        assert sum(map(score, x)) - sum(map(score, y)) == goal
        for a in set(x):
            for b in set(y):
                tested += 1
                if score(a) - score(b) > bottom(a, b):
                    # Try transporting the two centers across switches.
                    assert tags is not None and d == 2 and (i, j) == (1, 2)
                    perm = list(range(len(y)))
                    for c, f in zip(centers[:2], centers[2:]):
                        perm[c], perm[f] = f, c
                    cheap = sum(clean(a, y[perm[k]]) for k, a in enumerate(x))
                    assert cheap == 4 < goal
                    print(f"One-leaf tag difference: explicit cost {cheap} beats {goal}.")
                    return
    assert tags is None
    print(f"d={d}: {tested} dual inequalities across all word pairs")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    attack(2, [((), ()), ((), ((),))])
    for d in range(1, 6):
        attack(d)
    a, _, _ = build(2, 1, test_tags=[((), ())] * 2)
    b, _, _ = build(2, 2, test_tags=[((), ())] * 2)
    def rooted(g, v, prev=-1):
        return tuple(sorted(rooted(g, j, v) for j in g[v] if j != prev))
    assert rooted(a, 0) == rooted(b, 1)
    print("Duplicate tags: spine reversal gives isomorphism, cost zero instead of 8.")
