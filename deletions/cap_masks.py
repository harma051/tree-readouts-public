"""Search for short tests for unequal branch sizes. Lean checks all output."""

from collections import Counter, defaultdict
from itertools import combinations

from masks import profile, residue, rows, trees


def fits(t, cap):
    return len(t) <= cap and all(fits(s, cap) for s in t)


def differences(n, cap, factor):
    groups = defaultdict(list)
    for t in trees(n):
        if fits(t, cap):
            groups[profile(t)].append(Counter(rows(t, factor)))
    for group in groups.values():
        for x, y in combinations(group, 2):
            yield {residue(z) for z in set(x-y) | set(y-x)}


def mask(q, cap, factor, sizes):
    large = {residue(z) for t in trees(q) if fits(t, cap) for z in rows(t, factor)}
    small = [s for n in sizes for s in differences(n, cap, factor)]
    # Three changes at 9+11 have no separating row. Eleven.lean
    # handles them via explicit witnesses in both directions.
    if factor == 33 and q == 11:
        small = [s for s in small if s-large]
    for m in range(len(large)//2, 100000, 137):
        used = {z % m for z in large}
        test = [{v % m for v in s}-used for s in small]
        if all(test):
            return m, sum(1 << v for v in {min(s) for s in test})
    raise ValueError("No separating test found")


if __name__ == "__main__":
    for cap, q, factor, sizes in [
            (3, 10, 1, (8, 9)), (3, 11, 1, (7, 8)),
            (2, 11, 1, (9, 10)), (2, 12, 1, (7, 8, 9)),
            (2, 11, 33, (7, 8, 9)), (2, 12, 33, (6, 7, 8))]:
        m, bits = mask(q, cap, factor, sizes)
        print(f" | {cap},{q},{str(factor == 33).lower()} => bit {m} 0x{bits:x} v")
