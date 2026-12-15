"""Find short predicates separating smaller components from a large one.

Run in this directory with Python 3.10+. The output supplies constants to
Masks.lean and OddInterior.lean. Lean checks the predicates from scratch, including coverage.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations


@cache
def trees(n):
    return list(forests(n-1))


def forests(n, lo=(1, ())):
    if n == 0:
        yield ()
    for i in range(lo[0], n+1):
        for t in trees(i):
            if (i, t) >= lo:
                for tail in forests(n-i, (i, t)):
                    yield (t,)+tail


@cache
def profile(t):
    return 1+32*sum(map(profile, t))


def rows(t, factor, power=1, parent=0):
    v = (1 if power == 1 else factor)*profile(t)+32*parent
    yield power, v
    for u in t:
        yield from rows(u, factor, 32*power, v)


def residue(row):
    p, v = row
    return (v*71234923947+p*234897) % 1000000007


def mask(q, factor, *, nineteen=False):
    large = {residue(v) for t in trees(q) for v in rows(t, factor)}
    small = []
    for n in range(5, (20 if nineteen else 19 if q >= 10 else 18)-q):
        groups = defaultdict(list)
        for t in trees(n):
            groups[profile(t)].append(Counter(rows(t, factor)))
        for group in groups.values():
            for x, y in combinations(group, 2):
                small.append({residue(v) for v in set(x-y) | set(y-x)})
    # For 8 against 10 at a central edge a few alternatives overlap.
    # EdgeTen.lean handles the remaining cases directly.
    if nineteen:
        assert all(z-large for z in small)
    small = [z for z in small if z-large]
    for m in range(128, 100000, 53):
        used = {z % m for z in large}
        choices = [{z % m for z in diff}-used for diff in small]
        if all(choices):
            return m, sum(1 << v for v in {min(s) for s in choices})
    raise ValueError("No separating predicate")


if __name__ == "__main__":
    for q in range(9, 13):
        for bi in (False, True):
            modulus, bits = mask(q, 33 if bi else 1)
            print(f" | {q},{str(bi).lower()} => bit {modulus} 0x{bits:x} v")
    for q in (10, 11):
        modulus, bits = mask(q, 1, nineteen=True)
        print(f" | {q} => bit {modulus} 0x{bits:x} v")
