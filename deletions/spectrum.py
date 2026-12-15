"""Independent checks of spectral delay and all-moment ties. Python 3.10+."""

from argparse import ArgumentParser
from functools import cache
from itertools import zip_longest

from centers import halves, first, join
from distance import compare, shells


def stem(forest, steps):
    for _ in range(steps):
        forest = (forest,)
    return forest


def exchange(pair, partner, cap, extra=0):
    """The two resulting forests are joined at their roots for the final test."""
    a, b = (stem(side, int(cap < 5) + extra) for side in pair)
    c, d = (stem(side, int(cap == 3)) for side in partner)
    return (a+c, b+d), (a+d, b+c)


def quiet_seed(cap):
    leaf = ()
    edge = (leaf,)
    path = (edge,)
    if cap >= 4:
        cherry = (leaf, leaf)
        left = (cherry, (cherry,), (cherry,))
        right = ((edge, edge), path, path)
        return ((left,), (right,)) if cap == 5 else (left, right)
    p, q = (path, path), (leaf, (leaf, leaf))
    if cap == 3:
        p, q = (p,), (q,)
    return (p+(leaf,), q), (p, q+(leaf,))


def family(r, cap, quiet=False, early=0, late=0):
    assert r >= 1 and cap in (3, 4, 5, 6)
    assert not (quiet and (early or late))
    assert r >= 2 or not early
    ordinary = halves(0)
    target = quiet_seed(cap) if quiet else ordinary
    for step in range(1, r+1):
        extra = early if step == r-1 else late if step == r else 0
        target = exchange(target, ordinary, cap, extra)
        ordinary = exchange(ordinary, ordinary, cap)
        if not quiet:
            ordinary = target
    return target


def add(p, q):
    return tuple(x+y for x, y in zip_longest(p, q, fillvalue=0))


def mul(p, q):
    values = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            values[i+j] += x*y
    return tuple(values)


@cache
def matching(tree):
    """Counts by matching size, for the whole tree and with root deleted."""
    free, used = (1,), (0,)
    for child in tree:
        total, skip = matching(child)
        # Match root to this child or retain the previous matched edge.
        used = add(mul(used, total), (0,)+mul(free, skip))
        free = mul(free, total)
    return add(free, used), free


def coefficients(sides):
    # Root at the left end. The right end is its last child.
    m, _ = matching(sides[0]+(sides[1],))
    return tuple((-1)**i * v for i, v in enumerate(m))


def trace_gap(pair):
    # In a forest det(I-tA) has signed matching counts at even powers.
    # At the first unequal coefficient, Newton's identity gives -k times
    # that difference for the trace at length k.
    p, q = map(coefficients, pair)
    for i, (a, b) in enumerate(zip_longest(p, q, fillvalue=0)):
        if a != b:
            return 2*i, -2*i*(a-b)
    return None


def budget(r, cap):
    n, length = 4, 4
    for _ in range(r):
        n = 4*n + 2*(6-min(cap, 5))
        length = 2*length + 2*(7-min(cap, 5))
    return n, length


def check(pair, r, n, cap, expected):
    graphs = list(map(join, pair))
    assert all(len(g) == n and max(map(len, g)) <= cap for g in graphs)
    assert compare(graphs, r+1) == r+1
    ecc = [[max(d for d, _ in row) for row in shells(g, [0]*n)] for g in graphs]
    assert first(graphs, ecc, r+1) == r+1
    actual = trace_gap(pair)
    assert actual == expected, (actual, expected)


def audit(r, cap, menu):
    n, length = budget(r, cap)
    c = 2**(2**r-1)
    equal_size = n+{3: 11, 4: 7, 5: 8, 6: 7}[cap]*2**r
    check(family(r, cap, quiet=True), r, equal_size, cap, None)
    check(family(r, cap), r, n, cap, (length, length*c*c))
    print(f"r={r} cap={cap}   n={n} first={length}   n={equal_size} cospectral")
    if cap == 5:
        # Every possible first length under the theorem's largest order cap.
        for extra in range(0, 2**r, 2):
            pair = family(r, cap, late=extra//2)
            check(pair, r, n+extra, cap, (length+extra, (length+extra)*c*c))
        print(f"    up to {n+2**r-1} vertices: lengths {list(range(length, length+2**r, 2))}")
        # Subdivide each central edge, then test the first failing order.
        raised = tuple(((x,), y) for x, y in halves(r))
        check(raised, r, n+1, cap, (length, length*c*c))
        if r == 1:
            check(family(r, cap, late=1), r, n+2, cap, (length+2, (length+2)*c*c))
    if r >= 2:
        lengths = []
        for i in range(menu+1):
            target = length+4*menu+4*i
            pair = family(r, cap, early=menu-i, late=4*i)
            check(pair, r, n+8*menu, cap, (target, target*c*c))
            lengths.append(target)
        print(f"    n={n+8*menu} first lengths {lengths}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--menu", type=int, default=2)
    args = parser.parse_args()
    for depth in range(1, args.rounds+1):
        for bound in (6, 5, 4, 3):
            audit(depth, bound, args.menu)
