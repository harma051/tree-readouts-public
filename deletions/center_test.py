"""Test the central-edge prediction using integer matching polynomials."""
from functools import cache

from spectrum import add, coefficients, family, matching, mul, trace_gap


@cache
def order(t):
    return 1 + sum(order(c) for c in t)


def trim(p):
    n = len(p)
    while n and not p[n-1]:
        n -= 1
    return p[:n]


def data(halves):
    # Variable z = -t^2. The sum of the two formal return series is
    # (E1 D2 + E2 D1) / (D1 D2), where E omits the respective root.
    (d1, e1), (d2, e2) = map(matching, halves)
    return trim(mul(d1, d2)), trim(add(mul(e1, d2), mul(e2, d1)))


def equal_returns(x, y):
    a, b = matching(x)
    c, d = matching(y)
    return trim(mul(a, d)) == trim(mul(c, b))


def check(r, quiet, delay):
    pair = family(r, 6, quiet=quiet, late=delay)
    n, m = (sum(map(order, t)) for t in pair)
    minimum = (14 * 4**r - 2) // 3
    previous = (minimum - 2) // 4
    assert n == m <= minimum + previous // 2
    left, right = pair
    original = trim(coefficients(left)) == trim(coefficients(right))
    (a, b), (c, d) = map(data, pair)
    cut = a == c
    summed = trim(mul(a, d)) == trim(mul(b, c))
    roots = any(all(equal_returns(x, y) for x, y in zip(left, order_))
                for order_ in (right, right[::-1]))
    assert original == cut == summed == roots == quiet
    print(f"r={r} n={n} original={original} cut={cut} sum={summed} roots={roots}")
    assert (trace_gap(pair) is None) == quiet


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for rounds in (2, 3, 4):
        check(rounds, False, 0)
        check(rounds, False, 4)
    check(4, True, 0)
