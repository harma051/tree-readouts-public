"""Independent exact checks for the code at a, b and a+b."""
from itertools import product

from families import build as binary, bulb, leaf, limb, norm, size
from ten import check_readings


def build(a, b, word):
    def branch(letter):
        return limb(a, 1-letter//2, True), limb(b, 1-letter%2, True)
    t = leaf
    for left, right in reversed(word):
        t = t, norm((branch(right), branch(left)))
    return t, bulb


def check_width(q):
    m = 1 << (q.bit_length()-1)
    if m == q:
        return
    a = max(m//2, q-m)
    b = q-a
    assert 0 < a < b
    assert size(build(a, b, [(0, 0)])) == size(binary(q, [0], True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for a, b, length in ((1, 2, 3), (1, 3, 2), (2, 3, 2), (2, 4, 2), (3, 5, 1)):
        check_readings(lambda w: build(a, b, w), length, (a, b, a+b))
    for q in range(1, 18):
        check_width(q)
    for a in (1, 2, 3):
        for bits in product((0, 1), repeat=4):
            center = [(0, 3) if bit == 0 else (1, 2) for bit in bits]
            assert build(a, a+1, center) == binary(2*a+1, bits, True)
    print("Same-order and binary restriction checks passed.")
