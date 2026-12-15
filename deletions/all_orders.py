"""Check that the entire score difference survives every tested cap length."""
from itertools import product
from families import build as binary, scores, size, tip
from sums import build as paired
from ten import SYMBOLS, readings


def cap(t, k):
    branch = tip
    for _ in range(k):
        branch = branch, None
    return (t, branch), None


def check(trees, levels):
    baseline = {}
    for k in (0, 1, 2, 3, 6, 11, 23):
        offsets = {}
        for word, tree in trees:
            t = cap(tree[0], k)
            assert size(t) == size(tree)+k-1
            row = [a for a, _, _ in scores(t, 2, levels[-1])]
            for j, level in enumerate(levels):
                key = word[:j]
                first, ref = offsets.setdefault(key, (word[j], row))
                assert ref[:level] == row[:level]
                delta = row[level]-ref[level]
                assert (delta == 0) == (word[j] == first)
                assert delta == baseline.setdefault((j, word), delta)
    print(f"{len(trees)} trees, levels {levels}, seven lengths, all differences preserved.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for q in (1, 2, 3, 5):
        check([((s,), binary(q, s, True)) for s in product((0, 1), repeat=4)], (q,))
    for a, b in ((1, 2), (2, 3)):
        check([(tuple(zip(*(readings(*s) for s in w))), paired(a, b, w))
               for w in product(SYMBOLS, repeat=2)], (a, b, a+b))
