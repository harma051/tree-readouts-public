"""Realize nested partitions, check exact scores and optionally export edge lists."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, permutations
from math import comb
from pathlib import Path

from all_orders import cap
from families import leaf, limb, scores, size

EXAMPLE = ["000011", "000011", "012233", "012345"]


def schedule(rows):
    """Each row names the groups after one more level. Names are local to a row."""
    if not rows or not rows[0]:
        raise ValueError("Give at least one level and one label.")
    n = len(rows[0])
    before = "0" * n
    for row in rows:
        if len(row) != n:
            raise ValueError("Every row must have one character per label.")
        if len(set(zip(before, row))) != len(set(row)):
            raise ValueError("Previously separated labels cannot merge.")
        before = row
    if len(set(before)) != n:
        raise ValueError("The final row must separate all labels.")

    # Insert labels left to right. The latest first difference from an
    # earlier label determines the one new flag (SplitFlags.flags).
    blocks = [[] for _ in rows]
    for i in range(1, n):
        k = max(next(k for k, row in enumerate(rows) if row[i] != row[j])
                for j in range(i))
        blocks[k].append(tuple(int(c == rows[k][i]) for c in rows[k]))
    return blocks


def construct(rows, padding):
    blocks = schedule(rows)
    for i in range(len(rows[0])):
        t = leaf
        for q, flags in enumerate(blocks, 1):
            for flag in flags:
                t = (t, limb(q, flag[i], True))
        yield cap(t, padding)


def edges(t):
    """Root first, zero-based vertex labels."""
    stack = [(t, None)]
    child = 0
    while stack:
        (a, b), parent = stack.pop()
        if parent is not None:
            yield parent, child
        for u in (a, b):
            if u is not None:
                stack.append((u, child))
        child += 1


def verify(rows, padding=0):
    trees = list(construct(rows, padding))
    n = size(trees[0])
    tables = []
    for t in trees:
        assert size(t) == n
        deg = defaultdict(int)
        for a, b in edges(t):
            assert a < b
            deg[a] += 1
            deg[b] += 1
        assert len(deg) == n and max(deg.values()) <= 3
        tables.append([v[0] for v in scores(t, 2, len(rows))])
    for i, j in combinations(range(len(trees)), 2):
        first = next(q for q, row in enumerate(rows, 1) if row[i] != row[j])
        assert tables[i][:first] == tables[j][:first]
        assert tables[i][first] != tables[j][first]
    print(f"{len(trees)} trees of order {n}, {comb(len(trees), 2)} pairs checked.")
    for q, row in enumerate(rows, 1):
        groups = defaultdict(list)
        for i, t in enumerate(tables):
            groups[tuple(t[:q+1])].append(i)
        print(q, list(groups.values()))
    return trees


def self_test():
    for order in permutations(range(6)):
        rows = ["".join(row[i] for i in order) for row in EXAMPLE]
        blocks = schedule(rows)
        assert [len(b) for b in blocks] == [1, 0, 2, 2]
        for i, j in combinations(range(6), 2):
            split = next(q for q, b in enumerate(blocks) if any(x[i] != x[j] for x in b))
            assert split == next(q for q, row in enumerate(rows) if row[i] != row[j])
    try:
        schedule(["001", "011", "012"])
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a merge")
    for pad in (0, 1, 11):
        assert size(verify(EXAMPLE, pad)[0]) == 1146 + pad


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="*", help="e.g. 000011 000011 012233 012345")
    parser.add_argument("--pad", type=int, default=0)
    parser.add_argument("--export", type=Path, help="New directory for edge lists")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.pad < 0:
        parser.error("Padding must be nonnegative.")
    if args.test:
        self_test()
    else:
        try:
            family = verify(args.levels or EXAMPLE, args.pad)
        except ValueError as error:
            parser.error(str(error))
        if args.export:
            args.export.mkdir()
            for i, t in enumerate(family):
                (args.export / f"{i}.txt").write_text(
                    "".join(f"{a} {b}\n" for a, b in edges(t)), encoding="ascii"
                )
