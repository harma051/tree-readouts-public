"""Build four trees, count walks, and verify all six distances. No packages needed."""

from argparse import ArgumentParser
from itertools import combinations, product

from experiments import compact_cube, tree_cube


def distance(a, b):
    return sum(abs(x - y) for x, y in zip(a, b, strict=True))


def demo(compact=False):
    layout = compact_cube if compact else tree_cube
    t = 4 if compact else 5
    midpoints = (33, 37) if compact else (85, 89)
    lists, readouts, totals = {}, {}, {}
    earlier, background = set(), set()

    for bits in product("01", repeat=2):
        label = "".join(bits)
        # Display the first switch on the left. The generator uses bit zero first.
        graph, left, right, centers = layout.tree(2, int(label[::-1], 2))
        scores = [1] * len(graph)
        sums = []
        for k in range(1, 2 * t + 1):
            scores = tree_cube.walk(graph, scores)
            sums.append(sum(scores))
            if k < t:
                earlier.add((k, tuple(sorted(scores))))
            if k == t - 1:
                ports = [scores[v] for v in left]
                assert ports == [scores[v] for v in right]
                assert midpoints == (ports[0] + ports[1], ports[2] + ports[3])
            if k == t:
                lists[label] = sorted(scores)
                # Count over the entire tree, even if other vertices share a midpoint.
                readouts[label] = [scores.count(m) for m in midpoints]
                pair_scores = [scores[v] for v in centers]
                background.add(
                    tuple(x for i, x in enumerate(scores) if i not in centers)
                )
        totals[label] = sums
        if label == "00":
            print(f"{len(graph)} vertices per tree, round {t}, midpoints {midpoints}")
            print(f"{'Word':6}{'Centers':21}{'Counts':11}{'W(t)':>6}{'W(2t)':>10}")
        print(
            f"{label:6}{str(pair_scores):21}{str(readouts[label]):11}{sums[t - 1]:6}{sums[-1]:10}"
        )

    assert len(earlier) == t - 1 and len(background) == 1
    for label, sums in totals.items():
        assert sums[:-1] == totals["00"][:-1]
        assert sums[-1] == totals["00"][-1] + 2 * label.count("1")

    print(f"\nAll totals agree through length {2 * t - 1}.")
    print("Pair     Sorted distance   Count distance   Twice Hamming")
    for a, b in combinations(lists, 2):
        full = distance(lists[a], lists[b])
        small = distance(readouts[a], readouts[b])
        expected = 2 * sum(x != y for x, y in zip(a, b))
        assert full == small == expected
        print(f"{a} / {b}{full:17}{small:17}{expected:16}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the checks enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--compact", action="store_true", help="use the 72-vertex trees"
    )
    demo(parser.parse_args().compact)
