"""Exact shortest-path distance color refinement on trees, using Python 3.10+."""
from collections import Counter
import argparse

from threshold import tree


def shells(graph, colors):
    """Reroot a distance histogram at each vertex, using the unique paths."""
    parent = [-1]*len(graph)
    order = [0]
    for v in order:
        for w in graph[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)

    def shift(hist, offset):
        return Counter({(r+offset, c): m for (r, c), m in hist.items()})

    data = [Counter({(0, color): 1}) for color in colors]
    for v in reversed(order[1:]):
        data[parent[v]].update(shift(data[v], 1))
    for v in order[1:]:
        outside = data[parent[v]] - shift(data[v], 1)
        data[v].update(shift(outside, 1))
    return data


def step(graph, colors, palette):
    result = []
    for row in shells(graph, colors):
        assert sum(row.values()) == len(graph)
        key = tuple(sorted(row.items()))
        result.append(palette.setdefault(key, len(palette)))
    return result


def compare(graphs, limit):
    colors = [[0]*len(g) for g in graphs]
    for k in range(1, limit+1):
        palette = {}
        colors = [step(g, row, palette) for g, row in zip(graphs, colors)]
        if Counter(colors[0]) != Counter(colors[1]):
            return k
    return None


def audit(limit):
    # Optional external enumeration only. These are diagnostics, not a
    # formal claim about minimum orders or the sharpest upper constant.
    import networkx as nx
    for n in range(2, limit+1):
        graphs = [[list(g[i]) for i in range(n)] for g in nx.nonisomorphic_trees(n)]
        colors = [[0]*n for _ in graphs]
        for k in range((n-1).bit_length()+3):
            counts = Counter(tuple(sorted(c)) for c in colors)
            if len(counts) == len(graphs):
                print(f"Audit n={n}: {len(graphs)} trees, all separated by {k}.")
                break
            palette = {}
            colors = [step(g, row, palette) for g, row in zip(graphs, colors)]
        else:
            raise AssertionError(n)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--audit", type=int, help="Enumerate small orders through n with NetworkX")
    args = parser.parse_args()
    for r in range(1, args.rounds+1):
        graphs = [tree(2**r, b)[0] for b in (0, 1)]
        n = len(graphs[0])
        first = compare(graphs, r+1)
        if first is None or first < r:
            raise AssertionError((r, first))
        print(f"n={n}: first unequal distance-color histogram in round {first}.")
    if args.audit:
        audit(args.audit)
