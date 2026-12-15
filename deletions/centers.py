"""Exact-size test pairs for eccentricity-initialized distance refinement."""

from argparse import ArgumentParser
from collections import Counter

from distance import shells, step


def halves(r):
    """Each component is a tuple of its child trees. A pair is a forest."""
    leaf = ()
    a = (leaf, (leaf, leaf))
    b = ((leaf,), (leaf,))
    for _ in range(r):
        a, b = (a+a, b+b), (a+b, a+b)
    return a, b


def join(pair):
    graph = []

    def add(branch):
        v = len(graph)
        graph.append([])
        for child in branch:
            link(v, add(child))
        return v

    def link(x, y):
        graph[x].append(y)
        graph[y].append(x)

    link(add(pair[0]), add(pair[1]))
    return graph


def first(graphs, initial, limit):
    colors = initial
    for i in range(limit+1):
        if Counter(colors[0]) != Counter(colors[1]):
            return i
        palette = {}
        colors = [step(g, c, palette) for g, c in zip(graphs, colors)]
    raise AssertionError("No difference detected")


def split(pair, limit):
    # The first root is vertex 0. Its last neighbor is the other center.
    graph = join(pair)
    other = graph[0][-1]
    uniform = [0]*len(graph)
    eccentricity = [max(d for d, _ in row) for row in shells(graph, uniform)]
    for colors in (uniform, eccentricity):
        for k in range(limit+1):
            if colors[0] != colors[other]:
                yield k
                break
            colors = step(graph, colors, {})
        else:
            raise AssertionError("Centers never separated")


def audit(r):
    graphs = [join(pair) for pair in halves(r)]
    n = len(graphs[0])
    assert 3*n+2 == 14*4**r and len(graphs[1]) == n
    empty = [[0]*n for _ in graphs]
    ecc = [[max(d for d, _ in row) for row in shells(g, c)]
           for g, c in zip(graphs, empty)]
    initialized = first(graphs, ecc, r+2)
    uniform = first(graphs, empty, r+2)
    assert initialized == uniform == r+1
    solo = halves(r-1)
    size = len(join(solo))
    assert 3*size == 7*4**r+2
    assert list(split(solo, r+1)) == [r+1, r+1]
    print(f"r={r}: pair order={n}, single tree order={size}, "
          f"both starting rules first split at round {uniform}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=4)
    for index in range(1, parser.parse_args().rounds+1):
        audit(index)
