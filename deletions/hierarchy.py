"""Compute the distinguishing statistic on the concrete encoded trees."""
from itertools import combinations, product

from threshold import moments, tree


def encode(q, word):
    graph, root = tree(1, 0)
    for j in reversed(range(len(word))):
        limb, r = tree(q + j, int(word[j]))
        base = len(graph)
        graph.extend([[base + v for v in row] for row in limb])
        parent = len(graph)
        graph.append([root, base + r])
        graph[root].append(parent)
        graph[base + r].append(parent)
        root = parent
    return graph, root


def check(q, d):
    rows = {}
    orders = set()
    for bits in product("01", repeat=d):
        word = "".join(bits)
        graph, root = encode(q, word)
        orders.add(len(graph))
        assert max(map(len, graph)) <= 3
        rows[word] = [v[0] for v in moments(graph, root, q + d - 1)]
    assert len(orders) == 1
    for x, y in combinations(rows, 2):
        j = next(i for i in range(d) if x[i] != y[i])
        first = next(i for i in range(q + d) if rows[x][i] != rows[y][i])
        assert first == q + j
    print(f"q={q}, d={d}, vertices={orders.pop()}, levels 0 through {q+d-1}")
    for word, row in rows.items():
        print(word, *row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    check(2, 3)
    check(3, 4)
