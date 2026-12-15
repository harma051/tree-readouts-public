"""Exact Hungarian assignment with dual check, from the prior TMD study."""


def assignment(cost):
    """Minimum cost perfect matching, with a dual certificate (Hungarian algorithm)."""
    n = len(cost)
    assert all(len(row) == n for row in cost)
    u = [0] * (n + 1)
    v = [0] * (n + 1)
    p = [0] * (n + 1)
    prev = [0] * (n + 1)
    for i in range(1, n + 1):
        p[0] = i
        slack = [float("inf")] * (n + 1)
        used = [False] * (n + 1)
        col = 0
        while p[col]:
            used[col] = True
            row = p[col]
            best = float("inf")
            nxt = None
            for j in range(1, n + 1):
                if used[j]:
                    continue
                residual = cost[row - 1][j - 1] - u[row] - v[j]
                if residual < slack[j]:
                    slack[j] = residual
                    prev[j] = col
                if slack[j] < best:
                    best, nxt = slack[j], j
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += best
                    v[j] -= best
                else:
                    slack[j] -= best
            col = nxt
        while col:
            p[col] = p[prev[col]]
            col = prev[col]
    assert sorted(p[1:]) == list(range(1, n + 1))
    value = sum(cost[p[j] - 1][j - 1] for j in range(1, n + 1))
    assert all(
        u[i + 1] + v[j + 1] <= x for i, r in enumerate(cost) for j, x in enumerate(r)
    )
    assert value == sum(u[1:]) + sum(v[1:])
    return value
