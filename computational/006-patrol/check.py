"""Explore small graphs directly, independently of the affine certificate."""
from collections import deque
from itertools import combinations, product


def graph(vertices, edges):
    ids = {v: i for i, v in enumerate(vertices)}
    adj = [{i} for i in range(len(ids))]  # closed neighborhoods
    for u, v in edges:
        i, j = ids[u], ids[v]
        adj[i].add(j)
        adj[j].add(i)
    return adj


def rectangle(n, m):
    vs = list(product(range(n), range(m)))
    return graph(vs, ((a, b) for a, b in combinations(vs, 2)
                      if sum(abs(x-y) for x, y in zip(a, b)) == 1))


def arms(r):
    core = list(range(4))
    vs, edges = core.copy(), list(combinations(core, 2))
    for i in core:
        arm = [(i, h) for h in range(1, 2*r+2)]
        vs.extend(arm)
        edges.extend(zip(arm, arm[1:]))
        edges.extend([(i, arm[0]), ((i+1) % 4, arm[0])])
    return graph(vs, edges)


def wins(adj, radius):
    vertices = set(range(len(adj)))
    safe = []
    for v in range(len(adj)):
        ball = {v}
        for _ in range(radius):
            ball = set().union(*(adj[x] for x in ball))
        safe.append(vertices - ball)

    # At each cop vertex retain the inclusion-minimal reachable survivor sets.
    # A winning continuation from a superset also works from its subset.
    minimal = [[safe[v]] for v in range(len(adj))]
    pending = deque(enumerate(safe))
    while pending:
        cop, old = pending.popleft()
        if not old:
            return True
        if old not in minimal[cop]:
            continue
        for q in adj[cop]:
            before = old & safe[q]
            after = set().union(*(adj[v] for v in before)) & safe[q]
            if any(s <= after for s in minimal[q]):
                continue
            minimal[q] = [s for s in minimal[q] if not after < s] + [after]
            pending.append((q, after))
    return False


def check(adj, value):
    assert wins(adj, value)
    if value:
        assert not wins(adj, value-1)


if __name__ == "__main__":
    count = 0
    for n in range(1, 6):
        for m in range(n, 7):
            check(rectangle(n, m), n//2)
            count += 1
    for r in range(1, 4):
        check(arms(r), r+1)
    print(f"Verified patrol radii for {count} rectangles and 3 chordal graphs.")
