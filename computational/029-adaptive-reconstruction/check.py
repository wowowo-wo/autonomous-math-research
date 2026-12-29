"""Small instances of the adaptive reconstruction lower bound. Python 3.10+."""

from collections import defaultdict
from heapq import heappop, heappush
from itertools import combinations, product
from math import isqrt

INF = 10**6


def close(g, x):
    distances = {x: 0}
    todo = [(0, x)]
    while todo:
        cost, v = heappop(todo)
        if cost != distances[v]:
            continue
        for w, step in g[v]:
            new = cost + step
            if new < distances.get(w, INF):
                distances[w] = new
                heappush(todo, (new, w))
    return distances


def sample(h, f, p, m, word):
    """Build a realizing graph in half units."""
    cells = [('cell', i, j) for i in range(h) for j in range(h)]
    markers = [('marker', t, j) for t in range(2) for j in range(h)]
    o, r, hub = ('center',), ('root',), ('hub',)
    specials = [o, r, hub]
    leaves = [('leaf', i) for i in range(m)]
    labels = [o, r, hub] + leaves + markers + cells
    g = defaultdict(list)
    cert = set()
    edge_count = 0
    tests = {}

    def pair(a, b):
        return tuple(sorted((a, b)))

    def edge(a, b, w):
        nonlocal edge_count
        g[a].append((b, w))
        g[b].append((a, w))
        edge_count += 1

    def know(a, b):
        if a != b:
            cert.add(pair(a, b))

    edge(o, r, 4)
    edge(o, hub, 6)
    for x in leaves:
        edge(o, x, 2)
        edge(x, hub, 4)
    cert.update(combinations(leaves, 2))
    cert.update(combinations(markers, 2))
    for u in markers:
        edge(r, u, 4)
        edge(o, u, 4)
    for i, j in product(range(h), repeat=2):
        edge(('marker', 0, i), ('marker', 1, j), 4)
    for x in cells:
        edge(o, x, 6)
    for x in cells:
        edge(x, r, 2)
        for t in range(2):
            u = ('marker', t, x[t + 1])
            edge(x, u, 2)
            know(x, u)
    q = isqrt(p) + 1
    for b in range(f):
        a = ('anchor', b)
        specials.append(a)
        vs = [('v', b, i) for i in range(p)]
        hs = [('h', b, i) for i in range(p)]
        labels += [a] + vs + hs
        edge(o, a, 6)
        for x, y in combinations(vs + hs, 2):
            know(x, y)
        for i, (v, w) in enumerate(zip(vs, hs)):
            edge(o, v, 2)
            edge(o, w, 4)
            edge(a, v, 4)
            edge(a, w, 2)
            edge(v, ('star_v', b), 1)
            edge(w, ('star_h', b), 1)
            for t, digit in enumerate(divmod(i, q)):
                edge(v, ('left', b, t, digit), 1)
                edge(w, ('right', b, t, digit), 1)
        for t, i, j in product(range(2), range(q), range(q)):
            if i != j:
                edge(('left', b, t, i), ('right', b, t, j), 2)
        for z, x in enumerate(cells):
            k = z * f + b
            i = word[k]
            edge(x, vs[i], 4)
            know(x, vs[i])
            know(x, hs[i])
            for j in range(p):
                tests[pair(x, vs[j])] = k, j, 4, 6
                tests[pair(x, hs[j])] = k, j, 10, 8

    for u in specials:
        for v in labels:
            know(u, v)

    n = len(labels)
    assert edge_count <= 4*h*h + 2*h + n + h*h*f + f*(8*p + 2*q*q) + 2*m + 1
    dist = {x: close(g, x) for x in labels}
    public = {}
    for x, y in combinations(sorted(labels), 2):
        value = dist[x][y]
        assert value in range(2, 13, 2)
        if (x, y) in tests:
            z, symbol, yes, no = tests[x, y]
            assert value == (yes if word[z] == symbol else no)
        else:
            public[x, y] = value
    assert max(public.values()) == 12

    measured = defaultdict(list)
    for x, y in cert:
        measured[x].append((y, dist[x][y]))
        measured[y].append((x, dist[x][y]))
    upper = {x: close(measured, x) for x in labels}
    # Use both directions of each measurement. For fixed x and b
    # keep the strongest inequality from all a paired with b.
    for x in labels:
        lower = {b: max(value - upper[x][a] for a, value in measured[b])
                 for b in labels}
        for y in labels:
            assert upper[x][y] == dist[x][y]
            if x != y and pair(x, y) not in cert:
                assert any(lower[b] - upper[y][b] == upper[x][y] for b in labels)
    return public


def main():
    # Exhaust the first three families and vary each coordinate of a larger one.
    count = 0
    for h, f, p, m in [(2, 2, 2, 0), (1, 2, 5, 3), (1, 3, 4, 2), (3, 2, 7, 5)]:
        length = h*h*f
        if h < 3:
            words = product(range(p), repeat=length)
        else:
            words = (tuple(j if i == k else 0 for i in range(length))
                     for k in range(length) for j in range(1, p))
        fixed = sample(h, f, p, m, (0,) * length)
        for word in words:
            assert sample(h, f, p, m, word) == fixed
            count += 1
    print(f"Verified {count} inputs across four families")


if __name__ == "__main__":
    main()
