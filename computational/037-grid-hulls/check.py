"""Exact finite checks for a subdivided square grid and its extremal functions."""

from collections import defaultdict, deque
from itertools import accumulate, combinations, combinations_with_replacement, product


def subdivision():
    # omega(d) = 16 sqrt(d). Use the least positive spacing in each band.
    t = [0]
    width = {}
    bands = []
    for n in range(4):
        m = max(1, ((n + 1)**6 + 255) // 256)
        assert (n + 1)**6 <= 256 * m and len(t) == n**3 + 1
        if n:
            bands.append((n, t[-1], m))
        for j in range(n**3, (n + 1)**3):
            width[t[j]] = n*n
            t.append(t[j] + m)

    graph, edges = window(width, 10, t[-1])
    return graph, edges, bands


def window(width, bound, top):
    graph = defaultdict(list)
    edges = []

    def join(p, q):
        graph[p].append(q)
        graph[q].append(p)

    for x, y in product(range(-bound, bound + 1), range(-1, top + 1)):
        p = (x, y)
        if x < bound:
            join(p, (x + 1, y))
            edges.append((p, (x + 1, y), 1))
        if y < top:
            q = (x, y + 1)
            if abs(x) < width.get(y, 0):
                mid = (x, y, "mid")
                join(p, mid)
                join(mid, q)
                edges.append((p, q, 2))
            else:
                join(p, q)
                edges.append((p, q, 1))
    assert max(map(len, graph.values())) == 4
    return graph, edges


def bfs(graph, start):
    queue = deque([start])
    d = {start: 0}
    while queue:
        p = queue.popleft()
        for q in graph[p]:
            if q not in d:
                d[q] = d[p] + 1
                queue.append(q)
    assert len(d) == len(graph)
    return d


def band_metric(graph, edges, n, origin, m):
    D = n*n
    column = [(0, origin + i*m) for i in range(3*D + 1)]
    # Keep additional sample points on both sides and on a subdivided edge.
    sample = column + [(D, origin), (-D, origin + 2*D*m), (0, origin, "mid")]
    table = []
    counts = {(x, y): min(3*D, max(0, (y - origin + m - 1) // m))
              for x, y in graph_originals(graph)}
    for i, start in enumerate(sample):
        d = bfs(graph, start)
        table.append([d[v] for v in sample])
        if i >= len(column):
            continue
        values = {}
        for (x, y), rank in counts.items():
            base = abs(x) + abs(y - start[1])
            extra = d[x, y] - base
            assert extra >= 0 and max(0, extra - 1)**2 <= 256 * base
            radius = max(0, D - abs(x))
            values[x, y] = y + max(-radius, min(radius, rank - i - D))
        assert all(abs(values[p] - values[q]) <= length for p, q, length in edges)
        for j in range(i, len(column)):
            expected = (j - i)*m + min(j - i, 2*D)
            assert d[column[j]] == expected == values[column[j]] - values[start]
    return table


def graph_originals(graph):
    return (p for p in graph if len(p) == 2)


def sup(x, y):
    return max(abs(a - b) for a, b in zip(x, y))


def extend(table, labels):
    """Extend to a finite sample, keeping the prescribed matched equalities."""
    # First take the infimum of distance cones from the terminals.
    f = [min(row[j] + v for j, v in labels.items()) for row in table]
    for i, row in enumerate(table):
        if i not in labels:
            # Tighten one coordinate. Earlier tight pairs stay tight.
            f[i] = max(0, max(d - f[j] for j, d in enumerate(row) if i != j))
    assert all(f[i] == v for i, v in labels.items())
    for i, row in enumerate(table):
        assert f[i] == max(d - v for d, v in zip(row, f))
    return f


def profiles(n, m, distances):
    D = n*n
    indices = range(D + 1)
    # All numbers are multiplied by 2n to clear denominators in the knot profiles.
    scale = 2*n
    table = [[scale*d for d in row] for row in distances]
    H = scale * D * (m + 1)

    def check(g):
        assert 0 <= g[0] and g[-1] <= scale * D
        assert all(0 <= v - u <= scale for u, v in zip(g, g[1:]))
        left = [H - scale*i*(m + 1) + g[i] for i in indices]
        right = [H + scale*i*(m + 1) - g[i] for i in indices]
        for i in indices:
            assert left[i] + right[i] == table[i][2*D + i]
            for j in indices:
                assert left[i] + left[j] >= table[i][j]
                assert right[i] + right[j] >= table[2*D + i][2*D + j]
                slack = left[i] + right[j] - table[i][2*D + j]
                assert slack == scale * max(0, j - i) + g[i] - g[j] >= 0
        labels = {i: left[i] for i in indices}
        labels.update({2*D + i: right[i] for i in indices})
        f = extend(table, labels)
        assert sup(f, table[D]) == f[D] == g[D]
        return f

    # Enumerate all integer monotone profiles of slope at most one.
    count = 0
    for jumps in product((0, 1), repeat=D):
        for start in range(D + 1 - sum(jumps)):
            check([scale*v for v in accumulate(jumps, initial=start)])
            count += 1
    assert count == (D + 2) * 2**(D - 1)

    # The sampled cube has independent half-integer coordinates at knots n apart.
    cube = []
    for a in product(range(n + 1), repeat=n + 1):
        g = []
        for i in indices:
            k, r = divmod(i, n)
            g.append(n*i + (n - r)*a[k] + r*a[min(k + 1, n)])
        cube.append((a, check(g)))
    for (a, f), (b, k) in combinations(cube, 2):
        assert sup(f, k) == n * sup(a, b)

    # Ramps of height n with disjoint growth intervals.
    separated = []
    for j in range(n):
        g = [scale * min(n, max(0, i - j*n)) for i in indices]
        f = check(g)
        assert f[D] == scale * n
        separated.append(f)
    assert all(sup(f, k) == scale * n for f, k in combinations(separated, 2))
    print(f"n={n}, m={m}: {count} integer profiles, {len(cube)} cube points, "
          f"separated set of size {n}.")


def signed_profiles():
    # A single band with m = 1 and probes at columns -2 and 2.
    D = 64
    positions = (16, 28, 40)
    graph, _ = window({i: D for i in range(3*D)}, D, 3*D)
    probes = list(product(range(len(positions)), (-2, 2), (0, 1)))
    sample = [(x, positions[j] + side*(2*D - 4)) for j, x, side in probes]
    offsets = (-2, 0, 2)
    plane = list(product(offsets, repeat=2))
    for u, v in plane:
        sample.append((u, D + v//2))
    table = []
    for start in sample:
        d = bfs(graph, start)
        table.append([d[v] for v in sample])

    family = []
    for u in offsets:
        for g in combinations_with_replacement(offsets, len(positions)):
            f = []
            for j, x, side in probes:
                i = positions[j]
                vertical = 2*(D + i - 4) - g[j] if side else 2*(D - i) + g[j]
                f.append(vertical + abs(x - u))
            for p, (j, x, side) in enumerate(probes):
                q = probes.index((j, -x, 1 - side))
                assert f[p] + f[q] == table[p][q]
            for a, b in plane:
                f.append(abs(u - a) + max(abs(v - b) for v in g))
            # Check the entire sample, including the nine actual graph points.
            assert extend(table, dict(enumerate(f))) == f
            if g[0] == g[-1]:
                assert f == table[len(probes) + plane.index((u, g[0]))]
            family.append((u, g, f))
    for (u, g, f), (v, h, k) in combinations(family, 2):
        assert sup(f, k) == abs(u - v) + sup(g, h)
    print(f"Signed profiles: {len(family)} functions, {len(plane)} graph points.")


if __name__ == "__main__":
    graph, edges, bands = subdivision()
    print(f"Window: {len(graph)} vertices, {sum(map(len, graph.values())) // 2} unit edges.")
    for n, origin, m in bands:
        distances = band_metric(graph, edges, n, origin, m)
        profiles(n, m, distances)
    signed_profiles()
