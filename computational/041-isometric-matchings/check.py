"""Exact finite tests for labeled metric estimates. Run with Python 3.9+."""
from fractions import Fraction as F
from itertools import permutations, product


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def metric(m):
    return all(m[a, b] == m[b, a]
               and (v == 0 if a == b else v > 0)
               and all(v <= m[a, c] + m[c, b] for c, e in m if c == e)
               for (a, b), v in m.items())


def line(*points):
    return {(a, b): abs(F(points[a]) - F(points[b]))
            for a, b in product(range(len(points)), repeat=2)}


def close(m, vertices):
    m = m.copy()
    for k in vertices:
        for a, b in m:
            m[a, b] = min(m[a, b], m[a, k] + m[k, b])
    return m


def check(name, r, d, grid=False, twist=False):
    require(metric(r) and metric(d), name)
    B = range(max(i for i, j in r) + 1)
    Q = range(max(x for x, y in d) + 1)
    V = list(product(B, Q))
    group = [g for g in permutations(Q)
             if all(d[g[x], g[y]] == d[x, y] for x, y in d)]
    p = {(x, y): min(d[g[x], y] for g in group) for x, y in d}
    q = {(x, y): max(d[g[x], y] for g in group) for x, y in d}
    T = max(r.values())
    M = max(d[g[x], x] for g in group for x in Q)
    low, high, base, orbit = {}, {}, {}, {}
    for a, b in product(V, repeat=2):
        (i, x), (j, y) = a, b
        t = base[a, b] = r[i, j]
        u = orbit[a, b] = p[x, y]
        low[a, b] = d[x, y] if i == j else max(0, u - t)
        high[a, b] = d[x, y] if i == j else q[x, y] + t
    A = max(high[e] - low[e] for e in low)
    require(A == max(q[e] + T - max(0, p[e] - T) for e in d), name)
    half = F(A, 2)
    R = max(half, M)

    def matches(m):
        return {(i, j, g) for i, j in r for g in group
                if all(m[(i, x), (j, g[x])] <= r[i, j] for x in Q)}

    def validate(m, radius=None):
        require(metric(m), name, 'metric', m)
        require(all(m[e] == low[e] for e in m if not base[e]), name, 'internal')
        if radius is None:
            require(all(low[e] <= m[e] <= high[e] for e in m), name, 'envelope')
        else:
            loss = max(max(m[e] - low[e], high[e] - m[e]) for e in m)
            require(loss == radius, name, 'loss', loss, radius, m)

    H = {e: half + max(0, orbit[e] - T) if base[e] else low[e] for e in low}
    validate(H, half)
    cap = {e: min(R + max(0, orbit[e] - base[e]),
                  max(2*R, orbit[e] + 2*(R-T))) for e in low}

    def test(f):
        validate(f)
        before = matches(f)
        require({(i, j) for i, j, g in before} == set(r), name, 'input matches')
        center = {e: min(max(f[e], orbit[e] + base[e]), cap[e]) for e in f}
        validate(center, R)
        require(before <= matches(center), name, 'lost match', f)
        require(all(low[e] <= center[e] <= high[e] for e in f), name, 'center')
        return before

    # Relabel a single copy. Insert one undirected edge and run Floyd–Warshall.
    count = 0
    for (a, b), t in base.items():
        (i, x), (j, y) = a, b
        if i >= j:
            continue
        for target in (high[a, b], low[a, b] or F(1, 17)):
            g = next(g for g in group if d[g[x], y] ==
                     (q[x, y] if target == high[a, b] else p[x, y]))
            label = {(k, z): g[z] if k == i else z for k, z in V}
            f = {(v, w): base[v, w] + d[label[v], label[w]] for v, w in base}
            if target != high[a, b]:
                f[a, b] = f[b, a] = target
                f = close(f, V)
            require(f[a, b] == target, name, 'witness', a, b)
            test(f)
            count += 1

    if twist:
        # Two sheets over a square, exchanged only on the closing side.
        graph = {e: low[e] if not t else F(100) for e, t in base.items()}
        for i in B:
            for x in Q:
                a, b = (i, x), ((i+1) % 4, x ^ int(i == 3))
                graph[a, b] = graph[b, a] = F(1)
        found = test(close(graph, V))
        for i in B:
            require([g for k, j, g in found if k == i and j == (i+1) % 4]
                    == [(1, 0) if i == 3 else (0, 1)], name, 'side')
        count += 1

    if grid:
        feasible = 0
        edges = [e for e in base if e[0][0] < e[1][0]]
        for values in product(range(1, int(max(high.values()))+1), repeat=4):
            f = low.copy()
            for (a, b), v in zip(edges, values):
                f[a, b] = f[b, a] = F(v)
            if metric(f) and any(i != j for i, j, g in matches(f)):
                test(f)
                feasible += 1
        require(feasible, name)
        count += feasible
    print(f'{name}: |G|={len(group)} T={T} M={M} A/2={half} R={R} tests={count}')
    return count


if __name__ == '__main__':
    square = {(i, j): F(min(abs(i-j), 4-abs(i-j))) for i, j in product(range(4), repeat=2)}
    total = check('twisted square', square, line(0, 4), twist=True)
    weighted = line(0, '1/2', 2)
    total += check('reflection', weighted, line(0, 1, 5, 6))
    total += check('rigid', weighted, line(0, 2, 7))
    total += check('singleton', weighted, line(0))
    for D, t in product(range(1, 5), range(1, 4)):
        total += check(f'edge D={D} t={t}', line(0, t), line(0, D), grid=True)
    print(f'PASS: {total} realization tests')
