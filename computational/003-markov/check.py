"""Exact finite checks of the occupation and collision estimates in note 003.

Only the two-state cases below are enumerated. The horizons are intentionally
short and do not instantiate the main sample-size guarantee.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil

STATES = (0, 1)
PROBS = (F(0), F(1, 17), F(1, 2), F(1))
HORIZONS = (3, 5)


def row(q, i):
    return (q, 1 - q) if i else (1 - q, q)


def kernel(q, m):
    u = [max(v, F(1, 2 * m)) for v in q]
    center = sum(t * t / v for t, v in zip(q, u))

    def score(y, z):
        return F(y == z) / u[y] - q[y] / u[y] - q[z] / u[z] + center

    return score


def occupation(q, horizon, start):
    # Diagonal of the inverse of the two-by-two matrix I-rQ.
    r = 1 - F(1, 2 * horizon)
    a = 1 - r * (1 - q)
    m = ceil(a / (a * a - (r * q) ** 2))
    assert 1 <= m <= 2 * horizon
    total = mean_a = mean_b = mean_z2 = F(0)
    scores = [kernel(row(q, i), m) for i in STATES]
    for suffix in product(STATES, repeat=horizon):
        path = (start,) + suffix
        destinations = [[], []]
        prob = F(1)
        for i, j in zip(path, suffix):
            prob *= row(q, i)[j]
            destinations[i].append(j)
        total += prob
        counts = list(map(len, destinations))
        weights = [F(min(n, m) ** 2, m) for n in counts]
        A = sum(m * (n > 0) + F(n * n, m) for n in counts)
        B = 2 * q * (weights[0] - weights[1]) ** 2 / sum(weights)
        assert A * sum(weights) >= horizon * horizon
        z = sum((scores[i](y, z) / m for i in STATES
                 for y, z in combinations(destinations[i][:m], 2)), F(0))
        mean_a += prob * A
        mean_b += prob * B
        mean_z2 += prob * z**2
    assert total == 1
    assert mean_a <= 15 * horizon and mean_b <= 336 * 2
    assert mean_z2 <= 49 * 2**2


def comparison(p, q, m):
    # Construct the lower kernel first, then center by direct averaging.
    u = [max(v, F(1, 2 * m)) for v in q]
    c = [1 / v if t <= 4 * v else 4 / t for t, v in zip(p, u)]
    f = kernel(q, m)
    pairs = list(product(STATES, repeat=2))
    lower = {(y, z): f(y, z) - (1 / u[y] - c[y]) * (y == z)
             for y, z in pairs}
    mu = sum(p[y] * p[z] * lower[y, z] for y, z in pairs)
    b = [sum(p[z] * lower[y, z] for z in STATES) - mu for y in STATES]
    D = {(y, z): lower[y, z] - mu - b[y] - b[z] for y, z in pairs}
    assert mu >= 0
    assert sum(p[y] * b[y] for y in STATES) == 0
    assert sum(p[y] * b[y] ** 2 for y in STATES) <= 8 * mu
    assert sum(p[y] * p[z] * D[y, z] ** 2 for y, z in pairs) <= 16 * 2
    for y in STATES:
        assert sum(p[z] * D[y, z] for z in STATES) == 0
        for z in STATES:
            assert f(y, z) >= lower[y, z]
            if p == q:
                assert D[y, z] == f(y, z)
    # Check the single-row part of the conditional potential inequality.
    def potential(prefix):
        k = len(prefix)
        M = sum((D[y, z] for y, z in combinations(prefix, 2)), F(0)) / m
        L = sum((b[y] for y in prefix), F(0)) ** 2 / (m * mu + 1)
        V = sum(p[y] * sum(D[y, z] for z in prefix) ** 2 for y in STATES)
        return (M**2 + F(m-k, m*m) * V + F(98 * (m-k), m) + 2 * L)

    checked = 0
    for k in range(m):
        for prefix in product(STATES, repeat=k):
            nxt = sum(p[y] * potential(prefix + (y,)) for y in STATES)
            assert nxt <= potential(prefix)
            checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    paths = 0
    for q, horizon, start in product(PROBS, HORIZONS, STATES):
        occupation(q, horizon, start)
        paths += 2**horizon
    steps = sum(comparison(row(p, 0), row(q, 0), m)
                for p, q, m in product(PROBS, PROBS, (1, 2, 5)))
    print(f"003: {paths} paths and {steps} conditional inequalities checked.")
