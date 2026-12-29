"""Exact finite checks for single-linkage weights on a window of fixed mass."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from random import Random


def weights(d, alpha):
    """Return B, T and the probability vector for a rational pseudometric."""
    n = len(d)
    assert n > 0 and alpha > 0
    labels = range(n)

    # Dense Prim, with the current best incoming edge for every unused label.
    used = [False] * n
    used[0] = True
    best = list(d[0])
    source = [0] * n
    edges = []
    for _ in range(n - 1):
        y = min((j for j in labels if not used[j]), key=best.__getitem__)
        edges.append((best[y], source[y], y))
        used[y] = True
        for j in labels:
            if not used[j] and d[y][j] < best[j]:
                best[j], source[j] = d[y][j], y
    edges.sort()

    # Build a binary merger tree. Each distinct pair crosses one merge.
    members = [(i,) for i in labels]
    block = list(labels)
    parent = [None] * (2 * n - 1)
    birth = [0] * n
    top = alpha  # diagonal pairs
    for time, x, y in edges:
        a, b = block[x], block[y]
        assert a != b
        far = max(d[i][j] for i in members[a] for j in members[b])
        top = min(top, max(time, alpha - far))
        node = len(members)
        parent[a] = parent[b] = node
        birth.append(time)
        members.append(members[a] + members[b])
        for i in members[node]:
            block[i] = node

    # Undo all merges down to the lower endpoint. Ties have zero duration.
    remaining = alpha
    right = top
    for count, time in enumerate(reversed([0] + birth[n:]), 1):
        left = min(top, time)
        mass = count * (right - left)
        if remaining <= mass:
            bottom = right - Q(remaining, count)
            break
        remaining -= mass
        right = left
    else:
        raise AssertionError("insufficient branch length")

    # Share each clipped branch and accumulate the shares from root to leaf.
    share = [0] * len(members)
    for node in reversed(range(len(members))):
        up = parent[node]
        end = top if up is None else min(top, birth[up])
        length = max(0, end - max(bottom, birth[node]))
        share[node] = Q(length, alpha * len(members[node]))
        if up is not None:
            share[node] += share[up]
    return bottom, top, tuple(share[:n])


def direct(d, alpha):
    """Independent minimax paths and forward integration over threshold slabs."""
    labels = range(len(d))
    tau = [list(row) for row in d]
    for k, i, j in product(labels, repeat=3):
        tau[i][j] = min(tau[i][j], max(tau[i][k], tau[k][j]))
    top = min(max(tau[i][j], alpha - d[i][j]) for i, j in product(labels, repeat=2))
    cuts = sorted({0, top} | {v for row in d for v in row if v < top})
    slabs = []
    for lo, hi in zip(cuts, cuts[1:]):
        shares = []
        for i in labels:
            group = [j for j in labels if tau[i][j] <= lo]
            assert all(d[i][j] < alpha for j in group)
            shares.append(Q(1, len(group)))
        count = sum(shares)
        assert count.denominator == 1
        slabs.append((lo, hi, count, shares))
    discard = sum((hi - lo) * count for lo, hi, count, _ in slabs) - alpha
    assert discard >= 0
    bottom = Q(0)
    out = [0] * len(d)
    for lo, hi, count, shares in slabs:
        skip = min(hi - lo, discard / count)
        discard -= skip * count
        bottom += skip
        for i in labels:
            out[i] += (hi - lo - skip) * shares[i] / alpha
    assert discard == 0
    return bottom, top, tuple(out)


def checked(d, alpha):
    bottom, top, w = ans = weights(d, alpha)
    assert ans == direct(d, alpha)
    assert 0 <= bottom < top <= alpha and min(w) > 0 and sum(w) == 1
    for i, j in combinations(range(len(d)), 2):
        assert alpha * abs(w[i] - w[j]) <= d[i][j]
    return ans


def small_inputs():
    total = comparisons = 0
    for n in range(1, 5):
        labels = range(n)
        pairs = list(combinations(labels, 2))
        rows = []
        for values in product(range(4), repeat=len(pairs)):
            d = [[0] * n for _ in labels]
            for (i, j), v in zip(pairs, values):
                d[i][j] = d[j][i] = v
            if any(d[i][j] > d[i][k] + d[k][j] for i, j, k in product(labels, repeat=3)):
                continue
            total += 1
            for alpha in (1, Q(7, 2)):
                checked(d, alpha)
            b, t, w = checked(d, 5)
            rows.append((values, (b, t, *w)))
        # Clear one common denominator before comparing every pair at alpha=5.
        scale = lcm(*(Q(v).denominator for _, row in rows for v in row))
        scaled = [(vals, tuple(int(x * scale) for x in row)) for vals, row in rows]
        for (d, x), (e, y) in combinations(scaled, 2):
            eta = scale * max(abs(i - j) for i, j in zip(d, e))
            assert abs(x[0] - y[0]) <= eta and abs(x[1] - y[1]) <= eta
            assert all(5 * abs(i - j) <= 2 * eta for i, j in zip(x[2:], y[2:]))
            comparisons += 1
    print(f"{total} small pseudometrics at three scales, {comparisons} stability comparisons.")


def table(n, distance):
    return [[distance(i, j) for j in range(n)] for i in range(n)]


def line(points):
    return table(len(points), lambda i, j: abs(points[i] - points[j]))


def movements():
    rng = Random(3501)
    alpha = Q(13, 2)
    for trial in range(100):
        x = [Q(rng.randrange(-20, 21), 3) for _ in range(rng.randrange(2, 9))]
        x += [14]  # a fixed observer at distance >= alpha from all chosen centers
        centers = [rng.randrange(len(x) - 1) for _ in range(rng.randrange(1, 5))]
        h = Q(trial % 5, 19)

        def move():
            return h * Q(rng.randrange(-5, 6), 5)

        b, t, w = checked(line(x), alpha)
        c, u, v = checked(line([z + move() for z in x]), alpha)
        assert abs(b - c) <= 2 * h and abs(t - u) <= 2 * h
        assert all(alpha * abs(i - j) <= 4 * h for i, j in zip(v, w))
        b0, t0, v0 = checked(line(x + [x[i] for i in centers]), alpha)
        assert (b0, t0, v0[len(x) - 1]) == (b, t, w[-1])
        c, u, v = checked(line(x + [x[i] + move() for i in centers]), alpha)
        assert u <= t <= u + 2 * h and b - 2 * h <= c <= max(b, h)
        limit = 1 if len(centers) == 1 else (2 if len(set(centers)) == 1 else 3)
        assert alpha * abs(w[-1] - v[len(x) - 1]) <= limit * h
    print("100 seeded line trials with matchings, exact duplicates and near duplicates.")


def sharpness():
    for k in (2, 5, 20, 60):
        points = [Q(i, k) for i in range(k + 1)] + [2]
        b, t, w = weights(line(points), 3)
        assert (b, t) == (0, 1)
        fair = 3 * (w[-1] - w[-2])
        assert fair == Q(k - 1, k + 1)
        alpha = 64 * k

        def moved(h):
            grid = [-h] + [32 * k - 6 + Q(i, k) + h for i in range(k + 1)]

            def distance(i, j):
                if i == j:
                    return 0
                if max(i, j) >= len(grid):
                    return alpha
                return abs(grid[i] - grid[j])

            return weights(table(2 * k + 2, distance), alpha)

        b, t, w = moved(0)
        c, u, v = moved(2)
        assert t - u == 4 and b - c == Q(4 * k, k + 2)
        matching = alpha * (v[0] - w[0]) / 2
        assert matching == Q(4 * k, k + 2)
    print(f"k={k}: fairness ratio {fair}, matching ratio {matching}.")


def locality():
    for m in (8, 16, 24):
        def distance(i, j):
            if i == j:
                return 0
            if max(i, j) <= m:
                return abs(i - j)
            if m + 1 in (i, j):  # observer
                return m
            if min(i, j) > m:
                return 1
            return min(m, min(i, j) + 1)

        new = table(m + 2 + m * m, distance)
        c, u, v = weights(new, m)
        assert c == 1 - Q(m, len(new))
        assert u == 1 and all(z == Q(1, len(new)) for z in v)
        for r in (2, 3):
            old = [0] + list(range(r, m + 2))
            b, t, w = checked([[new[i][j] for j in old] for i in old], m)
            assert (b, t) == (Q(2 * r, m - r + 3), r)
            if r == 2:
                grid = [row[:m + 2] for row in new[:m + 2]]
                _, _, one = checked(grid, m)
                single = m * (w[-1] - one[m + 1])
                assert single == r - b - Q(m, m + 2) < 1
            loss = m * (w[-1] - v[m + 1])
            assert loss == r - b - Q(m, len(new))
            assert loss < r
            if m == 24:
                if r == 2:
                    print(f"m={m}: normalized loss for a single insertion {single}.")
                print(f"m={m}, r={r}: normalized loss for a batch {loss}.")


def hidden_pairs():
    for n in range(4, 13):
        labels = range(n)
        pairs = list(combinations(labels, 2))
        for edge in [()] + pairs:
            def distance(i, j):
                if i == j:
                    return 0
                return 1 if (min(i, j), max(i, j)) == edge else n**2
            _, _, w = checked(table(n, distance), n**2)
            for i, value in enumerate(w):
                error = max(Q(1, 10 * n), value / 10)
                if i in edge:
                    assert value + error < Q(9, 10 * n)
                else:
                    assert value - error >= Q(9, 10 * n)
    print("Decoded every hidden pair and the equilateral case for 4 <= n <= 12.")


if __name__ == "__main__":
    small_inputs()
    movements()
    sharpness()
    locality()
    hidden_pairs()
