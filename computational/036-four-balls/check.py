"""Exact checks for four balls, the pairing bound and ambient cubic grids."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product

I = range(4)
PAIRS = tuple(combinations(I, 2))


def pairing(ab, ac, ad, bc, bd, cd):
    return max(ab + cd, ac + bd, ad + bc)


def l1(x, y):
    return sum(abs(a - b) for a, b in zip(x, y))


def phi(x):
    a, b, c = x
    return (a + b + c, a - b - c, -a + b - c, -a - b + c)


def scalar():
    # Solve in the continuous sum-zero hyperplane of sup four-space.
    tests = positive = 0
    for a in combinations(product((0, 2), repeat=3), 4):
        d = {(i, j): l1(a[i], a[j]) for i, j in PAIRS}
        M = pairing(*d.values())
        median = tuple(sorted(row)[1] for row in zip(*a))
        L = sum(l1(x, median) for x in a)
        assert M <= L
        top = max(d.values())
        assert max(2 * top, L) <= 2 * top + min(d.values())

        # Four times the midpoint radii to avoid fractions.
        radii = [M + sum(v if i in pair else -v for pair, v in d.items()) for i in I]
        assert min(radii) >= 0 and sum(radii) == 4 * M
        assert all(4 * v <= radii[i] + radii[j] for (i, j), v in d.items())

        rows = list(zip(*(phi(x) for x in a)))
        for r in product(range(7), repeat=4):
            if any(r[i] + r[j] < v for (i, j), v in d.items()):
                continue
            lo = [max(x[i] - r[i] for i in I) for x in rows]
            hi = [min(x[i] + r[i] for i in I) for x in rows]
            assert all(x <= y for x, y in zip(lo, hi))
            four_times_error = max(0, sum(lo), -sum(hi))
            assert four_times_error == max(0, L - sum(r))
            tests += 1
            positive += four_times_error > 0
    print(f"Continuous sum norm: {tests} compatible systems, {positive} positive errors.")


def even(s):
    return ((0, 0, 0), (0, s, s), (s, 0, s), (s, s, 0))


def grids(dist, n, h=0):
    """Use searches over the vertex set as the only source of triple centers."""
    vertices = range(n)
    misses = 0

    @cache
    def meet(x, y, z, p, q, r, labels=()):
        nonlocal misses
        assert min(p, q, r) >= 0
        assert dist(x, y) <= p + q and dist(x, z) <= p + r and dist(y, z) <= q + r
        if h == 0:
            for v in vertices:
                if dist(v, x) <= p and dist(v, y) <= q and dist(v, z) <= r:
                    return v
            raise AssertionError("no triple witness")

        def score(v):
            deviations = (dist(v, x) - p, dist(v, y) - q, dist(v, z) - r)
            err = max(0, *deviations)
            # Among allowed witnesses prefer the requested corner distances.
            if labels and err <= h:
                return (0, max(abs(dist(v, b) - a) for b, a in labels), err)
            return (err, sum(map(abs, deviations)), err)

        result = min(vertices, key=score)
        error = score(result)[-1]
        assert error <= h
        misses += error > 0
        return result

    def tripod(x, y, z):
        twice = dist(x, y) + dist(x, z) - dist(y, z)
        assert twice % 2 == 0
        p = twice // 2
        return meet(x, y, z, p, dist(x, y) - p, dist(x, z) - p)

    @cache
    def lift(b, s, q):
        assert s % q == 0
        step = s // q
        corners = even(s)
        image = {}
        for u in sorted(product(range(0, s + 1, step), repeat=3), key=sum):
            k = sum(u) // step
            f = [l1(u, v) for v in corners]
            assert sum(f) == 6 * s
            if not k:
                image[u] = b[0]
                continue
            active = [i for i in range(3) if u[i]]
            pred = [u[:i] + (u[i] - step,) + u[i+1:] for i in active]
            use = [i for i in I if all(corners[i][j] == s for j in active)]
            centers = [image[w] for w in pred] + [b[i] for i in use]
            old = (4 + (k - 1) * k // 2) * h
            radii = [step + (k - 1) * h] * len(pred) + [f[i] + old for i in use]
            assert len(centers) == 3
            x = image[u] = meet(*centers, *radii, labels=tuple(zip(b, f)))
            assert all(dist(x, image[w]) <= step + k * h for w in pred)
            for i in I:
                diff = dist(x, b[i]) - f[i]
                assert -16 * h - 3 * (old + k*h) <= diff <= old + k*h
                assert abs(diff) <= 100 * q*q * h
        errors = [abs(dist(image[u], image[v]) - l1(u, v))
                  for u, v in combinations(image, 2)]
        assert max(errors) <= 200 * q*q * h
        return max(errors)

    def extract(a):
        L, x = min((sum(dist(v, u) for u in a), v) for v in vertices)
        M = pairing(*(dist(a[i], a[j]) for i, j in PAIRS))
        assert L >= M and (L - M) % 2 == 0
        s = (L - M) // 2 - 3 * h
        if s <= 0:
            return 0, 0
        for j in (1, 2, 3):
            x = tripod(x, a[0], a[j])
        arm = [dist(x, u) for u in a]
        assert sum(arm) <= L + 13*h and min(arm[1:]) >= 2*s
        joints = [[] for _ in I]
        for i, j in combinations((1, 2, 3), 2):
            p = meet(x, a[i], a[j], s, arm[i] - s, arm[j] - s)
            joints[i].append(p)
            joints[j].append(p)
        b = (x,) + tuple(meet(*joints[i], a[i], s+h, s+h, arm[i] - 2*s)
                         for i in (1, 2, 3))
        assert max(dist(i, j) for i, j in combinations(b, 2)) <= 2*s + 4*h
        assert min(sum(dist(v, u) for u in b) for v in vertices) >= 6*s - 16*h
        return s, lift(b, s, s if h == 0 else 3)

    if h == 0:
        for triple in combinations(vertices, 3):
            tripod(*triple)
        hist = Counter(extract(a)[0] for a in combinations(vertices, 4))
        print(f"{n} vertices, counts by extracted side: {dict(sorted(hist.items()))}.")
        return hist
    return extract, lambda: misses


def discrete():
    cube = list(product(range(3), repeat=3))
    d = [[l1(x, y) for y in cube] for x in cube]
    assert grids(lambda i, j: d[i][j], len(cube)) == {0: 16864, 1: 684, 2: 2}

    # The first factor is K_{2,3}. Some triples have several medians.
    graph = list(product(range(5), range(2), range(2)))

    def distance(x, y):
        first = 0 if x[0] == y[0] else 1 if (x[0] < 2) != (y[0] < 2) else 2
        return first + l1(x[1:], y[1:])

    d = [[distance(x, y) for y in graph] for x in graph]
    assert grids(lambda i, j: d[i][j], len(graph)) == {0: 4561, 1: 284}

    # Double all distances so half a lattice step is an integer.
    cube = list(product(range(13), repeat=3))
    extract, misses = grids(lambda i, j: 2 * l1(cube[i], cube[j]), len(cube), 1)
    s, err = extract(tuple(cube.index(x) for x in even(12)))
    assert s == 21 and misses() > 0 and err == 6
    print(f"Half-step error: extracted scale {Fraction(s, 2)}, "
          f"largest grid error {Fraction(err, 2)}.")


def ambient():
    for side in (2, 4, 8):
        corners = even(side)
        cube = list(product(range(side + 1), repeat=3))
        labels = [tuple(l1(x, c) for c in corners) for x in cube]
        assert all(sum(x) == 6 * side for x in labels)
        assert 2 * min(map(max, labels)) == 3 * side
        assert max(l1(x, y) for x, y in combinations(corners, 2)) == 2 * side
        for i, j in combinations(range(len(cube)), 2):
            assert max(abs(a - b) for a, b in zip(labels[i], labels[j])) == l1(cube[i], cube[j])
        # The extra center lies outside the image and has smaller radius.
        for v in corners:
            assert max(abs(a - side) for a in labels[cube.index(v)]) == side
    print("Even corners: radius / diameter 3/4 in the grid and 1/2 with one extra center.")


if __name__ == "__main__":
    scalar()
    discrete()
    ambient()
