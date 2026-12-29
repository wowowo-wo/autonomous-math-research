"""Exact finite checks for mean ultrametric fitting. Python 3.10 or later."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, isqrt, prod
from random import Random


def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def symmetric(n, entries):
    data = dict(zip(combinations_with_replacement(range(n), 2), entries, strict=True))
    return matrix(n, lambda i, j: data[min(i, j), max(i, j)])


def probability(weights):
    total = sum(weights)
    assert min(weights) >= 0 and total > 0
    return tuple(F(x, total) for x in weights)


def defect(s, x, y, z):
    return max(0, min(s[x][z], s[y][z]) - s[x][y])


def hyp(w, s):
    return sum(w[x] * w[y] * w[z] * a
               for x, y, z in product(range(len(w)), repeat=3)
               if (a := defect(s, x, y, z)))


def loss(w, s, t):
    return sum(w[x] * w[y] * abs(s[x][y] - t[x][y])
               for x, y in product(range(len(w)), repeat=2))


def similar(s, b):
    return all(0 <= s[i][j] == s[j][i] <= b for i, j in product(range(len(s)), repeat=2))


def ultra(t):
    return all(t[x][y] >= min(t[x][z], t[y][z])
               for x, y, z in product(range(len(t)), repeat=3))


def check_pairing(w, s, b, k, q, r, h):
    """Exact iid average. Group occurrences by multiset, retaining multiplicities."""
    labels = range(len(w))
    charge = [[[2 * defect(s, x, z, y) + defect(s, x, y, z) for z in labels]
               for y in labels] for x in labels]
    cost = matrix(len(w), lambda x, y: sum(w[z] * charge[x][y][z] for z in labels))
    bonus = matrix(len(w), lambda x, y: r[x] if q[x][y] < r[x] else 0)
    fee = matrix(len(w), lambda x, y: cost[x][y] + bonus[x][y])

    def mean(t):
        return sum(w[x] * w[y] * t[x][y] for x, y in product(labels, repeat=2))

    er = sum(w[x] * r[x] for x in labels)
    assert mean(cost) == 3 * h
    assert 2 * k * mean(bonus) <= er
    total = total_radius = total_fee = 0
    for a in combinations_with_replacement(labels, k + 1):
        mult = factorial(k + 1) // prod(factorial(n) for n in Counter(a).values())
        p = mult * prod(w[x] for x in a)
        if not p:
            continue
        radius = sum(r[x] for x in a)
        occurrence_fee = sum(fee[x][y] for i, x in enumerate(a)
                             for j, y in enumerate(a) if i != j)
        active = list(a)
        paid = 0
        while len(active) >= 2:
            # Index by occurrence. The two labels may be identical.
            i, j = max(combinations(range(len(active)), 2),
                       key=lambda ij: s[active[ij[0]]][active[ij[1]]])
            y, x = active.pop(j), active.pop(i)
            removed = [(x, y), (y, x)]
            for z in active:
                removed.extend([(x, z), (z, x), (y, z), (z, y)])
            fall = 0
            for z in labels:
                after = max((s[v][z] for v in active), default=0)
                drop = max(after, s[x][z], s[y][z]) - after
                assert 2 * (abs(s[x][z] - s[y][z]) - drop) <= sum(
                    charge[u][v][z] for u, v in removed)
                fall += w[z] * drop
            spent = sum(fee[u][v] for u, v in removed)
            assert r[x] + r[y] <= 2 * fall + spent
            paid += spent
        assert paid == occurrence_fee
        assert radius <= 3 * b + occurrence_fee
        total += p
        total_radius += p * radius
        total_fee += p * occurrence_fee
    assert total == 1
    assert total_radius == (k + 1) * er
    assert total_fee == k * (k + 1) * (3 * h + mean(bonus))
    assert total_radius <= 3 * b + total_fee


def partition(w, s, b, k, h, pairing):
    """Closed balls are heavy. Only open balls count towards the bonus."""
    labels = range(len(w))
    q = matrix(len(w), lambda i, j: sum(w[z] * abs(s[i][z] - s[j][z]) for z in labels))
    threshold = F(1, 2 * k)
    r = []
    for i in labels:
        radius = min(t for t in set(q[i]) if sum(w[j] for j in labels
                                                if q[i][j] <= t) >= threshold)
        assert 0 <= radius <= b
        assert sum(w[j] for j in labels if q[i][j] < radius) <= threshold
        r.append(radius)
    if pairing:
        check_pairing(w, s, b, k, q, r, h)
    er = sum(w[i] * r[i] for i in labels)
    assert er <= 6 * F(b, k + 1) + 6 * k * h

    centers = []
    unseen = set(labels)
    while unseen:
        c = min(unseen, key=lambda i: (r[i], i))
        centers.append(c)
        unseen = {i for i in unseen if q[i][c] > 2 * r[i]}
    cells = range(len(centers))
    for x, y in combinations(centers, 2):
        assert q[x][y] > 2 * max(r[x], r[y])
    f = tuple(min(cells, key=lambda j: q[i][centers[j]]) for i in labels)
    m = tuple(sum(w[i] for i in labels if f[i] == j) for j in cells)
    for i, c in enumerate(centers):
        assert all(f[x] == i for x in labels if q[c][x] <= r[c])
    assert min(m) >= threshold and sum(m) == 1 and len(m) <= 2 * k
    assert all(q[x][centers[f[x]]] <= 2 * r[x] for x in labels)
    d = sum(w[x] * q[x][centers[f[x]]] for x in labels)
    assert d <= 2 * er
    assert d <= 12 * F(b, k + 1) + 12 * k * h
    law = tuple({x: w[x] / m[i] for x in labels if f[x] == i and w[x]} for i in cells)
    assert all(sum(row.values()) == 1 for row in law)
    assert all(sum(m[i] * law[i].get(x, 0) for i in cells) == w[x] for x in labels)
    variation = sum(m[i] * px * py * q[x][y] for i in cells
                    for x, px in law[i].items() for y, py in law[i].items())
    assert variation <= 2 * d
    return f, m, law, d, variation


def gap(s, i, j, l):
    low, middle, _ = sorted((s[i][j], s[i][l], s[j][l]))
    return middle - low


def fit(m, s, b):
    """Retain the row of smaller triple contribution and check every merge."""
    n = len(m)
    labels = range(n)
    assert min(m) > 0 and similar(s, b) and all(s[i][i] == b for i in labels)
    if n == 1:
        return s
    x, y = max(combinations(labels, 2), key=lambda pair: s[pair[0]][pair[1]])
    level = s[x][y]
    rest = tuple(i for i in labels if i != x and i != y)

    def through(a):
        return 2 * sum(m[i] * m[j] * gap(s, a, i, j) for i, j in combinations(rest, 2))

    px, py = through(x), through(y)
    if py < px:
        x, y, px, py = y, x, py, px
    u, v = m[x], m[y]
    c = sum(m[i] * abs(s[x][i] - s[y][i]) for i in rest)
    keep = (x,) + rest
    new_m = (u + v,) + tuple(m[i] for i in rest)
    new_s = matrix(n - 1, lambda i, j: s[keep[i]][keep[j]])
    before, after = hyp(m, s), hyp(new_m, new_s)
    assert before - after == v * (py - px) + 2 * u * v * c
    small = fit(new_m, new_s, b)
    parent = {label: i for i, label in enumerate(keep)}
    parent[y] = 0
    t = matrix(n, lambda i, j: b if i == j else min(level, small[parent[i]][parent[j]]))
    assert t[x][y] == level and all(t[i][i] == b for i in labels)
    assert all(t[i][j] <= level for i, j in combinations(labels, 2))
    assert similar(t, b) and ultra(t)
    err = loss(m, s, t)
    assert err <= loss(new_m, new_s, small) + 2 * v * c
    assert min(m) * err <= before
    return t


def hierarchy(t):
    """Build nested labeled clusters and recover each entry by common ancestry."""
    labels = range(len(t))

    def node(i, j):
        return frozenset(z for z in labels if t[i][z] >= t[i][j]), t[i][j]

    nodes = {node(i, j) for i, j in product(labels, repeat=2)}
    assert len(nodes) + 1 <= 2 * len(t)
    root = frozenset(labels), 0
    nodes.add(root)
    parent = {}
    for a, h in nodes:
        if (a, h) == root:
            continue
        candidates = [(c, g) for c, g in nodes if a <= c and g < h]
        parent[a, h] = max(candidates, key=lambda v: v[1])

    ancestors = []
    for i in labels:
        v = node(i, i)
        path = {v}
        while v != root:
            u = parent[v]
            assert i in u[0] and v[1] > u[1]
            path.add(u)
            v = u
        ancestors.append(path)
    for i, j in product(labels, repeat=2):
        common = ancestors[i] & ancestors[j]
        assert max(common, key=lambda v: v[1]) == node(i, j)


def clipped(t, heights):
    return matrix(len(t), lambda i, j: heights[i] if i == j else
                  min(t[i][j], heights[i], heights[j]))


def select(outcomes, expectation):
    """Condition successively on each of the two sets of representatives."""
    for i in range(len(outcomes[0][0])):
        groups = {}
        for row in outcomes:
            groups.setdefault(row[0][i], []).append(row)

        def conditional(group):
            return sum(p * score for _, p, score, _ in group) / sum(row[1] for row in group)

        outcomes = min(groups.values(), key=conditional)
        value = conditional(outcomes)
        assert value <= expectation
        expectation = value
    assert len(outcomes) == 1
    _, _, objective, t = outcomes[0]
    assert objective == expectation
    return objective, t


def joint(w, s, b, k, h, partition_data):
    """Use independent representative maps for the off-diagonal and height tests."""
    f, m, law, d, variation = partition_data
    n = len(w)
    cells = range(len(m))
    draws = [(a, prod(law[i][a[i]] for i in cells)) for a in product(*law)]
    assert sum(p for _, p in draws) == 1
    expected_hyp = replacement = over = mean = actual = 0
    histogram = matrix(len(m), lambda i, j: Counter())
    outcomes = []
    for r, pr in draws:
        sampled = matrix(len(m), lambda i, j: b if i == j else s[r[i]][r[j]])
        hh = hyp(m, sampled)
        expected_hyp += pr * hh
        t = fit(m, sampled, b)
        assert loss(m, sampled, t) <= 2 * k * hh
        for a, pa in draws:
            p = pr * pa
            heights = tuple(s[r[i]][a[i]] for i in cells)
            table = matrix(len(m), lambda i, j: heights[i] if i == j else sampled[i][j])
            v = clipped(t, heights)
            assert similar(v, b) and ultra(v)
            excess = matrix(len(m), lambda i, j: max(table[i][j] - heights[i], 0))
            for i, j in product(cells, repeat=2):
                histogram[i][j][table[i][j]] += p
                assert abs(table[i][j] - v[i][j]) <= (
                    abs(sampled[i][j] - t[i][j]) + excess[i][j] + excess[j][i])
                x, z, y = r[i], a[i], r[j]
                assert excess[i][j] <= defect(s, x, z, y) + abs(s[x][y] - s[z][y])
            lift = matrix(n, lambda i, j: v[f[i]][f[j]])
            raw = matrix(n, lambda i, j: table[f[i]][f[j]])
            excess_cost = sum(m[i] * m[j] * excess[i][j] for i, j in product(cells, repeat=2))
            change = loss(w, s, raw)
            local = loss(m, table, v)
            obj = change + 2 * k * hh + 2 * excess_cost
            err = loss(w, s, lift)
            assert local == loss(w, raw, lift)
            assert local <= loss(m, sampled, t) + 2 * excess_cost
            assert err <= change + local <= obj
            replacement += p * change
            over += p * excess_cost
            mean += p * obj
            actual += p * err
            outcomes.append((r + a, p, obj, lift))

    for i, j in product(cells, repeat=2):
        # Even for i = j, the two labels determining this entry are independent.
        target = Counter()
        for x, px in law[i].items():
            for y, py in law[j].items():
                target[s[x][y]] += px * py
        assert target == histogram[i][j]
    distinct = sum(w[x] * w[y] * w[z] * defect(s, x, y, z)
                   for x, y, z in product(range(n), repeat=3)
                   if len({f[x], f[y], f[z]}) == 3)
    assert expected_hyp == distinct <= h
    assert replacement <= 2 * variation
    assert over <= 2 * k * h + variation
    assert mean == replacement + 2 * k * expected_hyp + 2 * over
    assert actual <= mean <= 4 * variation + 6 * k * h
    assert mean <= 8 * d + 6 * k * h <= 96 * F(b, k + 1) + 102 * k * h
    chosen, t = select(outcomes, mean)
    assert similar(t, b) and ultra(t) and loss(w, s, t) <= chosen <= mean
    compressed = tuple(next(x for x in range(n) if f[x] == i) for i in cells)
    hierarchy(matrix(len(m), lambda i, j: t[compressed[i]][compressed[j]]))
    return t, len(outcomes), min(expected_hyp, replacement, over) > 0


def instance(w, s, b, counts, exhaustive=()):
    """Return the fit at the square-root scale and check any requested small scales."""
    assert similar(s, b) and sum(w) == 1 and min(w) >= 0
    h = hyp(w, s)
    assert 0 <= h <= b
    scales = set(exhaustive)
    if h:
        optimal = isqrt(b // h)
        assert optimal >= 1 and optimal**2 * h <= b < (optimal + 1)**2 * h
        scales.add(optimal)
    else:
        # A zero-mass row can violate the inequality away from the support.
        result = matrix(len(w), lambda i, j: s[i][j] if w[i] and w[j] else 0)
        assert ultra(result) and loss(w, s, result) == 0
        counts['zero'] += 1
    for k in sorted(scales):
        info = partition(w, s, b, k, h, k in exhaustive)
        t, samples, mixed = joint(w, s, b, k, h, info)
        counts['partitions'] += 1
        counts['mixed'] += mixed
        counts['pairings'] += k in exhaustive
        counts['draws'] += samples
        if h and k == optimal:
            assert (96 * F(b, k + 1) + 102 * k * h)**2 <= 198**2 * b * h
            result = t
    hierarchy(result)
    assert loss(w, s, result)**2 <= 198**2 * b * h
    if all(s[i][j] <= s[i][i] for i, j in product(range(len(w)), repeat=2)):
        fixed = clipped(result, [s[i][i] for i in range(len(w))])
        assert ultra(fixed) and loss(w, s, fixed) <= loss(w, s, result)
    counts['instances'] += 1
    return result


def upper_gap(x, y, z):
    """Largest minus second largest."""
    _, b, c = sorted((x, y, z))
    return c - b


def three(d, x, y, z):
    return upper_gap(d[x][y], d[y][z], d[z][x])


def four_twice(d, x, y, z, r):
    return upper_gap(d[x][y] + d[z][r], d[x][z] + d[y][r], d[x][r] + d[y][z])


def check_metric(w, d, counts):
    n = len(d)
    points = range(n)
    diameter = max(map(max, d))
    assert similar(d, diameter)
    assert all((d[x][y] == 0) == (x == y) for x, y in product(points, repeat=2))
    assert all(d[x][y] <= d[x][z] + d[z][y] for x, y, z in product(points, repeat=3))
    u = sum(w[x] * w[y] * w[z] * three(d, x, y, z)
            for x, y, z in product(points, repeat=3))
    a = sum(w[x] * w[y] * w[z] * w[r] * four_twice(d, x, y, z, r)
            for x, y, z, r in product(points, repeat=4)) / 2
    s = matrix(n, lambda x, y: diameter - d[x][y])
    assert u == 3 * hyp(w, s)
    t = instance(w, s, diameter, counts)
    sep = min((d[x][y] for x, y in combinations(points, 2)), default=1)
    e = matrix(n, lambda x, y: max(sep, diameter - t[x][y]) if x != y else 0)
    assert similar(e, diameter)
    assert all(e[x][y] > 0 for x, y in combinations(points, 2))
    assert all(three(e, x, y, z) == 0 for x, y, z in product(points, repeat=3))
    assert loss(w, d, e) <= loss(w, s, t)
    assert 3 * loss(w, d, e)**2 <= 198**2 * diameter * u

    kernels = [matrix(n, lambda x, y: F(d[x][r] + d[y][r] - d[x][y], 2)) for r in points]
    defects = [hyp(w, table) for table in kernels]
    assert a == 3 * sum(w[r] * defects[r] for r in points)
    best = min(points, key=defects.__getitem__)
    assert 3 * defects[best] <= a
    for r, s in enumerate(kernels):
        t = instance(w, s, diameter, counts)
        v = clipped(t, [d[x][r] for x in points])
        hierarchy(v)
        tree = matrix(n, lambda x, y: v[x][x] + v[y][y] - 2 * v[x][y])
        assert ultra(v) and similar(tree, 2 * diameter)
        assert all(tree[x][r] == d[x][r] and tree[x][x] == 0 for x in points)
        assert all(tree[x][y] <= tree[x][z] + tree[z][y] for x, y, z in product(points, repeat=3))
        assert all(four_twice(tree, *quad) == 0 for quad in product(points, repeat=4))
        assert loss(w, d, tree) == 2 * loss(w, s, v)
        assert loss(w, d, tree)**2 <= 396**2 * diameter * defects[r]
        if r == best:
            assert 3 * loss(w, d, tree)**2 <= 396**2 * diameter * a
    counts['metrics'] += 1


def binary_fits(n):
    """Each label is inactive or in one of the classes with similarity one."""
    def extend(code, classes):
        if len(code) == n:
            yield matrix(n, lambda i, j: int(code[i] == code[j] >= 0))
        else:
            for c in range(-1, classes + 1):
                yield from extend(code + (c,), max(classes, c + 1))

    yield from extend((), 0)


def sharp_examples():
    for m in (1, 2, 3, 4, 8):
        n = 2 * m
        # Matched pairs have similarity one and every diagonal entry is zero.
        s = matrix(n, lambda i, j: int((i ^ 1) == j))
        w = probability([1] * n)
        h = hyp(w, s)
        optimal = loss(w, s, matrix(n, lambda i, j: 0))
        assert h == F(1, 4 * m**2) and optimal == F(1, 2 * m)
        assert h == optimal**2
        if m <= 3:
            best = n * n
            for t in binary_fits(n):
                assert ultra(t)
                rows = [sum(abs(s[i][j] - t[i][j]) for j in range(n)) for i in range(n)]
                assert min(rows) >= 1
                best = min(best, sum(rows))
            assert F(best, n * n) == optimal

        # In the staircase, measure row-quantization error in units of 1/(2m).
        n = 4 * m
        w = probability([1] * n)
        heights = list(range(1, 2*m + 1)) + [2*m] * (2*m)
        stairs = matrix(n, lambda i, j: min(heights[i], heights[j]))
        assert ultra(stairs) and hyp(w, stairs) == 0
        grid = range(1, 2*m + 1)
        row_best = min(sum(min(abs(j - c) for c in centers) for j in grid)
                       for centers in combinations(grid, m))
        assert row_best == m
        rounded = matrix(n, lambda i, j: stairs[i][j] + stairs[i][j] % 2)
        assert ultra(rounded) and all(len(set(row)) <= m for row in rounded)
        err = loss(w, stairs, rounded) / (2 * m)
        assert F(1, 16 * m) <= F(4 * m * row_best, 2 * m * n * n) <= err <= F(1, 2 * m)

        # Disjoint four-cycles, with unit edges and all other distances two.
        d = matrix(n, lambda i, j: 0 if i == j else
                   1 if i // 4 == j // 4 and (i - j) % 2 else 2)
        e = matrix(n, lambda i, j: 0 if i == j else 1 if i // 2 == j // 2 else 2)
        assert all(three(e, *tri) == 0 for tri in product(range(n), repeat=3))
        u = F(sum(three(d, *tri) for tri in product(range(n), repeat=3)), n**3)
        a = F(sum(four_twice(d, *quad) for quad in product(range(n), repeat=4)), 2*n**4)
        lower = sum(four_twice(d, *range(i, i + 4)) for i in range(0, n, 4))
        assert u == F(3, 8 * m**2) and a == F(3 * (8 * m - 7), 32 * m**3)
        assert loss(w, d, e) == F(2 * lower, n**2) == F(1, 4 * m)
        assert F(3, 32) <= m * m * a <= F(3, 4)


def finite_cases(counts):
    for values in product((0, 1), repeat=6):
        s = symmetric(3, values)
        for weights in [(1, 1, 1), (1, 2, 3), (4, 0, 1)]:
            instance(probability(weights), s, 1, counts, exhaustive=(1, 2))

    # Exhaust a separate family of four-label equal-height inputs.
    for values in product((0, 1, 2), repeat=6):
        data = dict(zip(combinations(range(4), 2), values, strict=True))
        s = matrix(4, lambda i, j: 2 if i == j else data[min(i, j), max(i, j)])
        for weights in [(1, 1, 1, 1), (2, 3, 5, 9)]:
            fit(weights, s, 2)
            counts['direct'] += 1
    sharp = ((1, 0, 1), (0, 1, 1), (1, 1, 1))
    ones = (1, 1, 1)
    assert loss(ones, sharp, fit(ones, sharp, 1)) == hyp(ones, sharp) == 2

    rng = Random(3001)
    for n in (4, 5, 6):
        for _ in range(8):
            weights = probability([rng.randrange(1, 11) for i in range(n)])
            values = [F(rng.randrange(8), 3) for _ in range(n * (n + 1) // 2)]
            instance(weights, symmetric(n, values), F(7, 3), counts, exhaustive=(2, 3))
    # An exact duplication followed by a perturbed three-block example.
    instance(probability([1, 1, 1, 1, 1, 1]), matrix(6, lambda i, j: int(i // 2 == j // 2)),
             1, counts, exhaustive=(2,))
    blocks = ((2, 8, 8), (8, 7, 1), (8, 1, 9))
    varied = matrix(6, lambda i, j: blocks[i // 2][j // 2] + (i + j) % 2)
    old = counts['mixed']
    instance(probability([1] * 6), varied, 10, counts, exhaustive=(2,))
    assert counts['mixed'] > old
    instance((F(1),), ((0,),), 0, counts, exhaustive=(1,))

    for n in range(1, 7):
        check_metric(probability([1] * n),
                     matrix(n, lambda i, j: min(abs(i - j), n - abs(i - j))), counts)
        check_metric(probability(range(1, n + 1)), matrix(n, lambda i, j: F(abs(i - j), 3)),
                     counts)
    check_metric(probability([0, 2, 3, 5]), matrix(4, lambda i, j: (i ^ j).bit_count()), counts)


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    counts = Counter()
    finite_cases(counts)
    sharp_examples()
    print(f"Checked {counts['direct']} equal-height fits and {counts['instances']} "
          f"weighted inputs ({counts['zero']} with zero defect).")
    print(f"Checked {counts['partitions']} partitions, {counts['pairings']} complete "
          f"pairing averages and {counts['draws']} joint outcomes.")
    print(f"Checked {counts['metrics']} metric inputs and all three sharpness families.")


if __name__ == "__main__":
    main()
