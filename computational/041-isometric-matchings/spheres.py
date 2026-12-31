"""Exact two-copy tests at t = 1/2 for the metric group construction."""

from itertools import combinations, permutations, product
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def isometries(d, prefix=()):
    """Extend an ordered list of images, pruning only impossible extensions."""
    i = len(prefix)
    if i == len(d):
        yield prefix
        return
    for x in range(len(d)):
        if x not in prefix and all(d[x][y] == d[i][j] for j, y in enumerate(prefix)):
            yield from isometries(d, prefix + (x,))


def check_example(name, group, multiply, inverse, metric, face_counts):
    # Integer units. The tag of element j is j / (4 * (|H| - 1)).
    unit = 4 * (len(group) - 1)
    t = unit // 2
    tag = {x: i for i, x in enumerate(group)}
    labels = list(product(range(2), group))
    index = {x: i for i, x in enumerate(labels)}
    points = range(len(labels))
    pairs = list(product(points, repeat=2))

    def distance(a, b):
        i, x = a
        j, y = b
        if i > j:
            return distance(b, a)
        if i != j:
            return 4 * unit + tag[multiply(inverse(x), y)]
        if i == 0:
            return unit * metric(x, y)
        return 0 if x == y else unit // 2

    def matrix(entry):
        return [[entry(i, j) for j in points] for i in points]

    d = matrix(lambda i, j: distance(labels[i], labels[j]))
    for i, j in pairs:
        require(d[i][j] == d[j][i], "asymmetric label distance")
        require(d[i][j] == 0 if i == j else d[i][j] > 0, "label separation")
        require(all(d[i][j] <= d[i][k] + d[k][j] for k in points), "label triangle")

    shifts = {a: tuple(index[i, multiply(a, x)] for i, x in labels) for a in group}
    actual = set(isometries(d))
    require(len(actual) == len(group) and actual == set(shifts.values()), "full group")
    delta = {}
    for a, b in product(group, repeat=2):
        g, h = shifts[a], shifts[b]
        require(tuple(g[h[i]] for i in points) == shifts[multiply(a, b)], "group law")
        delta[a, b] = max(d[g[i]][h[i]] for i in points)
        require(delta[a, b] == unit * metric(a, b), "displacement")

    p = matrix(lambda i, j: min(d[g[i]][j] for g in actual))
    q = matrix(lambda i, j: max(d[g[i]][j] for g in actual))
    lower = matrix(lambda i, j: max(0, p[i][j] - t))
    upper = matrix(lambda i, j: q[i][j] + t)
    movement = max(q[i][i] for i in points)
    width = max(upper[i][j] - lower[i][j] for i, j in pairs)
    require(movement == 2 * unit and width == 2 * unit + t, "M or A")
    radius = max(movement, width // 2)  # unit is divisible by four

    def clamp(i, j, value):
        cap = min(radius + lower[i][j], max(2 * radius, p[i][j] + 2 * (radius - t)))
        return min(cap, max(value, p[i][j] + t))

    def check_bridge(w, matches):
        # Reverse cross entries are the transpose. Check both mixed triangle types.
        for i, j in pairs:
            require(w[i][j] > 0, "cross separation")
            for k in points:
                if not (abs(w[i][j] - w[k][j]) <= d[i][k] <= w[i][j] + w[k][j]
                        and abs(w[i][j] - w[i][k]) <= d[j][k] <= w[i][j] + w[i][k]):
                    raise ValueError(f"{name}: mixed triangle at {i}, {j}, {k}")
        require(all(w[i][g[i]] <= t for g in matches for i in points), "lost match")

    counts = []
    for size in range(1, len(group) + 1):
        count = 0
        for subset in combinations(group, size):
            if any(delta[a, b] > 2 * t for a, b in combinations(subset, 2)):
                continue
            count += 1
            matches = [shifts[a] for a in subset]
            w = matrix(lambda i, j: t + min(d[g[i]][j] for g in matches))
            v = matrix(lambda i, j: clamp(i, j, w[i][j]))
            check_bridge(w, matches)
            check_bridge(v, matches)
            error = max(max(upper[i][j] - v[i][j], v[i][j] - lower[i][j])
                        for i, j in pairs)
            require(error == radius, "clamped error")
            require(all(clamp(i, j, v[i][j]) == v[i][j] for i, j in pairs), "fixed box")
        counts.append(count)
    require(counts == face_counts + [0] * (len(group) - len(face_counts)), "face counts")
    print(f"{name}: {len(actual)} isometries, f-vector {face_counts}")


def sphere(k):
    group = list(product(range(2), range(k)))

    def add(x, y):
        return ((x[0] + y[0]) % 2, (x[1] + y[1]) % k)

    def metric(x, y):
        if x == y:
            return 0
        return 2 if x[1] == y[1] else 1

    counts = [comb(k, j) * 2**j for j in range(1, k + 1)]
    check_example(f"S^{k - 1}", group, add, lambda x: (x[0], -x[1] % k), metric, counts)


def symmetric_group():
    group = list(permutations(range(3)))

    def compose(x, y):
        return tuple(x[i] for i in y)

    def inverse(x):
        return tuple(x.index(i) for i in range(3))

    def metric(x, y):
        # Word length with all transpositions as generators.
        if x == y:
            return 0
        return 1 if sum(a != b for a, b in zip(x, y)) == 2 else 2

    check_example("S_3", group, compose, inverse, metric, [6, 9])


if __name__ == "__main__":
    for pairs in range(1, 6):
        sphere(pairs)
    symmetric_group()
    print("PASS: 6 metric group examples")
