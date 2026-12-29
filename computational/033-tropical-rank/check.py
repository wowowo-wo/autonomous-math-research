"""Exact finite checks for tropical rank and metric products."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import isqrt, lcm


def table(points, entry):
    return tuple(tuple(entry(x, y) for y in points) for x in points)


def metric(points, entry):
    a = table(points, entry)
    for i, row in enumerate(a):
        assert row[i] == 0
        for j, d in enumerate(row):
            assert d == a[j][i] and (d > 0 or i == j)
            assert all(d <= row[k] + v for k, v in enumerate(a[j]))
    return a


@cache
def orders(k):
    return tuple(permutations(range(k)))


def scores(a, rows, cols, direct=False):
    """The two largest assignment values, counting ties."""
    k = len(rows)
    block = [[a[i][j] for j in cols] for i in rows]
    if direct or k <= 5:
        first = second = None
        for p in orders(k):
            v = sum(row[j] for row, j in zip(block, p))
            if first is None or v > first:
                first, second = v, first
            elif second is None or v > second:
                second = v
        return first, second

    # For larger blocks keep the top two prefixes for each set of used columns.
    states = {0: [0]}
    for row in block:
        next_scores = {}
        for mask, prefix in states.items():
            for j, value in enumerate(row):
                bit = 1 << j
                if not mask & bit:
                    bucket = next_scores.setdefault(mask | bit, [])
                    for v in prefix:
                        bucket.append(v + value)
        states = {key: sorted(values, reverse=True)[:2]
                  for key, values in next_scores.items()}
    return tuple(states[(1 << k) - 1])


def gap(a, rows, cols):
    first, second = scores(a, rows, cols)
    return first - second


def minors(a, k):
    return product(combinations(range(len(a)), k), repeat=2)


def rank(a):
    for k in range(len(a), 1, -1):
        if any(gap(a, x, y) > 0 for x, y in minors(a, k)):
            return k
    return 1


def tournaments():
    hist = Counter()
    for n in range(2, 6):
        labels = range(n)
        edges = tuple(combinations(labels, 2))
        for bits in product((0, 1), repeat=len(edges)):
            a = [[0] * n for _ in labels]
            for (i, j), b in zip(edges, bits):
                a[i][j], a[j][i] = -b, b - 1
            total = table(labels, lambda i, j: a[i][j] + a[j][i])
            assert all(a[i][i] + a[j][j] - total[i][j] == 1 for i, j in edges)
            assert scores(total, labels, labels) == (0, -2)
            hist[rank(a)] += 1
            if n == 3:
                cyclic = a[0][1] == a[1][2] == a[2][0]
                assert (gap(a, labels, labels) == 0) == cyclic
    print(f"Ranks of {sum(hist.values())} tournaments of orders 2 to 5: "
          f"{dict(sorted(hist.items()))}.")

    for m in range(1, 257):
        s = (isqrt(8 * m * m) + 1) // 2
        t = m + s
        k = 2 * m + s + 1
        area = sum(min(j - 1, t) for j in range(k - t + 1, k + 1))
        assert area == m * m + 2 * m * s + s * (s + 1) // 2
        assert area >= 2 * m * t
    print("Checked the corner count for 1 <= m <= 256.")


def explicit_tournament():
    ids = range(32)
    squares = {i * i % 43 for i in range(1, 43)}
    a = table(ids, lambda i, j: -int((j - i) % 43 in squares))
    assert all(a[i][i] == 0 for i in ids)
    assert all(a[i][j] + a[j][i] == -1 for i, j in combinations(ids, 2))

    # No five rows have four common entries equal to -1. This excludes
    # every triangular certificate of order nine, in any row and column order.
    masks = [sum(1 << j for j, v in enumerate(row) if v == -1) for row in a]
    common = max((u & v & w & x & y).bit_count()
                 for u, v, w, x, y in combinations(masks, 5))
    assert common == 3
    rows = (0, 1, 2, 19, 7, 3, 4, 5)
    cols = (30, 31, 24, 15, 25, 11, 16, 17)
    assert len(set(rows)) == len(set(cols)) == 8
    assert scores(a, rows, cols) == scores(a, rows, cols, direct=True) == (0, -1)
    print("Explicit 32 by 32 example: rank 8, rank after adding the transpose 32.")
    return a


@cache
def pairings(labels):
    """Enumerate unordered partitions into pairs."""
    if not labels:
        return ((),)
    return tuple(((labels[0], labels[j]),) + tail
                 for j in range(1, len(labels))
                 for tail in pairings(labels[1:j] + labels[j + 1:]))


def paired_error(a, k):
    """Largest loss forced by a prescribed pairing with k pairs."""
    answer = 0
    for labels in combinations(range(len(a)), 2 * k):
        best_paired = 2 * max(sum(a[x][y] for x, y in matching)
                              for matching in pairings(labels))
        _, second = scores(a, labels, labels)
        answer = max(answer, best_paired - second)
    return answer


def list_error(a, k):
    return max((gap(a, x, y) for x, y in minors(a, k)), default=0)


def line_and_maximum():
    checked = 0
    for x, y, z in product((1, 2, 3), repeat=3):
        if 2 * max(x, y, z) > x + y + z:
            continue
        a = ((0, x, y), (x, 0, z), (y, z, 0))
        top = 10 * max(x, y, z)
        line = metric(tuple(product(range(3), (0, 1, top))),
                      lambda u, v: a[u[0]][v[0]] + abs(u[1] - v[1]))
        for k in (2, 3):
            assert list_error(a, k) == paired_error(line, k)

        b = metric(tuple(product(range(3), (0, 2))),
                   lambda u, v: max(a[u[0]][v[0]], abs(u[1] - v[1])))
        for k, j in product(range(2, 5), (2, 3)):
            assert list_error(b, k + j - 1) <= max(list_error(a, k), 4 if j == 2 else 0)
        checked += 1
    print(f"Checked the line and maximum products for {checked} three-label metrics.")


def squares(a):
    n = len(a)
    labels = tuple(product(range(2), range(n)))

    def base(x, y):
        i, j = x[1], y[1]
        if x[0] == y[0]:
            return int(i != j)
        return 2 + (a[j][i] if x[0] else a[i][j])

    v = metric(labels, base)
    for k in (1, 7, 1000):
        # The second coordinate exchanges the two copies of each label.
        square = metric(range(2 * n), lambda i, j: k * (v[i][j] + v[i ^ n][j ^ n]))
        for i in range(2 * n):
            assert square[i][i ^ n] == 4 * k
            assert max(square[i][j] for j in range(2 * n) if j != i ^ n) == 3 * k
        # Every other permutation must move at least two arrows.
        assert square[0][n + 1] + square[1][n] == 6 * k
    print("Square witnesses on 32 pairs have exact losses 2, 14 and 2000.")


def separation():
    # Four pairs on the first level and two pairs on the second.
    labels = [(k, side, i) for k, n in ((1, 4), (2, 2))
              for side, i in product(range(2), range(n))]

    def dist(x, y):
        k, side, i = x
        l, other, j = y
        if k != l:
            return k + l
        if x == y:
            return 0
        return k if side != other and i != j else 2 * k

    a = metric(labels, dist)
    assert paired_error(a, 3) == 0
    assert gap(a, range(4), range(4, 8)) == 2
    assert scores(a, (0, 1, 6, 7), (0, 1, 6, 7)) == (8, 6)
    print("Two-level example: zero paired error at three pairs, list gap 2 at order four.")


def endpoint_examples():
    labels = tuple(product(range(4), range(2)))
    a = metric(labels, lambda x, y: 0 if x == y else 1 + int(x[0] == y[0]))
    for x in combinations(range(8), 4):
        for y in permutations(range(8), 4):
            assert any(a[x[i]][y[i]] + a[x[j]][y[j]] - a[x[i]][y[j]] - a[x[j]][y[i]] <= 2
                       for i, j in combinations(range(4), 2))
    assert gap(a, range(0, 8, 2), range(1, 8, 2)) == 2

    unit = 4 * lcm(*range(1, 9))
    factors = []
    for c in (0, 5 * unit // 2):
        radius = [c + (1 + i) * unit for i in range(8)]
        extra = [c // 2 + unit // (i + 1) for i in range(8)]

        def dist(x, y):
            if x == y:
                return 0
            i, j = x[0], y[0]
            return radius[i] + radius[j] + (extra[i] if i == j else 0)

        d = metric(tuple(product(range(8), range(2))), dist)
        factors.append(d)
        for k in range(2, 9):
            value = gap(d, range(0, 2 * k, 2), range(1, 2 * k, 2))
            assert value == extra[k - 2] + extra[k - 1] > c
    # Pair entries of the two lists coordinatewise in the sum product.
    total = table(range(16), lambda i, j: factors[0][i][j] + factors[1][i][j])
    for k in range(2, 9):
        rows, cols = range(0, 2 * k, 2), range(1, 2 * k, 2)
        assert gap(total, rows, cols) == sum(gap(d, rows, cols) for d in factors)
    print("Checked the endpoint examples and additive gaps on finite initial segments.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    tournaments()
    line_and_maximum()
    squares(explicit_tournament())
    separation()
    endpoint_examples()
