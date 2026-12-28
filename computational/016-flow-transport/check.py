"""Exact finite checks for Sections 2–4. Uses only the standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product


def law(x):
    # Round to adjacent integers with the indicated mean.
    i = x.numerator // x.denominator
    return {i: 1 - (x - i), i + 1: x - i}


def couple(x, y):
    # Draw a common uniform threshold. Partition [0,1] at the two CDF jumps.
    a, b = law(x), law(y)
    jumps = sorted({Q(0), Q(1), a[min(a)], b[min(b)]})
    joint = defaultdict(Q)
    for lo, hi in zip(jumps, jumps[1:]):
        s = min(a) if lo < a[min(a)] else max(a)
        t = min(b) if lo < b[min(b)] else max(b)
        joint[s, t] += hi - lo
    for side, marginal in enumerate((a, b)):
        for i, mass in marginal.items():
            assert sum(p for pair, p in joint.items() if pair[side] == i) == mass
    assert sum(abs(s - t) * p for (s, t), p in joint.items()) == abs(x - y)
    return joint


def check_product():
    # Integer terminal labels, two interior labels and a zero capacity edge.
    labels = [(Q(0), Q(0)), (Q(2), Q(1)), (Q(1), Q(2)),
              (Q(1, 3), Q(7, 4)), (Q(5, 3), Q(1, 4))]
    edges = [(0, 3, 2), (1, 4, 5), (2, 4, 3), (3, 4, 7), (4, 3, 2), (0, 1, 0)]
    cap = defaultdict(Q)
    labels_cost = [Q(0), Q(0)]
    for u, v, weight in edges:
        x, y = labels[u], labels[v]
        factors = [couple(a, b) for a, b in zip(x, y)]
        mass = Q(0)
        for ((s, t), p), ((i, j), q) in product(*(f.items() for f in factors)):
            left, right = (s, i), (t, j)
            mass += p * q
            if u < 3:
                assert left == x
            if v < 3:
                assert right == y
            if left != right:
                cap[tuple(sorted((left, right)))] += weight * p * q
        assert mass == 1
        for k in (0, 1):
            labels_cost[k] += weight * abs(x[k] - y[k])
    for k in (0, 1):
        assert sum(c * abs(s[k] - t[k]) for (s, t), c in cap.items()) == labels_cost[k]


def check_trim():
    # Tree pseudometrics, including zero legs and several choices of collapse radius.
    for legs in product(range(4), repeat=4):
        def d(i, j):
            return 0 if i == j else legs[i] + legs[j]

        radius = min(Q(d(0, b) + d(0, c) - d(b, c), 2)
                     for b, c in combinations(range(1, 4), 2))
        assert radius == legs[0]
        for i, j in combinations(range(4), 2):
            h = lambda v: max(d(0, v) - radius, 0)
            g = lambda v: max(radius - d(0, v), 0)
            new = min(d(i, j), h(i) + h(j))
            assert new == d(i, j) - (radius if i == 0 else 0)
            assert new + abs(g(i) - g(j)) <= d(i, j)


if __name__ == "__main__":
    for i, j in product(range(-10, 11), repeat=2):
        couple(Q(i, 4), Q(j, 4))
    check_product()
    check_trim()
    print("441 one-dimensional couplings, product capacities and 256 tree metrics checked")
