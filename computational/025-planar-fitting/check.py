"""Rational planar distance fitting and finite checks. Run with --fit for JSON input."""

import argparse
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, lcm


def table(raw):
    """Read a complete symmetric table without converting through binary floats."""
    if not isinstance(raw, (list, tuple)) or any(
        not isinstance(row, (list, tuple)) or len(row) != len(raw) for row in raw
    ):
        raise ValueError("expected a square array")
    if any(type(d) not in (int, str, Fraction) for row in raw for d in row):
        raise ValueError("expected rational entries")
    d = [[Fraction(x) for x in row] for row in raw]
    for i, row in enumerate(d):
        if row[i] or any(x < 0 or x != d[j][i] for j, x in enumerate(row)):
            raise ValueError("entries must be nonnegative and symmetric with diagonal zero")
    return d


def ceil_root(x):
    """Ceiling of the square root of the positive part of a rational."""
    if x <= 0:
        return 0
    a, b = x.numerator, x.denominator
    k = isqrt(a // b)
    return k if b * k * k == a else k + 1


class Rejected(Exception):
    """A failed test at one positive tolerance."""


def signs(q, r):
    """Propagate relative signs on active unordered pairs, oriented by index."""
    n = len(q)
    active = [(i, j) for i, j in combinations(range(n), 2) if q[i][j] > 200 * r[i][j]]
    s = [[0] * n for _ in range(n)]
    for a, b in active:
        if s[a][b]:
            continue
        s[a][b], s[b][a] = 1, -1
        stack = [(a, b)]
        while stack:
            i, j = stack.pop()
            for k, ell in active:
                scale = max(r[i][k], r[j][ell], r[i][ell], r[j][k])
                cross = q[i][ell] + q[j][k] - q[i][k] - q[j][ell]
                if abs(cross) <= 400 * scale:
                    continue
                want = s[i][j] if cross > 0 else -s[i][j]
                if not s[k][ell]:
                    s[k][ell], s[ell][k] = want, -want
                    stack.append((k, ell))
                elif s[k][ell] != want:
                    raise Rejected("sign conflict")
    return s


def potentials(q, r, s):
    """Solve the upper difference bounds. Reverse arcs give the lower bounds."""
    n = len(q)
    arcs = []
    for i, j in product(range(n), repeat=2):
        t = ceil_root(q[i][j])
        u = ceil_root(r[i][j])
        width = Fraction(10**12 * r[i][j], u + t)
        arcs.append((i, j, s[i][j] * t + width))

    # Bellman–Ford from a new source with zero-cost arcs to every vertex.
    y = [Fraction(0)] * n
    for _ in range(n):
        changed = False
        for i, j, weight in arcs:
            upper = y[i] + weight
            if y[j] > upper:
                y[j] = upper
                changed = True
        if not changed:
            return y
    raise Rejected("negative cycle")


class Baseline:
    """Cache the cleared projection and residuals for an integral, nonzero table."""

    def __init__(self, a):
        self.a = a
        self.vertices = v = range(len(a))
        i, j = max(product(v, repeat=2), key=lambda ij: a[ij[0]][ij[1]])
        self.origin = i
        self.m = m = a[i][j]
        self.p = p = [a[i][k]**2 + m**2 - a[j][k]**2 for k in v]
        self.cleared = [
            [(2 * m * a[k][ell])**2 - (p[k] - p[ell])**2 for ell in v]
            for k in v
        ]

    def line_test(self):
        """Recover points (x, y * sqrt(h)) on the integral scale, or return None."""
        q, o, v = self.cleared, self.origin, self.vertices
        b = max(v, key=lambda i: q[o][i])
        h = q[o][b]
        if min(q[o]) < 0:
            return None
        if h == 0:
            if any(any(row) for row in q):
                return None
            h, z = 1, [0] * len(v)
        else:
            z = [q[o][i] - q[i][b] + h for i in v]
            if any((z[i] - z[j])**2 != 4 * h * q[i][j] for i, j in combinations(v, 2)):
                return None

        # The cleared heights are z_i / (2 sqrt(h)). Undo the factor 2m.
        x = [Fraction(p, 2 * self.m) for p in self.p]
        y = [Fraction(t, 4 * self.m * h) for t in z]
        k = isqrt(h)
        if k * k == h:
            y, h = [t * k for t in y], 1
        return list(zip(x, y)), h

    def trial(self, epsilon):
        """Run the normalized test and return coordinates on the integral scale."""
        e = Fraction(epsilon)
        if e <= 0:
            raise ValueError("expected a positive tolerance")
        if self.m <= 10 * e:
            return [(Fraction(0), Fraction(0))] * len(self.a)

        divisor = (2 * self.m * e)**2
        q = [[z / divisor for z in row] for row in self.cleared]
        r = [[d / e + 3 for d in row] for row in self.a]
        if any(q[i][j] < -100 * r[i][j] for i, j in combinations(self.vertices, 2)):
            raise Rejected("negative residual")
        y = potentials(q, r, signs(q, r))
        return [(Fraction(p, 2 * self.m), e * t) for p, t in zip(self.p, y)]


@dataclass(frozen=True)
class Fit:
    points: tuple[tuple[Fraction, Fraction], ...]
    radicand: int
    tolerance: Fraction
    error_bound: Fraction


def square(p, q, h):
    return (p[0] - q[0])**2 + h * (p[1] - q[1])**2


def fits(d, points, h, error):
    """Verify every squared distance against both ends of the allowed interval."""
    if len(d) != len(points) or h < 0 or error < 0:
        return False
    for i, j in combinations(range(len(d)), 2):
        z = square(points[i], points[j], h)
        if not max(0, d[i][j] - error)**2 <= z <= (d[i][j] + error)**2:
            return False
    return True


def measured_bound(d, points, e):
    """Enclose each output distance between consecutive multiples of e."""
    bound = Fraction(0)
    for i, j in combinations(range(len(d)), 2):
        k = ceil_root(square(points[i], points[j], 1) / e**2)
        bound = max(bound, k * e - d[i][j], d[i][j] - max(0, k - 1) * e)
    return min(bound, 10**28 * e)


def solve(raw):
    """Fit a rational table. Both coordinates and bounds use the original units."""
    d = table(raw)
    c = lcm(*(x.denominator for row in d for x in row))
    a = [[int(c * x) for x in row] for row in d]
    e = Fraction(0)
    if not any(any(row) for row in a):
        points, h = [(Fraction(0), Fraction(0))] * len(a), 1
    else:
        base = Baseline(a)
        exact = base.line_test()
        if exact is not None:
            points, h = exact
        else:
            h = 1
            e = Fraction(1, 10**10 * base.m**7)
            while True:
                try:
                    points = base.trial(e)
                    break
                except Rejected:
                    if e >= base.m:
                        raise ArithmeticError("failed at the diameter")
                    e *= 2

    points = tuple((x / c, y / c) for x, y in points)
    e /= c
    bound = measured_bound(d, points, e) if e else Fraction(0)
    if not fits(d, points, h, bound):
        raise ArithmeticError("output failed the squared distance check")
    return Fit(points, h, e, bound)


def triangle(x, y, z):
    return [[0, x, y], [x, 0, z], [y, z, 0]]


def check():
    if not __debug__:
        raise RuntimeError("run finite checks with assertions enabled")

    for x in (0, 1, 2, 3, 4, 15, 16, 10**50):
        for delta in (-1, 0, 1):
            z = x * x + Fraction(delta, 13)
            assert ceil_root(z) == x + (delta == 1)

    rectangle = [[0, 3, 4, 5], [3, 0, 5, 4], [4, 5, 0, 3], [5, 4, 3, 0]]
    for d in ([], [[0]], [[0, 0], [0, 0]], triangle(0, 1, 1), triangle(3, 4, 5), rectangle):
        f = solve(d)
        assert f.tolerance == f.error_bound == 0 and f.radicand == 1
    f = solve(triangle("1/2", "0.5", Fraction(1, 2)))
    assert f.tolerance == 0 and f.radicand == 3
    assert f.points[2] == (Fraction(1, 4), Fraction(1, 4))
    print("7 exact examples, including a triangle with irrational height")

    # Three readings can be repaired by decreasing the largest and
    # increasing both others by one third of the triangle defect.
    exact = 0
    for edges in product(range(4), repeat=3):
        opt = Fraction(max(0, 2 * max(edges) - sum(edges)), 3)
        f = solve(triangle(*edges))
        if opt == 0:
            exact += 1
            assert f.tolerance == 0
        else:
            assert 0 < f.tolerance < 2 * opt
            assert opt <= f.error_bound <= 10**28 * f.tolerance
    print(f"64 three-point tables with known optimum, {exact} exact")

    # Both additional points must be the midpoint. The last reading disagrees.
    duplicate = [[0, 2, 1, 1], [2, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]
    assert Baseline(duplicate).line_test() is None and solve(duplicate).tolerance > 0

    # Equality at either sign threshold imposes no new nonzero sign or relation.
    r = [[3, 1000, 1000], [1000, 3, 1000], [1000, 1000, 3]]
    assert signs(triangle(500000, 500000, 200000), r)[1][2] == 0
    s = signs(triangle(500000, 500000, 400000), r)
    assert s[0][1] == s[0][2] == s[1][2] == 1

    tetrahedron = [[int(i != j) for j in range(4)] for i in range(4)]
    # At baseline length 8 the two interior heights must have absolute
    # value 3. Their prescribed separation 5 conflicts with both choices.
    inconsistent = [[0, 8, 5, 5], [8, 0, 5, 5], [5, 5, 0, 5], [5, 5, 5, 0]]
    for d, reason in (
        (triangle(1, 1, 3), "negative residual"),
        (tetrahedron, "sign conflict"),
        (inconsistent, "negative cycle"),
    ):
        base = Baseline(d)
        assert base.line_test() is None
        try:
            base.trial(Fraction(1, 10**16))
        except Rejected as rejection:
            assert str(rejection) == reason
        else:
            raise AssertionError(f"expected {reason}")
        assert solve(d).tolerance > 0
    short = Baseline(triangle(10, 1, 1))
    assert short.trial(1) == [(0, 0)] * 3
    print("3 rejection mechanisms and the small-diameter branch")

    # The two midpoint heights are +1 and -1. Round the four slant lengths up.
    m = 10**5
    side = m + Fraction(1, 2 * m)
    d = [[0, 2 * m, side, side], [2 * m, 0, side, side],
         [side, side, 0, 2], [side, side, 2, 0]]
    witness = [(-m, 0), (m, 0), (0, 1), (0, -1)]
    delta = Fraction(1, 8 * m**3)
    assert fits(d, witness, 1, delta)
    assert 0 < solve(d).tolerance < 2 * delta

    # Two close pairs, with all four long measurements rounded to m.
    m = 10**20
    d = [[0, 1000, m, m], [1000, 0, m, m], [m, m, 0, 1000], [m, m, 1000, 0]]
    witness = [(0, 0), (0, 1000), (m, 0), (m, -1000)]
    delta = Fraction(2 * 1000**2, m)
    assert fits(d, witness, 1, delta)
    assert 0 < solve(d).tolerance < 2 * delta

    # A unit perturbation of a large rectangle forces nonconstant potentials.
    m = 10**16
    d = [[m * k for k in row] for row in rectangle]
    d[2][3] = d[3][2] = 3 * m + 1
    assert fits(d, [(0, 0), (3 * m, 0), (0, 4 * m), (3 * m, 4 * m)], 1, 1)
    points = Baseline(d).trial(1)
    assert len(set(y for x, y in points)) > 1 and fits(d, points, 1, 10**28)
    assert 0 < solve(d).tolerance < 2
    print("3 noisy examples with independent planar witnesses")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fit", action="store_true", help="read one distance table on stdin")
    args = parser.parse_args()
    if not args.fit:
        check()
        return
    try:
        fit = solve(json.load(sys.stdin, parse_float=Fraction))
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps({
        "points": [[str(x), str(y)] for x, y in fit.points],
        "radicand": str(fit.radicand),
        "tolerance": str(fit.tolerance),
        "error_bound": str(fit.error_bound),
    }, indent=2))


if __name__ == "__main__":
    main()
