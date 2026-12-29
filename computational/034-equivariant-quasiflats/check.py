"""Exact examples of averaging, lattice coordinates and shift displacement."""

from fractions import Fraction as Q
from functools import cache
from itertools import product


# An action with long generators and a short diagonal.
C = 1009


def tau(v):
    a, b = v
    return C * abs(a - b) + abs(b)


def rotate(x, k):
    j = k % len(x)
    return x[j:] + x[:j]


def act(v, x):
    a, b = v
    return ((x[0] + C * (a - b), x[1] + b)
            + rotate(x[2:5], b) + rotate(x[5:], a + b))


def dist(x, y):
    return sum(abs(s - t) for s, t in zip(x, y))


def step(u, v, k=1):
    return (u[0] + k * v[0], u[1] + k * v[1])


def mean(f, v, size):
    @cache
    def averaged(u):
        points = (f(step(u, v, i)) for i in range(size))
        return tuple(Q(sum(row), size) for row in zip(*points))

    return averaged


def averaging(q):
    @cache
    def initial(u):
        return act((u[0] // q, u[1] // q), (0, 0, 4, -5, 1, 3, -3))

    reps = list(product(range(q), repeat=2))
    directions = list(product(range(-3, 4), repeat=2)) + [(10**6, 10**6 + 1)]
    diagonal, axis = (1, 1), (1, 0)

    def costs(f):
        return {v: max(dist(f(u), f(step(u, v))) for u in reps)
                for v in directions}

    f = initial
    old = costs(f)
    before = old[diagonal]
    for w, m in [(diagonal, 3), (axis, 2)]:
        size = m * q
        g = mean(f, w, size)
        new = costs(g)
        assert all(new[v] <= old[v] for v in directions)
        assert q * new[w] == tau(w)
        for u in reps:
            # With arithmetic means, the endpoint estimate is an equality.
            lhs = size * dist(g(u), g(step(u, w)))
            assert lhs == dist(f(u), f(step(u, w, size)))
            for v in directions:
                assert g(step(u, v, q)) == act(v, g(u))
                # Compare one increment with the remaining q - 1 of a period.
                d = dist(g(u), g(step(u, v)))
                assert d >= tau(v) - (q - 1) * new[v]
        if w == diagonal:
            assert q * new[axis] > tau(axis)
        f, old = g, new
    for u in reps:
        for v in directions:
            assert q * dist(f(u), f(step(u, v))) == tau(v)
    print(f"q={q}: worst diagonal cost {before} -> {old[diagonal]}. "
          f"Isometric on {len(reps) * len(directions)} tested increments.")


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def frame():
    # Vertices of the convex hull of the integral points with tau <= B.
    B = 1000 * (tau((1, 0)) + tau((0, 1)) + 1)
    k, r = divmod(B, C)
    corners = [(B, B), (-B, -B)]
    corners += [(s + t, t) for s, t in product((-k, k), (-r, r))]
    assert all(tau(v) == B for v in corners)
    u, v = max(product(corners, repeat=2), key=lambda p: det(*p))
    index = det(u, v)
    assert index == k * B > 1

    def axes(z):
        return (Q(B * det(z, v), index), Q(B * det(u, z), index))

    for z in corners:
        assert max(map(abs, axes(z))) <= B
    for z in [(1, 0), (1, 1)]:
        assert max(map(abs, axes(z))) <= Q(3, 2) * tau(z)
    for z in product(range(-8, 9), repeat=2):
        x, y = map(abs, axes(z))
        assert tau(z) <= x + y
        assert x * x + y * y <= 2 * (Q(3, 2) * tau(z)) ** 2
        assert tau(z) ** 2 <= 2 * (x * x + y * y)

    for q in (B, B + 17, 7 * B):
        for x, y in product((Q(i, 7) for i in range(-9, 10)), repeat=2):
            a, b = x * q // B, y * q // B
            z = step(step((0, 0), u, a), v, b)
            s, t = axes(z)
            assert 0 <= x - s / q < 1 and 0 <= y - t / q < 1
    print(f"Maximal determinant {index} for the six corners at B={B}.")


# The affine bilateral shift. Every coordinate below has denominator size.
def orbit(q, m):
    size = q * m

    @cache
    def point(r):
        exponents = [(r + i) // q for i in range(size)]
        w = {}
        for k in exponents:
            for j in range(min(0, k), max(0, k)):
                w[j] = w.get(j, 0) + (1 if k > 0 else -1)
        return sum(exponents), w

    def shift(w, k):
        y = {j + k: z for j, z in w.items()}
        for j in range(min(0, k), max(0, k)):
            y[j] = y.get(j, 0) + (size if k > 0 else -size)
        return y

    def square(y, z):
        return sum((y.get(j, 0) - z.get(j, 0)) ** 2 for j in y.keys() | z.keys())

    for r in range(q):
        x, w = point(r)
        for k in range(-5, 6):
            y, z = point(r + k * q)
            assert y == x + size * k and square(z, shift(w, k)) == 0
        for d in range(-4 * q, 4 * q + 1):
            y, z = point(r + d)
            assert y - x == m * d
            assert square(w, z) <= m * d * d
            if abs(d) == 1:
                assert square(w, z) == m

    _, w = point(0)
    for k in (m, m + 1, 2 * m, m * m):
        # For k >= m the convolution of two intervals has a plateau.
        excess_sq = Q(square(w, shift(w, k)), size**2)
        assert excess_sq == k - Q(m * m - 1, 3 * m)
    print(f"Shift q={q}, m={m}: squared unit excess {Q(m, size**2)}, "
          f"squared excess after {m*m} periods {excess_sq}.")


if __name__ == "__main__":
    for period in (1, 3, 5):
        averaging(period)
    frame()
    for length in (4, 16, 64):
        orbit(3, length)
