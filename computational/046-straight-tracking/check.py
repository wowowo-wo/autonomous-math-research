"""Finite exact checks for Growth and uniqueness of visual boundaries."""
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def ordered():
    # The least row and column can be eliminated at the same time.
    rng = Random(20270102)
    margin = 16
    total = 0
    for n in range(2, 8):
        for _ in range(12):
            # Row and column translations preserve the exchange inequalities.
            a, b = [[rng.randrange(-25, 26) for _ in range(n)] for _ in range(2)]
            m = [[10000 + a[i] + b[j] - 25*(i-j)**2 + rng.randrange(-3, 4)
                  for j in range(n)] for i in range(n)]
            for i in range(n):
                for j, k in product(range(i+1, n), repeat=2):
                    require(m[i][i]+m[k][j]-m[i][j]-m[k][i] > 2*margin, "mixed exchange")
            u, v = [0]*n, [0]*n
            for i in reversed(range(n)):
                u[i] = max((m[i][j]+margin-v[j] for j in range(i+1, n)), default=0)
                v[i] = m[i][i]-u[i]
            for i, j in product(range(n), repeat=2):
                gap = u[i]+v[j]-m[i][j]
                require(gap == 0 if i == j else gap >= margin, "weights")
            for perm in permutations(range(n)):
                moved = sum(i != j for i, j in enumerate(perm))
                loss = sum(m[i][i]-m[i][j] for i, j in enumerate(perm))
                require(loss >= moved*margin, "permutation deficit")
                total += 1

    # Pairwise swaps alone do not suffice.
    m = [[0, 1, -50], [-50, 0, 1], [1, -50, 0]]
    require(all(-m[i][j]-m[j][i] > 2*margin for i, j in permutations(range(3), 2)),
            "pairwise swaps")
    require(sum(m[i][(i+1) % 3] for i in range(3)) > 0, "three-cycle gain")
    require(8192*105*2**18 < 2**38, "fifth-power constant")
    return total


def norm_sq(v):
    r, x = v
    return max(r*r, r*r/4+x*x)


def delta(x, y):
    return x[0]-y[0], x[1]-y[1]


def sector():
    # Rational points on the ellipse. No floating-point trigonometry.
    rho = Q(10**8)
    radius = 1600*rho
    p = radius/2, radius/400
    signs = (-1, 1)
    points = {}
    n = 8
    for j, s in product(range(n), signs):
        t = Q(j, 5000)
        u, v = 4*t/(1+t*t), (1-t*t)/(1+t*t)
        point = p[0]+s*rho*u, p[1]+s*rho*v
        require(0 <= 100*point[1] <= point[0], "sector membership")
        require(norm_sq(delta(point, p)) == rho**2, "center distance")
        points[j, s] = point
    for i, j in product(points, repeat=2):
        d2 = norm_sq(delta(points[i], points[j]))
        if i[0] == j[0] and i[1] != j[1]:
            require(d2 == (2*rho)**2, "opposite")
        else:
            require(d2 <= (2*rho-2)**2, "unmatched")
    codes = set()
    for bit in product(signs, repeat=n):
        radii = {(i, s): rho+s*bit[i]*Q(1, 2) for i, s in points}
        require(all(r+Q(1, 2) >= rho for r in radii.values()), "anchor")
        for i in range(n):
            require(radii[i, 1]+radii[i, -1] == 2*rho, "tight radii")
        codes.add(tuple(radii[i, 1] for i in range(n)))
    require(len(codes) == 2**n, "independent signs")
    return len(codes)


def sharp():
    # Check the separately convex comparison in the supplementary rank-two example.
    total = 0
    for n in (4, 5, 8):
        length = n**3
        grid = [Q(j*length, 48) for j in range(49)]
        h = lambda t: t*(length-t)/n**4
        d = lambda x, y: max(abs(x-y), h(y)+(x-y)**2/n**4)
        require(d(Q(length, 2), Q(length, 2)) == Q(n*n, 4), "rank two midpoint")
        step = grid[1]
        for x in grid:
            for y in grid:
                slack = d(x, y)-max(abs(x-y), h(y))
                require(0 <= slack <= Q(1, 4), "plane comparison")
                total += 1
            for values in ([d(x, y) for y in grid], [d(y, x) for y in grid]):
                increments = [q-p for p, q in zip(values, values[1:])]
                require(increments == sorted(increments), "separate convexity")
                require(max(map(abs, increments)) <= step, "speed")
    return total


if __name__ == "__main__":
    print(f"{ordered()} permutations, {sector()} sign patterns, {sharp()} arm pairs PASS")
