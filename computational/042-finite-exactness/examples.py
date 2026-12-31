"""Finite checks with rational arithmetic. Run with Python 3.9 or later."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product


def subsets(xs):
    for k in range(len(xs) + 1):
        yield from combinations(xs, k)


def tv(p, q):
    return sum(abs(a - b) for a, b in zip(p, q)) / 2


def rows():
    return [tuple(Q(x, 8) for x in (a, b, 8 - a - b))
            for a in range(9) for b in range(9 - a)]


def threshold():
    # A hook H_j sees every hook and exactly the leaves L_i with i <= j.
    def distance(x, y):
        if x == y:
            return 0
        (a, i), (b, j) = sorted((x, y))
        return 1 if a == 'H' and (b == 'H' or j <= i) else 2

    vertices = list(product('HL', range(5)))
    for x, y, z in product(vertices, repeat=3):
        assert distance(x, y) <= distance(x, z) + distance(z, y)
    count = 0
    for F in subsets(vertices):
        top = max((x for x in F if x[0] == 'H'), default=None)
        center = {x: top if top and distance(x, top) <= 1 else x for x in F}
        for x in F:
            assert center[x] in F and distance(x, center[x]) <= 1
            for y in F:
                if distance(x, y) <= 1:
                    assert center[x] == center[y]  # equal Dirac rows
        count += 1
    # Escape of the common center on full prefixes.
    for j in range(5):
        prefix = [x for x in vertices if x[1] <= j]
        common = [y for y in prefix if all(distance(x, y) <= 1 for x in prefix)]
        assert ('H', j) in common
        assert all(distance(y, ('L', j + 1)) == 2 for y in common)
    print(f"Threshold graph: {count} subsets, 5 prefix extensions")


def missing_center():
    # Star metric restricted to three leaves. Compare all pairs at R = 2.
    leaves = (1, 2, 3)
    def distance(x, y):
        return 0 if x == y else 1 if 0 in (x, y) else 2

    assert all(distance(x, 0) <= 1 for x in (0,) + leaves)
    assert all(distance(x, y) <= 2 for x, y in product(leaves, repeat=2))
    for x in leaves:
        assert {y for y in leaves if distance(x, y) < 2} == {x}
    # A common row can exist exactly when the allowed supports intersect.
    assert not any(all(distance(x, y) < 2 for x in leaves) for y in leaves)
    assert all(distance(x, 1) <= 2 for x in leaves)
    print("Star: radius 1 fails after deleting the center, radius 2 works")


def trim(grid):
    count = 0
    for p, J, anchor in product(grid, subsets(range(3)), range(3)):
        q = [v if i in J else Q(0) for i, v in enumerate(p)]
        removed = 1 - sum(q)
        q[anchor] += removed
        assert sum(q) == 1 and min(q) >= 0
        assert all(i == anchor or (i in J and p[i] > 0)
                   for i, v in enumerate(q) if v)
        assert tv(p, q) <= removed
        count += 1
    print(f"Trimming: {count} choices of row, retained set and anchor")


def atomize(grid):
    cover = ({0, 1}, {1, 2}, {0, 2})
    strict = count = 0
    for order in permutations(cover):
        earlier = set()
        cells = []
        for C in order:
            cells.append(C - earlier)
            earlier.update(C)
        images = [tuple(sum((p[i] for i in cell), Q(0)) for cell in cells)
                  for p in grid]
        assert all(sum(q) == 1 for q in images)
        for i, j in product(range(len(grid)), repeat=2):
            before = tv(grid[i], grid[j])
            after = tv(images[i], images[j])
            assert after <= before
            strict += after < before
            count += 1
    assert strict
    print(f"Atomization: {count} comparisons, {strict} strict contractions")


def medians(grid):
    count = sharp = 0
    for p, q in product(grid, repeat=2):
        if tv(p, q) > Q(1, 8):
            continue
        for u in product((0, 1, 3), repeat=3):
            # x is point 0. Test all data values and an interior tie value.
            expected = sum(w * abs(t - u[0]) for w, t in zip(p, u))
            for m in (0, 1, 2, 3):
                lower = sum(w for w, t in zip(q, u) if t <= m)
                upper = sum(w for w, t in zip(q, u) if t >= m)
                if min(lower, upper) < Q(1, 2):
                    continue
                bound = Q(3, 8) * abs(m - u[0])
                assert bound <= expected
                count += 1
                sharp += 0 < bound == expected
    # An endpoint median in a tie attains equality with positive deviation.
    p = (Q(5, 8), Q(3, 8), Q(0))
    q = (Q(1, 2), Q(1, 2), Q(0))
    assert tv(p, q) == Q(1, 8)
    assert q[0] == q[1] == Q(1, 2)
    assert Q(3, 8) * abs(3 - 0) == p[1] * 3
    assert sharp > 0
    print(f"Medians: {count} tests including ties, {sharp} positive equalities")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    grid = rows()
    threshold()
    missing_center()
    trim(grid)
    atomize(grid)
    medians(grid)
