"""Small independent checks of the conventions behind the Lean statements.

Run python3 check.py from this directory. No external dependencies.
Each assertion is a necessary test on the indicated finite inputs only.
"""
from fractions import Fraction
from itertools import combinations, product
from platform import python_version


def mat(d, entry):
    return [[int(entry(i, j)) for j in range(d)] for i in range(d)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def sub(a, b):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def rank(rows, p):
    basis = {}
    for r in rows:
        v = [x % p for x in r]
        for i in range(len(v)):
            x = v[i]
            if x == 0:
                continue
            if i not in basis:
                basis[i] = [(y * pow(x, -1, p)) % p for y in v]
                break
            v = [(y - x*z) % p for y, z in zip(v, basis[i])]
    return len(basis)


def shift_checks():
    count = 0
    for d in range(1, 25):
        order = list(range(0, d, 2)) + list(range(1, d, 2))
        a = mat(d, lambda i, j: order[i] == j)
        b = mat(d, lambda i, j: j == i+1)
        c = mat(d, lambda i, j: i == j and i % 2 == 0)
        back = mat(d, lambda i, j: (2*(i % 2)-1) if j == max(i-1, 0) else 0)
        identity = mat(d, lambda i, j: i == j)
        assert mul(list(zip(*a)), a) == identity
        sq = mul(b, b)
        assert mul(c, sq) == mul(sq, c)
        splice = sub(mul(a, sq), mul(b, a))
        residual = sub(mul(back, sub(mul(c, b), mul(b, c))), identity)
        for p in (2, 3, 5, 7):
            assert rank(splice, p) == (d > 1)
            assert rank(residual, p) == 1
            count += 1
    return count


def fits(rows, unknown, d):
    # Check the zero and identity constraints for row-packed binary matrices.
    for i, u in enumerate(unknown):
        mask = sum(((1 << d)-1) << (j*d) for j in u | {i})
        for k in range(i*d, (i+1)*d):
            if rows[k] & mask != (1 << k):
                return False
    return True


def minrank(unknown, d):
    m = d*len(unknown)
    choices = []
    for k in range(m):
        mask = (1 << k)
        free = [j for j in range(m) if j//d != k//d and j//d not in unknown[k//d]]
        choices.append([mask + sum(bit << j for bit, j in zip(bits, free))
                        for bits in product((0, 1), repeat=len(free))])
    ans = m
    for rows in product(*choices):
        assert fits(rows, unknown, d)
        ans = min(ans, rank([[(row >> j) & 1 for j in range(m)] for row in rows], 2))
    return ans


def encoder_length(unknown):
    # Exhaust linear encoders. The decoder may be any function of received bits.
    m = len(unknown)
    for r in range(m+1):
        for cols in product(range(1 << r), repeat=m):
            seen = {}
            ok = True
            for x in range(1 << m):
                broadcast = 0
                for j, col in enumerate(cols):
                    if x >> j & 1:
                        broadcast ^= col
                for i, u in enumerate(unknown):
                    info = tuple(x >> j & 1 for j in range(m) if j != i and j not in u)
                    if seen.setdefault((i, broadcast, info), x >> i & 1) != x >> i & 1:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return r
    raise AssertionError("sending every coordinate must work")


def coding_checks():
    pairs = [(i, j) for i in range(3) for j in range(3) if i != j]
    for bits in product((0, 1), repeat=6):
        unknown = [{j for bit, (k, j) in zip(bits, pairs) if k == i and bit}
                   for i in range(3)]
        assert minrank(unknown, 1) == encoder_length(unknown)
    assert minrank([{1}, {2}, {0}], 2) == 4
    return 64


def binary_span(words):
    subspace = {0}
    for x in words:
        subspace |= {y ^ x for y in subspace}
    return subspace


def scalar_cost(unknown, q, scales=None):
    # Use actual range sets and real birth times rounded to edge lengths.
    # A two-point range forces its unique nonzero vector. Moving that
    # vector to its true birth can only help. Search all further vectors.
    n = len(unknown)
    hub, root = 0, 1
    cores = list(range(2, 2+n))
    probes = list(range(2+n, 2+2*n))
    sides = list(range(2+2*n, 2+3*n))
    points = frozenset(range(3*n+2))
    base = frozenset([hub, root, *cores])
    short = set()
    paid = {frozenset((hub, x)) for x in points if x != hub}
    for x, u, v in zip(cores, probes, sides):
        short.update(frozenset(pair) for pair in product([root, x], [u, v]))
        paid.update(frozenset(pair) for pair in [(root, u), (root, v), (v, x)])
    assert len(paid) == 6*n+1
    ranges = paid | {base, points} | {frozenset([i]) for i in points}
    for i in range(n):
        ranges.add(base | {probes[i]} |
                   {sides[j] for j in range(n) if j != i and i not in unknown[j]})

    for k in range(n+1):
        for s in combinations(sides, k):
            ranges.add(base | set(s))
    assert all(not (u & v) or (u & v) in ranges for u, v in product(ranges, repeat=2))

    twins = {frozenset((x, y)) for x, y in zip(cores, probes)}

    def length(x, y):
        if x == y:
            return 0
        if scales:
            a, b, c = scales
            if hub in (x, y):
                return c
            return a if frozenset((x, y)) in twins else b
        if hub in (x, y):
            return q*min(q, 2)
        return 1 if frozenset((x, y)) in short else min(q, 2)

    for x, y, z in product(points, repeat=3):
        if scales:
            assert length(x, z) <= max(length(x, y), length(y, z))
        else:
            assert length(x, z) <= length(x, y)+length(y, z)
    edges = {s: [(length(x, y), (1 << x) ^ (1 << y)) for x, y in combinations(s, 2)]
             for s in ranges}
    forced = [(s, *edges[s][0]) for s in ranges if len(s) == 2]
    assert len(forced) == len(paid)
    demands = []
    for s in ranges:
        for t, v in edges[s]:
            sub = binary_span(w for a, b, w in forced if a <= s and b <= q*t)
            if v not in sub:
                demands.append((s, q*t, v, sub))
    if not demands:
        return len(forced)

    effects = set()
    for s, pairs in edges.items():
        for t in {t for t, _ in pairs}:
            if not any(s <= a and t <= b for a, b, _, _ in demands):
                continue
            for v in binary_span(w for b, w in pairs if b <= t):
                eff = tuple(min(v ^ u for u in sub) if s <= a and t <= b else 0
                            for a, b, _, sub in demands)
                effects.add(eff)
    # Every supplement has an effect in each demand modulo the relations
    # forced there. Test the exact span of every set of distinct effects.
    for cost in range(1, n+1):
        for choice in combinations(effects, cost):
            if all(any(v ^ x in sub for x in binary_span(col))
                   for (_, _, v, sub), col in zip(demands, zip(*choice))):
                return len(forced)+cost
    raise AssertionError("no budget up to the trivial supplement")


def metric_checks():
    cases = 0
    for n in (1, 2, 3):
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        for bits in product((0, 1), repeat=len(pairs)):
            unknown = [{j for bit, (k, j) in zip(bits, pairs) if k == i and bit}
                       for i in range(n)]
            expected = 6*n+1+encoder_length(unknown)
            for q in (Fraction(3, 2), Fraction(2), Fraction(3)):
                assert scalar_cost(unknown, q) == expected
                cases += 1
            for q, abc in [(Fraction(3), (1, 3, 9)), (Fraction(2), (3, 5, 7))]:
                assert scalar_cost(unknown, q, abc) == expected
                cases += 1
    return cases


def ball_checks():
    # All labeled four-point metrics with distances in {1, 2, 3}.
    # Intersect all balls containing each pair, without the proof's
    # iterative choice of a smallest observed subrange.
    metrics = ultras = 0
    pts = range(4)
    for lengths in product((1, 2, 3), repeat=6):
        dist = [[0]*4 for _ in pts]
        for (x, y), r in zip(combinations(pts, 2), lengths):
            dist[x][y] = dist[y][x] = r
        if any(dist[x][z] > dist[x][y]+dist[y][z] for x, y, z in product(pts, repeat=3)):
            continue
        metrics += 1
        balls = {frozenset(y for y in pts if dist[x][y] <= r) for x in pts for r in range(4)}
        for x, y in combinations(pts, 2):
            hull = frozenset.intersection(*(s for s in balls if x in s and y in s))
            assert max(dist[u][v] for u, v in product(hull, repeat=2)) == dist[x][y]
        if any(dist[x][z] > max(dist[x][y], dist[y][z]) for x, y, z in product(pts, repeat=3)):
            continue
        ultras += 1
        edges = [(x, min(range(x), key=lambda y: dist[x][y])) for x in range(1, 4)]
        for s in balls:
            for x, y in combinations(s, 2):
                reach = {x}
                for _ in range(3):
                    for u, v in edges:
                        if u in s and v in s and dist[u][v] <= dist[x][y] and (u in reach or v in reach):
                            reach.update((u, v))
                assert y in reach
    assert metrics > ultras > 0
    return metrics, ultras


def commutator_checks():
    count = 0
    for d in range(1, 25):
        deriv = mat(d, lambda i, j: j if i+1 == j else 0)
        shift = mat(d, lambda i, j: i == j+1)
        comm = sub(mul(deriv, shift), mul(shift, deriv))
        defect = sub(comm, mat(d, lambda i, j: i == j))
        for p in (2, 3, 5, 7):
            assert rank(defect, p) == int(d % p != 0)
            count += 1
    return count


def scalar_detection():
    # Over F2 the irreducible polynomial t^2 + t + 1 gains roots in
    # two-by-two matrices. Test the matrix-unit restriction from the proof.
    def elements(p):
        for a, b, c, d in product(range(p), repeat=4):
            yield [[a, b], [c, d]]

    def prod(x, y, p):
        return [[z % p for z in row] for row in mul(x, y)]

    roots = []
    for p in (2, 3, 5):
        units = [mat(2, lambda i, j: (i, j) == a) for a in product(range(2), repeat=2)]
        center = []
        for x in elements(p):
            central = all(prod(x, u, p) == prod(u, x, p) for u in units)
            assert central == (x[0][0] == x[1][1] and x[0][1] == x[1][0] == 0)
            if central:
                center.append(x)
            if p == 2:
                y = prod(x, x, p)
                if all((y[i][j]+x[i][j]+(i == j)) % p == 0
                       for i, j in product(range(2), repeat=2)):
                    assert not central
                    roots.append(x)
        assert len(center) == p
    assert len(roots) == 2
    assert all((a*a+a+1) % 2 for a in range(2))
    # A matrix root gives a copy of F4, generated by that root over F2.
    for x in roots:
        field = [mat(2, lambda i, j: (a*(i == j)+b*x[i][j]) % 2)
                 for a, b in product(range(2), repeat=2)]
        assert len({tuple(map(tuple, y)) for y in field}) == 4
        assert all(prod(y, z, 2) in field and prod(y, z, 2) == prod(z, y, 2)
                   for y, z in product(field, repeat=2))
        assert all(rank(y, 2) == 2 for y in field[1:])
    return len(roots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print("Python", python_version())
    print("Shift dimensions and primes", shift_checks())
    print("Binary directed three-receiver instances", coding_checks())
    print("Binary scalar metric budgets", metric_checks())
    print("Metrics and ultrametrics", ball_checks())
    print("Commutator dimensions and primes", commutator_checks())
    print("Noncentral roots over F2 at width two", scalar_detection())
