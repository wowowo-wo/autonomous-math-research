"""Finite, exact checks for Stability of Metric Completions from Interval Data."""

from fractions import Fraction
from itertools import combinations, permutations, product


def join(a, b):
    return tuple(map(max, a, b))


def meet(a, b):
    return tuple(map(min, a, b))


def below(a, b):
    return all(x <= y for x, y in zip(a, b))


def norm(a, b):
    return max(abs(x - y) for x, y in zip(a, b))


def outside(d, lo, hi):
    return max(max(0, l - x, x - u) for x, l, u in zip(d, lo, hi))


def greatest(tables):
    return tuple(map(max, zip(*tables)))


def least(tables):
    return tuple(map(min, zip(*tables)))


class Space:
    """Tables store just the entries above the diagonal, in lexicographic order."""

    def __init__(self, n):
        self.labels = range(n)
        self.pairs = tuple(combinations(self.labels, 2))
        self.index = {(x, y): k for k, pair in enumerate(self.pairs)
                      for x, y in (pair, pair[::-1])}
        self.triangles = [(self.index[i, j], self.index[j, k], self.index[i, k])
                          for i, j, k in combinations(self.labels, 3)]

    def table(self, f):
        return tuple(f(i, j) for i, j in self.pairs)

    def metric(self, d):
        if min(d) <= 0:
            return False
        for i, j, k in self.triangles:
            a, b, c = d[i], d[j], d[k]
            if a + b < c or a + c < b or b + c < a:
                return False
        return True

    def matrix(self, d):
        a = [[0] * len(self.labels) for _ in self.labels]
        for (x, y), v in zip(self.pairs, d):
            a[x][y] = a[y][x] = v
        return a

    def close(self, upper):
        """Floyd--Warshall, used independently of the shortcut formula."""
        a = self.matrix(upper)
        for k in self.labels:
            for i in self.labels:
                for j in range(i):
                    z = a[i][k] + a[k][j]
                    if z < a[i][j]:
                        a[i][j] = a[j][i] = z
        return tuple(a[i][j] for i, j in self.pairs)

    def envelopes(self, lo, hi):
        top = self.close(hi)
        if not below(lo, top):
            return None
        u = self.matrix(top)
        low = self.table(lambda x, y: max(0, max(
            lo[k] - u[i][x] - u[y][j] for (i, j), k in self.index.items())))
        return low, top

    def transfer(self, d, lo, hi, b):
        """Intersect the original readings with simultaneous error intervals."""
        hi = meet(hi, tuple(x + t for x, t in zip(d, b)))
        lo = join(lo, tuple(x - t for x, t in zip(d, b)))
        q = self.close(hi)
        return q if below(lo, q) else None

    def shortcut(self, d, top, b):
        """Take one paid step between two legs in the upper metric."""
        u = self.matrix(top)
        s = self.matrix(tuple(x + t for x, t in zip(d, b)))
        first = [[min(u[x][a] + s[a][j] for a in self.labels)
                  for j in self.labels] for x in self.labels]
        return self.table(lambda x, y: min(u[x][y], min(
            first[x][j] + u[j][y] for j in self.labels)))

    def paths(self):
        """Simple paths up to reversal, with the closing pair listed separately."""
        for k in range(2, len(self.labels) + 1):
            for v in permutations(self.labels, k):
                if v[0] < v[-1]:
                    path = tuple(self.index[i, j] for i, j in zip(v, v[1:]))
                    yield v, path, self.index[v[0], v[-1]]

    def radius(self, lo, hi):
        """Minimize lower weight for each possible walk length."""
        low = self.matrix(lo)
        cost = [[0 if i == j else None for j in self.labels] for i in self.labels]
        r = Fraction(0)
        for k in range(1, len(self.labels)):
            cost = [[min((cost[i][z] + low[z][j] for z in self.labels
                          if z != j and cost[i][z] is not None), default=None)
                     for j in self.labels] for i in self.labels]
            r = max(r, max(Fraction(u - cost[x][y], k + 1)
                           for (x, y), u in zip(self.pairs, hi)))
        return r

    def centers(self, lo, hi, brute=False):
        r = self.radius(lo, hi)
        if len(self.labels) <= 7:
            assert r == max(Fraction(hi[f] - sum(lo[j] for j in path), len(path) + 1)
                            for _, path, f in self.paths())
        width = max(u - l for l, u in zip(lo, hi))
        n = len(self.labels)
        assert width <= 2 * r and n * r <= (n - 1) * width

        # Multiply by the denominator of r to work on an integral lattice.
        s, t = r.denominator, r.numerator
        l = tuple(s * z for z in lo)
        u = tuple(s * z for z in hi)
        caps = tuple(x + t for x in l)
        free = self.close(caps)
        fixed = meet(u, free)
        assert self.metric(free) and self.metric(fixed)
        assert below(l, fixed) and fixed == self.close(meet(u, caps))
        for p in (free, fixed):
            assert max(norm(p, u), norm(p, l)) == t
        if brute:
            # Independent enumeration of all strict centers on this lattice.
            axes = [range(max(1, y - t), x + t + 1) for x, y in zip(l, u)]
            all_free = tuple(p for p in product(*axes) if self.metric(p))
            all_fixed = tuple(p for p in all_free if below(l, p) and below(p, u))
            assert free == greatest(all_free) and fixed == greatest(all_fixed)
        return r, free, fixed


def small_boxes():
    s = Space(3)
    inputs = tuple(d for d in product(range(1, 4), repeat=3) if s.metric(d))
    intervals = [(x, y) for x in range(1, 4) for y in range(x, 4)]
    families = []
    stars = [s.table(lambda i, j: c[i] + c[j]) for c in product((0, 1), repeat=3)]
    for box in product(intervals, repeat=3):
        lo, hi = zip(*box)
        members = tuple(d for d in inputs if below(lo, d) and below(d, hi))
        bounds = s.envelopes(lo, hi)
        if not members:
            assert bounds is None
            continue
        l, u = bounds
        assert l == least(members) and u == greatest(members)
        r, free, fixed = s.centers(l, u, brute=True)
        for q in members:
            for x, y, z in zip(q, free, fixed):
                assert abs(z - r.denominator * x) <= abs(y - r.denominator * x)
        nearest, prescribed = {}, {}
        for d in inputs:
            errors = [norm(d, q) for q in members]
            t = min(errors)
            assert t == outside(d, l, u)
            for w in stars:
                fits = all(lo_i - t_i <= x <= hi_i + t_i for x, lo_i, hi_i, t_i
                           in zip(d, l, u, w))
                q = s.transfer(d, lo, hi, w)
                assert fits == (q is not None)
                if fits:
                    assert q == s.shortcut(d, u, w) and s.metric(q)
            for a in {t, 1}:
                candidates = tuple(q for q, z in zip(members, errors) if z <= a)
                p = s.transfer(d, lo, hi, (a,) * 3)
                if not candidates:
                    assert p is None
                    continue
                assert p == s.shortcut(d, u, (a,) * 3) == greatest(candidates)
                if a == t:
                    nearest[d] = p
                if a == 1:
                    prescribed[d] = p
        for mapping, factor in ((nearest, 2), (prescribed, 1)):
            for a, b in combinations(mapping, 2):
                assert norm(mapping[a], mapping[b]) <= factor * norm(a, b)
        families.append((l, u, members, {d: norm(d, nearest[d]) for d in inputs}))

    # Literal directed distances between finite sets of integer metrics.
    for l, u, members, _ in families:
        for ll, uu, _, distances in families:
            excess = max(distances[d] for d in members)
            assert excess == max(outside(l, ll, uu), outside(u, ll, uu))

    # Sharp factor two for the greatest nearest selection.
    l, u = s.envelopes((1, 0, 0), (1, 5, 5))
    assert not s.metric(l)
    p = [s.shortcut((i,) * 3, u, (outside((i,) * 3, l, u),) * 3) for i in (2, 3)]
    assert p == [(1, 3, 3), (1, 5, 5)] and norm(*p) == 2
    print(f"Checked {len(inputs)} metrics, {len(families)} feasible boxes and "
          f"{len(families)**2} directed excesses on three labels.")


def center_extremes():
    for n in range(2, 15):
        s = Space(n)
        cases = [(((1,) * len(s.pairs), (2,) * len(s.pairs)), Fraction(1, 2)),
                 ((s.table(lambda i, j: j - i - 1), s.table(lambda i, j: j - i)),
                  Fraction(n - 1, n))]
        for (l, u), expected in cases:
            assert s.envelopes(l, u) == (l, u)
            assert s.centers(l, u)[0] == expected
            if min(l) == 0:
                # One positive gap of 1/100, after clearing denominators.
                for cut in range(n - 1):
                    trial = s.table(lambda i, j: 100 * (j - i) - 99 * (i <= cut < j))
                    assert s.metric(trial)
                    assert all(100 * a <= b <= 100 * c for a, b, c in zip(l, trial, u))
    print("Checked both sharp width bounds for 2 through 14 labels.")


def line(s, vertices, gaps, ceiling):
    where = {vertices[0]: 0}
    for x, y, length in zip(vertices, vertices[1:], gaps):
        where[y] = where[x] + length
    return s.table(lambda i, j: abs(where[i] - where[j])
                   if i in where and j in where else ceiling)


def weighted():
    s = Space(4)
    # Enumerate twice the vertex allowances, allowing zeros.
    stars = {s.table(lambda i, j: (c[i] + c[j]) // 2)
             for c in product(range(7), repeat=4)
             if all((c[i] + c[j]) % 2 == 0 and 2 <= c[i] + c[j] <= 6
                    for i, j in s.pairs)}
    rejected = 0
    for w in product((1, 2, 3), repeat=6):
        bad = False
        for size in (3, 4):
            for v in permutations(s.labels, size):
                if size == 3:
                    x, y, z = v
                    high = (s.index[x, y],)
                    low = (s.index[x, z], s.index[y, z])
                else:
                    x, y, z, a = v
                    high = (s.index[x, a], s.index[y, z])
                    low = (s.index[x, y], s.index[z, a])
                violation = sum(w[i] for i in high) > sum(w[i] for i in low)
                # A nonstar array needs only one obstruction.
                if not violation and w not in stars:
                    continue
                d = line(s, v, (5,) * (size - 1), 100)
                lo, hi = [1] * 6, [100] * 6
                for i in high:
                    lo[i] = hi[i] = d[i]
                assert s.metric(d) and below(lo, d) and below(d, hi)
                old = s.envelopes(lo, hi)
                assert old == (tuple(lo), tuple(hi))
                for i in high:
                    sign = 1 if size == 4 and i == high[0] else -1
                    lo[i] = hi[i] = d[i] + sign * w[i]
                new = s.envelopes(lo, hi)
                assert new == (tuple(lo), tuple(hi))
                assert all(abs(a - b) <= t for a, b, t in zip(old[0], new[0], w))
                assert all(abs(a - b) <= t for a, b, t in zip(old[1], new[1], w))
                q = s.transfer(d, lo, hi, w)
                if violation:
                    assert q is None
                    bad = True
                    break
                assert q is not None and s.metric(q) and q == s.shortcut(d, hi, w)
            if bad:
                break
        assert bad == (w not in stars)
        rejected += bad
    print(f"Checked 729 weight arrays, including {rejected} explicit failures of transfer.")


def cycles(s):
    """All simple cycles of the complete graph, up to rotation and reversal."""
    for k in range(3, len(s.labels) + 1):
        for v in permutations(s.labels, k):
            if v[0] != min(v) or v[1] > v[-1]:
                continue
            edges = frozenset(s.index[a, b] for a, b in zip(v, v[1:] + v[:1]))
            chords = {s.index[pair] for pair in combinations(v, 2)} - edges
            yield edges, chords


def tag_tests(s, observed, exact):
    """Each test compares a sum of changes with a sum of budgets."""
    tests = [((i,), (i,)) for i in observed]
    for edges, chords in cycles(s):
        if chords & exact:
            continue
        for flags in product((False, True), repeat=len(edges)):
            transfer = {i for i, flag in zip(edges, flags) if flag}
            reading = edges - transfer
            if transfer and not transfer & exact and reading <= observed:
                tests.append((tuple(reading), tuple(transfer)))
    return tests


def allowed_paths(s, exact):
    for vertices, path, f in s.paths():
        complete = {s.index[pair] for pair in combinations(vertices, 2)}
        if not (complete - set(path)) & exact:
            yield vertices, path, f


def line_instance(s, observed, exact, delta, vertices, path):
    """Realize two observation sets, contracting every observed path edge."""
    m = 2 + sum(delta)
    ceiling = 4 * m
    d = line(s, vertices, [m] * len(path), ceiling)
    e = line(s, vertices, [m - delta[i] if i in observed else m for i in path], ceiling)
    assert s.metric(d) and s.metric(e)
    # This cap on missing pairs exceeds all transfer caps used here.
    # It also exceeds any simple observed path when that path exists.
    missing = 6 * ceiling

    def readings(metric):
        lo, hi = [0] * 6, [missing] * 6
        for k in observed:
            x, y = s.pairs[k]
            if k in path or x not in vertices or y not in vertices:
                lo[k] = hi[k] = metric[k]
            else:
                assert k not in exact
                hi[k] = ceiling
        assert below(lo, metric) and below(metric, hi)
        return lo, hi

    old, new = readings(d), readings(e)
    for k in observed:
        for axis in (0, 1):
            assert abs(old[axis][k] - new[axis][k]) <= delta[k]
    return d, old, new, missing


def price(indices, weights):
    return sum(weights[i] for i in indices)


def passes(tests, b):
    return all(cost <= price(pay, b) for cost, pay in tests)


def patterns():
    s = Space(4)
    budgets = tuple(product((0, 2), repeat=6)) + tuple(product((1, 3), repeat=6))
    comparisons = witnesses = multi = 0
    for pattern in product((0, 1, 2), repeat=6):
        observed = {i for i, v in enumerate(pattern) if v}
        exact = {i for i, v in enumerate(pattern) if v == 2}
        tags = tag_tests(s, observed, exact)
        paths = list(allowed_paths(s, exact))
        for delta in ((1,) * 6, (0, 1, 2, 1, 3, 2)):
            by_cycle = [(price(o, delta), t) for o, t in tags]
            # Independent path test. Put every observed path edge in O.
            # The missing ones and the closing pair pay their budgets.
            by_path = []
            k = 0
            for _, path, f in paths:
                bill = price((i for i in path if i in observed), delta)
                pay = tuple(i for i in path if i not in observed)
                by_path.append((bill, pay + (f,)))
                if not pay:
                    k = max(k, bill)
            assert k == max((Fraction(cost, len(t)) for cost, t in by_cycle),
                            default=0)
            if delta == (1,) * 6 and len(observed) == 6:
                if not exact:
                    assert k == 3
                if exact == observed:
                    assert k == 1

            for b in budgets:
                ok = passes(by_cycle, b)
                assert ok == passes(by_path, b)
                comparisons += 1
                if not ok and passes(((c, t) for c, t in by_cycle if len(t) == 1), b):
                    multi += 1

            # Test actual interval intersections, without using either cycle test.
            cases = [(k,) * 6, (max(0, k - 1),) * 6, (1, 3, 2, 0, 2, 1),
                     tuple(delta[i] if i in observed else 0 for i in range(6))]
            accepted = [True] * len(cases)
            for vertices, path, f in paths:
                d, old, new, missing = line_instance(s, observed, exact, delta, vertices, path)
                for j, b in enumerate(cases):
                    assert max(d) + max(b) < missing
                    q = s.transfer(d, *new, b)
                    if q is None:
                        accepted[j] = False
                    else:
                        assert s.metric(q) and below(new[0], q) and below(q, new[1])
                        assert all(abs(x - y) <= t for x, y, t in zip(d, q, b))
                if set(path) <= observed and price(path, delta) == k:
                    before, after = s.close(old[1]), s.close(new[1])
                    assert before[f] == d[f] and after[f] == d[f] - k
                    if max(before) < missing:
                        # Connected observations. No artificial cap is active.
                        assert max(after) < missing and norm(before, after) == k
                witnesses += 1
            assert accepted == [passes(by_cycle, b) for b in cases]
    assert multi > 0
    print(f"Checked 729 observation patterns, {comparisons} budget tests and "
          f"{witnesses} pairs of line instances.")
    print(f"{multi} failures needed at least two transfer edges on a cycle.")


def obstructions():
    s = Space(4)
    scale = Fraction(3, 2)
    for k in (3, 4, 8, 16, 32, 64):
        gap = Fraction(1, 2**k)
        d = line(s, (0, 1, 2, 3), (gap, 1, gap), 10)

        def box(outer, inner):
            lo, hi = [gap] * 6, [10] * 6
            lo[2] = hi[2] = outer
            lo[3] = hi[3] = inner
            return tuple(lo), tuple(hi)

        old = box(1 + 2 * gap, 1)
        new = box((1 + 2 * gap) * scale, 1 / scale)
        assert s.envelopes(*old) == old and s.envelopes(*new) == new
        assert below(old[0], d) and below(d, old[1])
        for a, b in zip(old, new):
            assert all(x <= scale * y and y <= scale * x for x, y in zip(a, b))
        needed = (new[0][2] - new[0][3]) / (2 * gap)
        assert needed > scale

        def possible(t):
            lo = join(new[0], tuple(x / t for x in d))
            hi = meet(new[1], tuple(x * t for x in d))
            return below(lo, s.close(hi))

        assert not possible(scale) and possible(needed)
    print(f"Relative changes of at most {scale} in endpoints required a factor {needed}.")

    # Truncate the two sequences of leaves. Scale everything by 2**m.
    for m in range(1, 13):
        s = Space(2 + 2 * m)
        unit = 2**m
        c = [unit, unit] + [2**i for i in reversed(range(m)) for _ in range(2)]
        arm = [0, 0] + c[2:]
        d = s.table(lambda i, j: c[i] + c[j])
        u = s.table(lambda i, j: arm[i] + arm[j] + unit * ((i - j) % 2))
        v = join(u, d)
        assert s.metric(u) and s.metric(d) and s.metric(v)
        assert all(x - y <= z for x, y, z in zip(v, u, d))
        for k in (1, 5):
            b = tuple(k * z for z in d)
            q = s.shortcut(d, u, b)
            assert q == s.transfer(d, [0] * len(u), u, b)
            assert s.metric(q) and q[0] == min(unit, 2 * (2 + k))
    print("Checked the separation example with 1 through 12 pairs of leaves.")


def correspondences():
    def relations(n, m):
        pairs = tuple(product(range(n), range(m)))
        for size in range(max(n, m), n * m + 1):
            for relation in combinations(pairs, size):
                xs, ys = zip(*relation)
                if len(set(xs)) == n and len(set(ys)) == m:
                    yield xs, ys

    def pulled(s, labels, d):
        return tuple(0 if i == j else d[s.index[i, j]] for i, j in combinations(labels, 2))

    def family(s, lo, hi):
        return [d for d in product(range(1, 4), repeat=len(s.pairs))
                if s.metric(d) and below(lo, d) and below(d, hi)]

    count = 0
    x = Space(3)
    source = family(x, (3, 1, 1), (3, 3, 3))
    for y, lo, hi in ((Space(3), (1, 1, 2), (2, 3, 2)), (Space(2), (1,), (2,))):
        target = family(y, lo, hi)
        for xs, ys in relations(len(x.labels), len(y.labels)):
            a = [pulled(x, xs, d) for d in source]
            b = [pulled(y, ys, q) for q in target]
            endpoint = max(norm(least(a), least(b)), norm(greatest(a), greatest(b)))
            errors = [[norm(d, q) for q in b] for d in a]
            direct = max(max(map(min, errors)), max(map(min, zip(*errors))))
            assert direct == endpoint
            count += 1

    # The paper's three-label example has zero lower endpoints.
    a = x.envelopes((1, 0, 0), (1, 1, 1))
    b = x.envelopes((1, Fraction(1, 2), 0), (1, 1, 1))
    costs = []
    for xs, ys in relations(3, 3):
        error = max(norm(pulled(x, xs, d), pulled(x, ys, q)) for d, q in zip(a, b))
        if len(xs) > 3:
            assert error >= 1
        costs.append(error)
    assert Fraction(min(costs), 2) == Fraction(1, 4)
    # On a tenths grid, allowing a different permutation for each member
    # gives identical sets of unordered triples of lengths.
    shapes = set()
    restricted = set()
    for i, j in product(range(1, 11), repeat=2):
        if x.metric((10, i, j)):
            shapes.add(tuple(sorted((10, i, j))))
            if i >= 5:
                restricted.add(tuple(sorted((10, i, j))))
    assert restricted == shapes
    print(f"Checked {count} correspondences and a common-correspondence distance of 1/4.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    small_boxes()
    center_extremes()
    weighted()
    patterns()
    obstructions()
    correspondences()
