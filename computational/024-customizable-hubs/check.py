"""Independent exact-arithmetic checks of the weighted barrier construction."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

counts = Counter()


def members(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s ^= bit


def subsets(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s
    yield 0


class Graph:
    def __init__(self, n, edges):
        self.V = (1 << n) - 1
        self.adj = [0] * n
        self.regions = {}
        for i, j in edges:
            self.adj[i] |= 1 << j
            self.adj[j] |= 1 << i
        # Enumerate simple paths, including trivial ones, independently of flood fill.
        self.paths = [[[] for _ in range(n)] for _ in range(n)]
        for x in range(n):
            todo = [(x, 1 << x)]
            while todo:
                y, path = todo.pop()
                self.paths[x][y].append(path)
                for z in members(self.adj[y] & ~path):
                    todo.append((z, path | (1 << z)))

    def regions_in(self, s):
        if s not in self.regions:
            cells = [0] * len(self.adj)
            parts = []
            left = s
            while left:
                seen = todo = left & -left
                while todo:
                    bit = todo & -todo
                    new = self.adj[bit.bit_length() - 1] & left & ~seen
                    todo = (todo ^ bit) | new
                    seen |= new
                parts.append(seen)
                for x in members(seen):
                    cells[x] = seen
                left ^= seen
            self.regions[s] = parts, cells
        return self.regions[s]

    def covers(self, labels, w):
        active = [x for x, weight in enumerate(w) if weight]
        return all(path & labels[x] & labels[y] for x in active for y in active
                   for path in self.paths[x][y])

    def canonical(self, order):
        earlier = [0] * len(order)
        seen = 0
        for x in order:
            earlier[x] = seen
            seen |= 1 << x
        assert seen == self.V
        return tuple(sum(1 << y for y in order
                         if any(not (p & earlier[y]) for p in self.paths[x][y]))
                     for x in range(len(order)))


@cache
def scales(m, offset):
    return Counter(m * 99**j // 100**j for j in range(offset, 317 + offset))


def check(g, labels, w, c, residuals=None, expected_price=None):
    assert g.covers(labels, w)
    counts["cases"] += 1
    tiny = residuals is None

    @cache
    def weight(s):
        return sum(w[x] for x in members(s))

    @cache
    def price(s):
        return sum(c[x] for x in members(s))

    @cache
    def mass(s):
        cells = g.regions_in(s)[1]
        return sum(w[x] * price(labels[x] & cells[x]) for x in members(s))

    @cache
    def peak(s):
        return max(map(weight, g.regions_in(s)[0]), default=0)

    @cache
    def tests(s):
        parts = g.regions_in(s)[0]
        if tiny:
            # Use the literal closure criterion on all candidate test sets.
            return {t for t in subsets(s) if any(
                not t & ~row and all(not t & u or not (row & u & ~t) for u in parts)
                for row in labels)}
        # For a fixed row both charge and loss add over separate components.
        return {row & u for row in labels for u in parts} | {0}

    @cache
    def stable(s, m):
        return all(mass(s) - mass(s & ~t) <= m * price(t) for t in tests(s))

    @cache
    def budget(s, m, offset=0):
        candidates = [(peak(t), mass(t)) for t in subsets(s) if stable(t, weight(s))]
        potential = sum(times * max(a for p, a in candidates if p <= threshold)
                        for threshold, times in scales(m, offset).items())
        return mass(s) + 64 * potential

    def barriers(s, m, vertices):
        # Candidate generation sees the ambient graph and labels only.
        blocked = {}
        for z in vertices:
            cells = g.regions_in(s & ~labels[z])[1]
            for y in vertices:
                blocked[y, z] = s & labels[y] & ~cells[y]
        cuts = {}
        for y in vertices:
            for z in vertices:
                b = blocked[y, z] | blocked[z, y]
                assert not (s & labels[y] & labels[z] & ~b)
                for v in members(s & labels[y]):
                    reachable = any(not (p & (~s | labels[z])) for p in g.paths[y][v])
                    assert reachable == (not (blocked[y, z] & (1 << v)))
                cuts[y, z] = b
        balanced = {b for b in cuts.values() if 100 * peak(s & ~b) <= 99 * m}
        assert balanced and 0 not in balanced
        counts["pairs"] += len(cuts)
        return cuts, min(balanced, key=lambda b: (price(b), b))

    def inspect(s, m, vertices, cuts, chosen, t):
        assert not (t & ~s)
        counts["residuals"] += 1
        cells = g.regions_in(t)[1]
        first = {x: s & labels[x] & ~cells[x] for x in vertices}
        loss = mass(s) - mass(t)
        assert loss == sum(w[x] * price(first[x]) for x in vertices)
        ok = stable(t, m)
        second = {}
        for z in vertices:
            test = first[z] & t
            if tiny:
                assert test in tests(t)
            else:
                assert all(not test & u or test & u == labels[z] & u
                           for u in g.regions_in(t)[0])
            after = g.regions_in(t & ~test)[1]
            for y in vertices:
                second[y, z] = labels[y] & cells[y] & ~after[y]
            diff = sum(w[y] * price(second[y, z]) for y in vertices)
            assert diff == mass(t) - mass(t & ~test)
            if ok:
                assert diff <= m * price(test) <= m * price(first[z])
        fee = conflict = bad = 0
        witness = False
        for (y, z), b in cuts.items():
            cut = first[y] | first[z] | second[y, z] | second[z, y]
            pair_weight = w[y] * w[z]
            fee += pair_weight * price(cut)
            shared = cells[y] & cells[z]
            if shared:
                conflict += pair_weight
            else:
                assert not (b & ~cut)
            if shared or m * price(cut) > 64 * loss:
                bad += pair_weight
            elif pair_weight and 100 * peak(s & ~b) <= 99 * m:
                witness = True
        assert conflict == sum(weight(u)**2 for u in g.regions_in(t)[0])
        if ok:
            assert fee <= 4 * m * loss
        if 24 * peak(t) <= m:
            assert 24 * conflict <= m * m
            if ok:
                counts["light_stable"] += 1
                assert 48 * bad <= 5 * m * m
                assert witness and m * price(chosen) <= 64 * loss
        return loss, ok, bad

    @cache
    def plan(s):
        m = weight(s)
        vertices = tuple(members(s))
        parts = g.regions_in(s)[0]
        if not m:
            return vertices, 0
        if len(parts) > 1:
            if tiny:
                assert sum(budget(u, weight(u)) for u in parts) <= budget(s, m)
            return combine(parts)
        cuts, chosen = barriers(s, m, vertices)
        rows = [row & s for row in labels]
        paid = [t for t in rows if mass(s) - mass(s & ~t) > m * price(t)]
        assert bool(paid) != stable(s, m)
        deletion = paid[0] if paid else chosen
        assert deletion
        counts["paid" if paid else "balanced"] += 1
        rest = s & ~deletion
        charge = m * price(deletion)
        if tiny:
            for t in subsets(s):
                inspect(s, m, vertices, cuts, chosen, t)
            child = budget(rest, m, int(not paid))
            assert sum(budget(u, weight(u)) for u in g.regions_in(rest)[0]) <= child
            assert charge + child <= budget(s, m) <= 20289 * mass(s)
        elif s == g.V:
            if expected_price is not None:
                assert price(chosen) == expected_price
            for t, d, ok, bad in residuals:
                result = inspect(s, m, vertices, cuts, chosen, t)
                assert result[:2] == (d, ok)
                if bad is not None:
                    assert result[2] == bad
        order, cost = combine(g.regions_in(rest)[0])
        return tuple(members(deletion)) + order, charge + cost

    def combine(parts):
        results = [plan(u) for u in parts]
        return tuple(x for order, _ in results for x in order), sum(a for _, a in results)

    if tiny:
        for s in subsets(g.V):
            plan(s)
    order, charge = plan(g.V)
    assert len(order) == len(w)
    hubs = g.canonical(order)
    assert g.covers(hubs, [1] * len(w))
    actual = sum(wx * price(row) for wx, row in zip(w, hubs))
    assert actual <= charge <= 20289 * mass(g.V)


def tiny_cases():
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            g = Graph(n, [edges[i] for i in members(mask)])
            counts["tiny_graphs"] += 1
            if n < 4:
                for labels in product(range(1 << n), repeat=n):
                    for w in ((1,) * n, (0, 1, 23)[:n]):
                        if g.covers(labels, w):
                            check(g, labels, w, (1, 31, 2)[:n])
            else:
                rows = dict.fromkeys(g.canonical(order) for order in permutations(range(4)))
                for labels in rows:
                    check(g, labels, (1, 0, 23, 1), (1, 17, 2, 5))


def large_cases():
    # Each residual specifies its vertices, loss, stability and optional bad-pair weight.
    for k in (24, 64, 65):
        g = Graph(k + 1, [(0, i) for i in range(1, k + 1)])
        leaves = g.V ^ 1
        labels = [1 | (1 << i) for i in range(k + 1)]
        w = [0] + [1] * k
        c = [1] + [10**6] * k
        check(g, labels, w, c, [(leaves, k, True, k),
                                (leaves ^ 2, k + 10**6, True, None),
                                (0, k * (10**6 + 1), True, 0)], 1)
        c[0] = 0
        c[1] = 1
        check(g, labels, w, c, [(leaves, 0, True, k), (leaves ^ 2, 1, True, None)], 0)
        # An extra entry in row 2 gives fee 1 for every distinct pair touching row 2.
        labels[2] |= 2
        bad = k if k <= 64 else k + 2 * (k - 1)
        check(g, labels, w, c, [(leaves, 1, True, bad), (leaves ^ 2, 2, True, None)], 0)
        if k == 24:
            labels[2] ^= 2
            c = [1, 17] + [2] * 23
            for heavy in (99, 100):
                w = [0, heavy, 1] + [0] * 22
                check(g, labels, w, c, [(leaves ^ 2, 18 * heavy + 1, True, None),
                                        (0, 18 * heavy + 3, True, None)],
                      1 if heavy == 99 else 18)

    # The middle of each arm separates the endpoints. One endpoint stores the other.
    edges = []
    labels = [1]
    for x in range(1, 73, 3):
        edges.extend([(0, x), (x, x + 1), (x + 1, x + 2)])
        mid = 1 | (1 << (x + 1))
        labels.extend([mid | (1 << x), mid, mid | (1 << (x + 2))])
    labels[1] |= 1 << 3
    labels[4] |= 1 << 2
    g = Graph(73, edges)
    for end_price in (68, 69, 70):
        c = [1] * 73
        c[3] = end_price
        check(g, labels, [0] + [1] * 72, c, [(g.V ^ 1, 73, end_price <= 69, None)], 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O so checks stay enabled")
    assert 24 * 99**316 > 100**316 and 24 * 99**317 <= 100**317
    tiny_cases()
    assert counts["cases"] == 1999
    large_cases()
    expected = Counter(tiny_graphs=75, cases=2013, pairs=103479, residuals=59840,
                       light_stable=26231, paid=728, balanced=12828)
    assert counts == expected, counts
    print("OK", *(f"{name}={counts[name]}" for name in expected))
