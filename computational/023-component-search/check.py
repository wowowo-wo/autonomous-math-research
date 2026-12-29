"""Finite checks for component search and weighted treedepth."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    neighbors = [0] * n
    for x, y in edges:
        neighbors[x] |= 1 << y
        neighbors[y] |= 1 << x

    @cache
    def parts(mask):
        blocks = []
        while mask:
            wave = mask & -mask
            block = 0
            while wave:
                block |= wave
                adjacent = 0
                for x in vertices(wave):
                    adjacent |= neighbors[x]
                wave = adjacent & mask & ~block
            blocks.append(block)
            mask &= ~block
        return tuple(blocks)

    return neighbors, parts


def price_sum(prices):
    @cache
    def cost(mask):
        return sum(prices[x] for x in vertices(mask))
    return cost


def simulate(neighbors, order):
    """Follow the answers separately for each target, including its last query."""
    adjacent = [tuple(vertices(mask)) for mask in neighbors]

    def query(x):
        allowed = set(order)
        visited = 0
        while True:
            region = {x}
            stack = [x]
            while stack:
                for y in adjacent[stack.pop()]:
                    if y in allowed and y not in region:
                        region.add(y)
                        stack.append(y)
            v = next(v for v in order if v in region)
            visited |= 1 << v
            if v == x:
                return visited
            allowed = region - {v}
    return tuple(query(x) for x in range(len(neighbors)))


def by_rank(parts, order, mask):
    """For each v, find all x joined to v after higher vertices are removed."""
    rows = [0] * len(order)
    for v in order:
        bit = 1 << v
        if mask & bit:
            block = next(u for u in parts(mask) if u & bit)
            for x in vertices(block):
                rows[x] |= bit
            mask ^= bit
    return tuple(rows)


def treedepth(parts, prices):
    @cache
    def depth(mask):
        if not mask:
            return 0
        if len(parts(mask)) > 1:
            return max(map(depth, parts(mask)))
        return min(prices[x] + depth(mask ^ (1 << x)) for x in vertices(mask))
    return depth((1 << len(prices)) - 1)


def vertex_cut(neighbors, prices, region, start, end):
    """Split vertices, charging capacity even at the ends of a path."""
    n = len(prices)
    source, sink = 2 * n, 2 * n + 1
    residual = [dict() for _ in range(2 * n + 2)]
    infinity = sum(prices[x] for x in vertices(region)) + 1

    def arc(x, y, capacity):
        residual[x][y] = capacity
        residual[y][x] = 0

    for x in vertices(region):
        arc(x, x + n, prices[x])
        for y in vertices(neighbors[x] & region):
            arc(x + n, y, infinity)
    for x in vertices(start):
        arc(source, x, infinity)
    for y in vertices(end):
        arc(y + n, sink, infinity)

    while True:
        parent = {source: None}
        queue = [source]
        for x in queue:
            for y, capacity in residual[x].items():
                if capacity and y not in parent:
                    parent[y] = x
                    queue.append(y)
        if sink not in parent:
            cut = sum(1 << x for x in vertices(region)
                      if x in parent and x + n not in parent)
            loads = {y: residual[sink][y + n] for y in vertices(end)}
            return cut, loads
        path = []
        y = sink
        while y != source:
            path.append((parent[y], y))
            y = parent[y]
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount


class NoCritical(Exception):
    """A tested cut ends the current call."""


def derandomize(neighbors, parts, prices, support, stats):
    """Construct an order. Integer masses stand for probabilities times total."""
    total = sum(m for m, _ in support)
    cost = price_sum(prices)
    output = []

    def solve(base):
        rows = [(m, order, by_rank(parts, order, base)) for m, order in support]

        @cache
        def loss(x, u):
            # The reference component stays fixed through all doublings.
            return sum(m * cost(row[x] & ~u) for m, _, row in rows)

        @cache
        def threshold(u):
            return 8 * min(loss(x, u) for x in vertices(u))

        def step(w, q):
            # Exhaust the connected subsets of each region of order at most five.
            if w.bit_count() <= 5:
                critical = []
                u = w
                while u:
                    if len(parts(u)) == 1 and threshold(u) < q * total:
                        assert all(u & other for other in critical)
                        critical.append(u)
                    u = (u - 1) & w

            @cache
            def test(cut):
                assert not cut & ~w and cost(cut) <= 13 * q
                answers = [u for u in parts(w & ~cut) if threshold(u) < q * total]
                if not answers:
                    raise NoCritical(cut)
                assert len(answers) == 1
                return answers[0]

            samples = []
            for m, order, row in rows:
                cut = 0
                block = test(cut)
                while True:
                    bit = 1 << next(v for v in order if block & (1 << v))
                    prefix = cut | bit
                    if cost(prefix) >= q:
                        # Only a portion of the last price may be needed.
                        assert cost(cut) < q
                        assert all(row[x] & prefix == prefix for x in vertices(block))
                        samples.append((m, cut, block))
                        break
                    cut = prefix
                    smaller = test(cut)
                    assert not smaller & ~block
                    block = smaller

            retained = {x: sum(m for m, _, f in samples if f & (1 << x))
                        for x in vertices(w)}
            removed = processed = 0
            for x, mass in retained.items():
                bit = 1 << x
                if 4 * mass >= 3 * total:
                    continue
                processed |= bit
                if not test(removed) & bit:
                    continue
                removed |= next(c for _, c, f in samples if not f & bit)
                before = test(removed)
                assert not before & processed
                if cost(removed) > 12 * q:
                    cut, loads = vertex_cut(neighbors, prices, w, removed, processed)
                    assert cost(cut) == sum(loads.values())
                    assert all(not (u & removed and u & processed)
                               for u in parts(w & ~cut))
                    stats["flows", cost(cut)] += 1
                    if cost(cut) <= 12 * q:
                        removed = cut
                    else:
                        # The terminal flow amounts give lower bounds for
                        # cut costs on subsets of the processed vertices.
                        weighted = 0
                        for m, c, f in samples:
                            outside = sum(v for y, v in loads.items() if not f & (1 << y))
                            assert outside <= cost(c) + cost(removed & ~f)
                            weighted += m * outside
                        assert weighted > 3 * q * total
                        c, f = next((c, f) for _, c, f in samples
                                    if cost(removed & ~f) > 2 * q)
                        removed = c | (removed & f)
                        assert not test(removed) & ~before
                assert cost(removed) <= 12 * q and not test(removed) & processed
            keep = test(removed)
            assert all(4 * retained[x] >= 3 * total for x in vertices(keep))
            return removed, keep

        w = base
        spent = 0
        q = min(prices[x] for x in vertices(base))
        while w:
            assert spent < 12 * q
            assert all(8 * loss(x, 0) >= 3 * q * total for x in vertices(w))
            try:
                cut, keep = step(w, q)
                stats["doublings"] += 1
            except NoCritical as stop:
                cut, keep = stop.args[0], 0
            output.extend(vertices(cut))
            spent += cost(cut)
            assert spent <= 25 * q
            for child in parts(w & ~cut):
                if child == keep:
                    continue
                assert child != base
                assert threshold(child) >= q * total
                stats["children"] += 1
                for _, order, row in rows:
                    local = by_rank(parts, order, child)
                    for x in vertices(child):
                        assert not local[x] & ~(row[x] & child)
                solve(child)
            w = keep
            q *= 2

    full = (1 << len(prices)) - 1
    for component in parts(full):
        solve(component)
    order = tuple(output)
    assert sorted(order) == list(range(len(prices)))
    actual = simulate(neighbors, order)
    expected = [(m, by_rank(parts, p, full)) for m, p in support]
    ratios = tuple(
        Fraction(total * cost(actual[x]), sum(m * cost(r[x]) for m, r in expected))
        for x in vertices(full)
    )
    assert max(ratios) <= 200
    return ratios


def check_small():
    edges = tuple(combinations(range(5), 2))
    orders = tuple(permutations(range(5)))
    cycles = [orders[0][i:] + orders[0][:i] for i in range(5)]
    support = list(zip((1, 2, 3, 5, 9), cycles, strict=True))
    stats = Counter()
    worst = 0
    for e in range(1 << len(edges)):
        neighbors, parts = graph(5, [edges[i] for i in vertices(e)])
        table = []
        for order in orders:
            direct = simulate(neighbors, order)
            assert direct == by_rank(parts, order, 31)
            table.append(direct)
            stats["searches"] += 5
        for prices in [(1, 1, 1, 1, 1), (1, 2, 3, 5, 8), (1, 7, 31, 127, 1021)]:
            cost = price_sum(prices)
            optimum = min(max(map(cost, row)) for row in table)
            assert optimum == treedepth(parts, prices)
            ratios = derandomize(neighbors, parts, prices, support, stats)
            worst = max(worst, max(ratios))
            stats["cases"] += 1
    assert stats["searches"] == 614400 and stats["cases"] == 3072
    assert (stats["doublings"], stats["children"]) == (22540, 9714)
    assert worst == Fraction(15, 8)
    print(f'{stats["searches"]} target searches on 1024 graphs')
    print(f'{stats["cases"]} treedepth comparisons and derandomizations')
    print(f'{stats["doublings"]} doublings, {stats["children"]} recursive calls')
    print(f'Largest observed ratio on five vertices = {worst}')


def check_cuts():
    """Compare the directed minimum cut with the neighborhood formula."""
    edges = tuple(combinations(range(4), 2))
    prices = (1, 2, 5, 11)
    cost = price_sum(prices)
    count = 0
    sets = range(16)
    for e in range(1 << len(edges)):
        neighbors, parts = graph(4, [edges[i] for i in vertices(e)])
        for start in sets:
            boundary = []
            for z in sets:
                closed = z
                for x in vertices(z):
                    closed |= neighbors[x]
                boundary.append(cost((start | closed) & ~z))
            kappa = [min(boundary[z] for z in sets if not z & end) for end in sets]
            for end in sets:
                cut, loads = vertex_cut(neighbors, prices, 15, start, end)
                assert cost(cut) == sum(loads.values()) == kappa[end]
                assert all(not (u & start and u & end) for u in parts(15 & ~cut))
                for other in sets:
                    bound = kappa[end | other] + kappa[end & other]
                    assert kappa[end] + kappa[other] >= bound
                    load = sum(v for y, v in loads.items() if other & (1 << y))
                    assert load <= kappa[other]
                count += 1
    assert count == 16384
    print(f'{count} minimum cuts, {count * len(sets)} submodularity comparisons')


def check_weights():
    """Use an exact weighted sum oracle on four vertices."""
    edges = tuple(combinations(range(4), 2))
    orders = tuple(permutations(range(4)))
    stats = Counter()
    calls = changes = 0
    for e in range(1 << len(edges)):
        neighbors, parts = graph(4, [edges[i] for i in vertices(e)])
        rows = [simulate(neighbors, p) for p in orders]
        for prices in [(1, 1, 1, 1), (1, 2, 5, 11)]:
            cost = price_sum(prices)
            vectors = [tuple(map(cost, row)) for row in rows]
            depth = treedepth(parts, prices)
            width = sum(prices)
            weights = [1] * 4
            support = []
            sums = [0] * 4
            for j in range(1, 17):
                scores = [sum(w * a for w, a in zip(weights, vector, strict=True))
                          for vector in vectors]
                i = scores.index(min(scores))
                support.append((1, orders[i]))
                calls += 1
                assert scores[i] <= depth * sum(weights)
                # The common denominator after this update is width ** j.
                for x, a in enumerate(vectors[i]):
                    sums[x] += a
                    weights[x] *= width + a
                assert sum(weights) <= 4 * (width + depth) ** j
            assert max(sums) <= 16 * 4 * depth
            changes += len(set(support)) > 1
            derandomize(neighbors, parts, prices, support, stats)
    assert calls == 2048 and changes == 122
    print(f'{calls} exact oracle calls, {changes} of 128 runs use multiple orders')


def check_flows():
    # Thirteen arms x--h--g, with g joined to t. In the two orders
    # beginning with a leaf at t, the prefix first includes g at scale 16.
    g, t = 26, 27
    edges = [(g, t), (t, 28), (t, 29)]
    support = []
    for x in range(13):
        h = x + 13
        edges.extend([(x, h), (h, g)])
        support.append((2, (h, t)))
    support.extend([(128, (28, g, t)), (127, (29, g, t)), (743, (t,))])
    support = [(m, p + tuple(x for x in range(30) if x not in p)) for m, p in support]
    neighbors, parts = graph(30, edges)
    prices = [1] * 13 + [15] * 13 + [1, 16, 8, 8]
    stats = Counter()
    ratios = derandomize(neighbors, parts, prices, support, stats)
    assert stats == {"doublings": 32, "children": 27, ("flows", 13): 1, ("flows", 193): 1}
    assert ratios[t] == Fraction(25 * 1024, 16 * 1024 + 255 * 9 + 26 * 15)
    print(f'30 vertices, flow values 13 and 193, ratio at t = {ratios[t]}')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check_small()
    check_cuts()
    check_weights()
    check_flows()
