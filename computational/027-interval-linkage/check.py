"""Construct interval graphs and verify every restricted merger time."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import floor


def edge(x, y):
    return (x, y) if x < y else (y, x)


def pairs(d):
    return combinations(range(len(d)), 2)


def metric(d):
    return all(d[x][x] == 0 for x in range(len(d))) and all(
        d[x][y] == d[y][x] > 0 and all(d[x][y] <= row[x] + row[y] for row in d)
        for x, y in pairs(d)
    )


def bypass(d, x, y, limit):
    """Is there a path on [x,y] avoiding the edge xy at this threshold?"""
    stack = [x]
    seen = {x}
    while stack:
        u = stack.pop()
        for v in range(x, y + 1):
            if v in seen or (u == x and v == y) or d[u][v] > limit:
                continue
            if v == y:
                return True
            seen.add(v)
            stack.append(v)
    return False


def levels(d, q):
    """Largest integer threshold at each distance's first grid level."""
    assert 1 < q <= 2
    lengths = sorted({d[x][y] for x, y in pairs(d)})
    t = Fraction(lengths[0])
    rounded = {}
    for r in lengths:
        while t < r:
            t *= q
        assert r <= t < q * r
        rounded[r] = floor(t)
    return rounded


def small_graph(d, q):
    """Keep a pair if it is a bridge on its span at its first grid level."""
    rounded = levels(d, q)
    return {(x, y) for x, y in pairs(d) if not bypass(d, x, y, rounded[d[x][y]])}


def predecessors(d, side):
    """The order starts at the cut and runs outward."""
    return {x: min(side[:i], key=d[x].__getitem__) for i, x in enumerate(side) if i}


def compress(d, side, pred, limit):
    """Contract root classes at the first prefix containing each short edge."""
    root = {}
    for x in side:
        if x in pred and d[x][pred[x]] <= limit:
            root[x] = root[pred[x]]
        else:
            root[x] = x
    classes = root.copy()
    active, kept = set(), set()
    for i, x in enumerate(side):
        for y in side[:i]:
            if d[x][y] > limit or root[x] == root[y]:
                continue
            active.update((root[x], root[y]))
            a, b = classes[x], classes[y]
            if a != b:
                kept.add(edge(x, y))
                for v in side:
                    if classes[v] == b:
                        classes[v] = a
    assert len(kept) <= len(active)
    return kept, active


def bridges(d, left, right, radius, previous, limit):
    reps, used, kept = [], set(), set()
    for a in left:
        if any(d[a][v] <= radius for v in reps):
            continue
        reps.append(a)
        for b in right:
            if d[a][b] <= limit:
                if d[a][b] > previous:
                    kept.add((a, b))
                    used.add(a)
                break
    return kept, used


def packing(d, points, radius):
    """An independent exact check of the packing number on a small set."""
    close = [sum(1 << j for j, y in enumerate(points) if d[x][y] <= radius) for x in points]

    @cache
    def solve(mask):
        if not mask:
            return 0
        i = mask.bit_length() - 1
        take = 1 + solve(mask & ~close[i])
        skip = mask ^ (1 << i)
        if not skip & close[i]:
            return take
        return max(take, solve(skip))

    return solve((1 << len(points)) - 1)


def large_graph(d, delta):
    """Build the graph at stretch 2+delta by balanced cuts."""
    assert 0 < delta <= 1
    z = Fraction(delta) / 8
    p = 1 + z
    window = 0
    while p ** window < 60 / z:
        window += 1

    def recurse(points):
        if len(points) < 2:
            return set()
        mid = len(points) // 2
        left, right = points[:mid][::-1], points[mid:]
        sides = [(side, predecessors(d, side)) for side in (left, right)]
        kept = {edge(x, y) for _, pred in sides for x, y in pred.items()}
        cross = [d[x][y] for x in left for y in right]
        r, top = min(cross) / p, max(cross)
        total_loss = 0
        while r < top:
            t = r * p
            limit = floor((2 + 2 * z) * t)
            loss = packing(d, points, floor(z * t / 3)) - packing(d, points, floor(20 * t))
            total_loss += loss
            groups = [compress(d, side, pred, limit) for side, pred in sides]
            groups.append(bridges(d, left, right, floor(z * t), floor(r), floor(p * t)))
            for edges, charged in groups:
                assert all(d[x][y] > z * t for x, y in combinations(charged, 2))
                assert all(any(z * t < d[x][y] <= 8 * t for y in points) for x in charged)
                assert len(edges) <= len(charged) <= 2 * loss
                kept.update(edges)
            r = t
        assert total_loss <= window * len(points)
        assert len(kept) <= len(points) + 6 * total_loss
        return kept | recurse(points[:mid]) | recurse(right)

    n = len(d)
    result = recurse(tuple(range(n)))
    assert len(result) <= (1 + 6 * window) * n * (n - 1).bit_length()
    return result


def linkage(d, edges, lo, hi):
    """Minimax Floyd–Warshall on the induced graph, with both ends included."""
    vertices = range(lo, hi + 1)
    infinity = 1 + max(map(max, d))
    h = [[d[x][y] if x == y or edge(x, y) in edges else infinity
          for y in vertices] for x in vertices]
    for k, via in enumerate(h):
        for row in h:
            for j, cost in enumerate(via):
                row[j] = min(row[j], max(row[k], cost))
    return h


def check_all(d, graphs):
    """Compute both linkage tables afresh on every interval containing a pair."""
    full = set(pairs(d))
    largest = max(map(max, d))
    rounded = {q: levels(d, q) for q, _ in graphs if q <= 2}
    count = 0
    for lo, hi in pairs(d):
        truth = linkage(d, full, lo, hi)
        for q, edges in graphs:
            got = linkage(d, edges, lo, hi)
            for x, y in pairs(truth):
                assert got[x][y] <= largest  # A disconnected pair has the sentinel value.
                assert truth[x][y] <= got[x][y] <= q * truth[x][y]
                if q <= 2:
                    assert got[x][y] <= rounded[q][truth[x][y]]
                count += 1
    return count


def word_example():
    """Two stages and eight bit positions in the integer displacement metric."""
    # Stage coefficients with cost below the cap have magnitude at most 256.
    cap_units = 4 ** 4
    radix = 2 * cap_units + 1
    base = 3 ** 9
    cap = cap_units * base
    shifts = [radix ** s for s in range(8)]
    prices = [base + 3 ** (8 - s) for s in range(8)]

    def word(i, j):
        letters, bits = [], [0] * 8
        for start, key in ((0, i), (3, j)):
            if key == start:
                letters.append((key, 0))
            else:
                s = key - start - 1
                assert not bits[s]
                bits[s] = 1
                letters.append((key, shifts[s]))
        return tuple(letters), tuple(bits)

    def distance(x, y):
        change = [0] * 8
        largest = 0
        for level, ((a, u), (b, v)) in enumerate(zip(x[0], y[0])):
            value = v - u
            coeffs = []
            for _ in shifts:
                digit = (value + cap_units) % radix - cap_units
                coeffs.append(digit)
                value = (value - digit) // radix
            if value or sum(coeffs) != (b >= 4) - (a >= 4):
                return cap
            if sum((s + 1) * c for s, c in enumerate(coeffs)) != b - a:
                return cap
            bill = 4 ** level * sum(abs(c) * w for c, w in zip(coeffs, prices))
            largest = max(largest, bill)
            for s, c in enumerate(coeffs):
                change[s] += c
        if any(b - a != c for a, b, c in zip(x[1], y[1], change)):
            return cap
        return min(cap, largest)

    # The choice (4,7) would set bit 3 twice.
    states = [(i, j) for i in (0, 4, 5, 6, 7) for j in (3, 4, 5, 6, 7) if (i, j) != (4, 7)]
    words = [word(i, j) for i, j in states]
    words.append((words[0][0], (0,) * 7 + (1,)))
    words.sort()
    index = {state: words.index(word(*state)) for state in states}
    d = [[distance(x, y) for y in words] for x in words]
    assert d[0][1] == cap
    forced = set()
    for i, j in states:
        for level, start, key in ((0, 0, i), (1, 3, j)):
            if key == start:
                continue
            s = key - start - 1
            x = index[(0, j) if level == 0 else (i, 3)]
            y = index[i, j]
            assert x < y and d[x][y] == 4 ** level * prices[s]
            tail = [sum(w[1][s:]) for w in words]
            changes = {(a, b) for a, b in combinations(range(x, y + 1), 2)
                       if d[a][b] <= 2 * d[x][y] and tail[a] != tail[b]}
            assert changes == {(x, y)}
            assert not bypass(d, x, y, 2 * d[x][y])
            forced.add((x, y))

    x, y = index[0, 3], index[7, 3]
    assert (x, y) == (0, 20)
    assert len(forced) == 38 and d[x][y] == 19692
    assert not bypass(d, x, y, 39401) and bypass(d, x, y, 39402)
    return d, forced


def matrix(n, distance):
    return [[0 if i == j else distance(i, j) for j in range(n)] for i in range(n)]


def examples():
    for weights in product((1, 2, 3), repeat=6):
        d = [[0] * 4 for _ in range(4)]
        for (x, y), w in zip(pairs(d), weights):
            d[x][y] = d[y][x] = w
        if metric(d):
            yield d, set()
    positions = (1, 47, 2, 31, 7, 9, 20, 3, 13, 5, 71, 79)
    yield matrix(len(positions), lambda x, y: abs(positions[x] - positions[y])), set()
    # The least significant differing bit determines the ultrametric distance.
    def ultra(x, y):
        diff = x ^ y
        return 4 ** (4 - (diff & -diff).bit_length())

    yield matrix(12, ultra), set()
    decreasing = matrix(12, lambda x, y: 24 - abs(x - y))
    assert all(not bypass(decreasing, x, y, decreasing[x][y]) for x, y in pairs(decreasing))
    yield decreasing, set()
    yield word_example()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active")
    cases = comparisons = moves = 0
    for d, forced in examples():
        assert metric(d)
        graphs = [(q, small_graph(d, q)) for q in (Fraction(3, 2), Fraction(2))]
        assert all(forced <= edges for _, edges in graphs)
        large = large_graph(d, Fraction(1, 2))
        if forced:
            assert len(forced - large) == 9 and (0, 20) not in large
            assert linkage(d, large, 0, 20)[0][-1] == 39402
        graphs.append((Fraction(5, 2), large))
        comparisons += check_all(d, graphs)
        cases += 1
        moves += len(forced)
    assert (cases, comparisons, moves) == (486, 83349, 38)
    print(f"OK metrics={cases} comparisons={comparisons} forced_moves={moves} bypass=39402")
