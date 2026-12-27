"""Finite checks for result 004. Python 3.10+, no external packages."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def edge(x, y):
    return min(x, y), max(x, y)


def ball(graph, x, radius):
    reached = {x}
    for _ in range(radius):
        reached |= {y for a, b in graph for v, y in ((a, b), (b, a)) if v in reached}
    others = sorted(reached - {x})
    # Put the root first and minimize the full upper triangle under all
    # reorders of the remaining vertices. Include order for isolated roots.
    return len(reached), min(
        tuple(edge(i, j) in graph for i, j in combinations((x,) + order, 2))
        for order in permutations(others)
    )


def cycles():
    # m = 4..9, with all radii satisfying m > 2r+1 up to r = 2.
    checked = 0
    for m in range(4, 10):
        connected = {edge(x, (x + 1) % (2 * m)) for x in range(2 * m)}
        split = {edge(a + x, a + (x + 1) % m)
                 for a in (0, m) for x in range(m)}
        assert len(connected ^ split) == 4
        for r in (1, 2):
            if m > 2 * r + 1:
                view = Counter(ball(connected, x, r) for x in range(2 * m))
                assert view == Counter(ball(split, x, r) for x in range(2 * m))
                assert list(view.values()) == [2 * m]
                checked += 1
    return checked


def components(graph, n):
    remaining = set(range(n))
    result = []
    while remaining:
        reached = {min(remaining)}
        while True:
            more = {y for a, b in graph for v, y in ((a, b), (b, a)) if v in reached}
            if more <= reached:
                break
            reached |= more
        remaining -= reached
        result.append(reached)
    return result


def canonical(graph, vertices):
    # The returned order witnesses the chosen unrooted component type.
    code, order = min((tuple(edge(a, b) in graph for a, b in combinations(p, 2)), p)
                      for p in permutations(vertices))
    return (len(vertices), code), order


def match_all():
    # Every graph on four vertices is planar (it is a subgraph of K4).
    n = 4
    edges = list(combinations(range(n), 2))
    cases = []
    for bits in product((False, True), repeat=len(edges)):
        graph = {e for e, include in zip(edges, bits) if include}
        parts = {}
        hist = Counter()
        for vertices in components(graph, n):
            key, witness = canonical(graph, vertices)
            parts.setdefault(key, []).append(witness)
            hist[key] += len(vertices)
        cases.append((graph, parts, hist))
    for (g, a, ga), (h, b, hb) in product(cases, repeat=2):
        mapping = {}
        for t in a.keys() & b.keys():
            for x, y in zip(a[t], b[t]):
                mapping.update(zip(x, y))
        left = sorted(set(range(n)) - mapping.keys())
        right = sorted(set(range(n)) - set(mapping.values()))
        assert len(left) == len(right)
        assert sum(abs(ga[t] - hb[t]) for t in ga.keys() | hb.keys()) == 2 * len(left)
        mapping.update(zip(left, right))
        image = {edge(mapping[x], mapping[y]) for x, y in g}
        assert len(image ^ h) <= 6 * len(left)
    return len(cases) ** 2


def success_event():
    checked = 0
    for count in (1, 2, 3):
        for target in range(1, count + 1):
            wins = 0
            for bits in product((0, 1), repeat=count + 1):
                active = [j for j in range(1, count + 1) if bits[j]]
                if not bits[0] and active and max(active) == target:
                    wins += 1
            assert Fraction(wins, 2 ** (count + 1)) >= Fraction(1, 16)
            checked += 1
    return checked


def shared_orders():
    # Two palettes. Exhaust all distributions with denominator three
    # and all public orders on the six palette/index pairs.
    denom = 3
    points = list(product(range(2), range(denom)))
    checked = 0
    for p, q in product(range(denom + 1), repeat=2):
        probs = [(p, denom - p), (q, denom - q)]
        different = 0
        marginal = [0, 0]
        for order in permutations(points):
            colors = [next(i for i, k in order if k < v[i]) for v in probs]
            different += colors[0] != colors[1]
            for n, color in enumerate(colors):
                marginal[n] += color == 0
            checked += 1
        total = factorial(len(points))
        assert [x * denom for x in marginal] == [p * total, q * total]
        distance = Fraction(abs(p - q), denom)
        assert Fraction(different, total) <= 2 * distance / (1 + distance)
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    print("Cycle comparisons:", cycles())
    print("Ordered graph pairs for component matching:", match_all())
    print("Source and target bit cases:", success_event())
    print("Palette law and public order cases:", shared_orders())
