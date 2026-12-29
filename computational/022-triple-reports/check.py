"""Independent finite checks for recovery from triple reports."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product


@cache
def edges(n):
    return tuple(combinations(range(n), 2))


@cache
def triples(n):
    """The three edge indices for each triple, in lexicographic order."""
    position = {e: i for i, e in enumerate(edges(n))}
    return tuple(tuple(position[e] for e in combinations(t, 2))
                 for t in combinations(range(n), 3))


@cache
def triangles(n):
    return tuple(sum(1 << i for i in t) for t in triples(n))


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@cache
def large(n, graph):
    """Return a vertex mask for components with at least five vertices."""
    neighbors = [0] * n
    for k in indices(graph):
        i, j = edges(n)[k]
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    unseen = (1 << n) - 1
    big = 0
    while unseen:
        wave = unseen & -unseen
        block = 0
        while wave:
            block |= wave
            adjacent = 0
            for i in indices(wave):
                adjacent |= neighbors[i]
            wave = adjacent & ~block
        unseen &= ~block
        if block.bit_count() >= 5:
            big |= block
    return big


def check_chains():
    """Count every comparison chain on five vertices with connected start."""
    def signature(g):
        bits = 0
        for mask in triangles(5):
            k = (g & mask).bit_count()
            bits = (bits << 2) | (k >= 2) | ((k == 3) << 1)
        return bits

    graphs = range(1 << len(edges(5)))
    sig = [signature(g) for g in graphs]
    connected = [bool(large(5, g)) for g in graphs]
    matching = [len({v for i in indices(g) for v in edges(5)[i]}) == 2*g.bit_count()
                for g in graphs]

    # In these two tables each bit represents an entire graph.
    successors = [0] * len(graphs)
    supersets = [0] * len(graphs)
    states = {}
    for a in graphs:
        for b in graphs:
            if a & ~b == 0:
                supersets[a] |= 1 << b
            if sig[a] & ~sig[b] == 0:
                successors[a] |= 1 << b
                assert matching[a & ~b]
                if connected[a]:
                    assert connected[b]
                    states[a, b] = (1, a)

    comparisons = sum(row.bit_count() for row in successors)
    assert (sum(connected), comparisons) == (728, 131409)
    print(f"Five vertices: {len(graphs)} graphs, {comparisons} ordered comparisons")
    # Each state holds the number of histories ending in (a,b) and the
    # union of their initial edges. Every such history may take the same
    # next step, precisely when b compares to c and a is contained in c.
    for step in range(1, 6):
        if step > 1:
            extended = {}
            for (a, b), (count, initial) in states.items():
                for c in indices(successors[b] & supersets[a]):
                    old_count, old_edges = extended.get((b, c), (0, 0))
                    extended[b, c] = (old_count + count, old_edges | initial)
            states = extended
        chains = sum(count for count, _ in states.values())
        loss = sum(bool(initial & ~b) for (_, b), (_, initial) in states.items())
        print(f"  k={step}: {chains} chains, {len(states)} terminal pairs, "
              f"{loss} pairs allowing a lost initial edge")
        if step % 2 == 0:
            assert loss == 0
        if step == 3:
            assert loss > 0
        if step == 5:
            assert chains == 10245453 and loss == 0


def report(n, d):
    """Return a flat table of the two smallest lengths, or None for a nonmetric."""
    assert len(d) == len(edges(n))
    if min(d) <= 0:
        return None
    table = []
    for i, j, k in triples(n):
        first, middle, last = sorted((d[i], d[j], d[k]))
        if first + middle < last:
            return None
        table.extend((first, middle))
    return tuple(table)


def caps(n, values, masks):
    """Add an edge or a whole triple when its threshold is reached."""
    levels = {}
    for value, mask in zip(values, masks, strict=True):
        levels[value] = levels.get(value, 0) | mask
    result = [None] * n
    graph = covered = 0
    for value in sorted(levels, reverse=True):
        graph |= levels[value]
        big = large(n, graph)
        for i in indices(big & ~covered):
            result[i] = value
        covered = big
    assert covered.bit_count() == n
    return tuple(result)


@cache
def singletons(n):
    return tuple(1 << i for i in range(len(edges(n))))


def verify_clipping(n, d, table):
    c = caps(n, d, singletons(n))
    # In the report-only calculation, use all three edges of a triple
    # as soon as its middle length reaches the threshold.
    assert c == caps(n, table[1::2], triangles(n))
    p = tuple(min(x, c[i], c[j]) for x, (i, j) in zip(d, edges(n), strict=True))
    if p != d:
        assert report(n, p) is not None
        assert caps(n, p, singletons(n)) == c
        shrunk = sum(1 << k for k, x in enumerate(p) if x < d[k])
        assert large(n, shrunk) == 0
    return c, p


@cache
def five_sets(n):
    position = {e: i for i, e in enumerate(edges(n))}
    return tuple(tuple(position[e] for e in combinations(points, 2))
                 for points in combinations(range(n), 5))


def check_locality(n, d, clipped):
    """Recover every clipped edge by maximizing over five-point restrictions."""
    best = [0] * len(d)
    for subset in five_sets(n):
        local = tuple(d[k] for k in subset)
        # A component of order five here has to span the entire subset.
        cutoff = caps(5, local, singletons(5))[0]
        for k in subset:
            best[k] = max(best[k], min(d[k], cutoff))
    assert tuple(best) == clipped


def check_metrics(n, lengths):
    """Group metrics with identical reports and check every group."""
    groups = {}
    metrics = changed = mixed = 0
    for d in product(lengths, repeat=len(edges(n))):
        table = report(n, d)
        if table is None:
            continue
        metrics += 1
        c, p = verify_clipping(n, d, table)
        changed += (p != d)
        mixed += (min(c) != max(c))
        if table in groups:
            previous, lo, hi, count = groups[table]
            assert previous == p
            lo = tuple(map(min, lo, d))
            hi = tuple(map(max, hi, d))
            assert all(b <= 2*a for a, b in zip(lo, hi, strict=True))
            groups[table] = p, lo, hi, count + 1
        else:
            groups[table] = p, d, d, 1

    ambiguous = sum(count > 1 for _, _, _, count in groups.values())
    print(f"n={n}, lengths={lengths}: {metrics} metrics, {len(groups)} reports")
    print(f"  {ambiguous} ambiguous reports, {changed} metrics changed, {mixed} with unequal caps")
    return metrics, len(groups), ambiguous, changed, mixed


def full_factor(r):
    return r**3 + r


def clip_factor(r):
    return min(r**5, full_factor(r))


def examples(n, r):
    """Return two pairs of metrics in the edge order of x,y,z,u,v and copies of z."""
    one = Fraction(1)
    s, t = r**2, r**3
    f, d = full_factor(r), clip_factor(r)
    h = d / r

    def extend(values, between_copies):
        original = dict(zip(edges(5), values, strict=True))
        original[2, 2] = between_copies
        labels = list(range(5)) + [2] * (n - 5)
        return tuple(original[tuple(sorted((labels[i], labels[j])))] for i, j in edges(n))

    yield (extend((f, r, r, r, t, t, t, r, r, r), r),
           extend((one,) + (s,) * 9, s))
    yield (extend((d, r, r, d, t, d, r, r, d, t), r),
           extend((one, s, h, h, s, h, h, s, h, s), s))


def distortion(a, b):
    return max(max(x/y, y/x) for x, y in zip(a, b, strict=True))


RATIOS = tuple(map(Fraction, ("1", "11/10", "5/4", "159/125", "14/11", "3/2", "2", "7/3")))


def omitted(n, r):
    """The example in which only the triple xyz violates the report bound."""
    f, h = full_factor(r), r**2 + 1
    d = tuple(f if 2 in e or e == (0, 1) else r**3 if 1 in e else r
              for e in edges(n))
    other = tuple(h if 2 in e else Fraction(1) if e == (0, 1) else r**2
                  for e in edges(n))
    return d, other


def check_examples():
    count = missing = 0
    for n, r in product((5, 6, 8), RATIOS):
        for which, (d, e) in enumerate(examples(n, r)):
            td, te = report(n, d), report(n, e)
            assert td is not None and te is not None
            assert distortion(td, te) == r
            cd, pd = verify_clipping(n, d, td)
            ce, pe = verify_clipping(n, e, te)
            check_locality(n, d, pd)
            check_locality(n, e, pe)
            assert distortion(cd, ce) <= r
            assert distortion(d, e) <= full_factor(r)
            assert distortion(pd, pe) <= clip_factor(r)
            if which == 0:
                assert d[0] == full_factor(r) * e[0]
                assert pd == (r**3,) + d[1:] and pe == e
            else:
                assert pd == d and pe == e
                assert pd[0] == clip_factor(r) * pe[0]
            count += 1
        d, e = omitted(n, r)
        td, te = report(n, d), report(n, e)
        assert td is not None and te is not None
        # The first two entries are exactly the omitted row on x,y,z.
        assert distortion(td[2:], te[2:]) == r
        assert distortion(td[:2], te[:2]) == full_factor(r) > r
        assert verify_clipping(n, d, td)[1] == d
        assert verify_clipping(n, e, te)[1] == e
        assert d[0] == full_factor(r) * e[0]
        missing += 1
    assert (count, missing) == (48, 24)
    print(f"Sharp examples: {count} metric pairs over {len(RATIOS)} rational ratios")
    print(f"Omitting one triple: {missing} metric pairs")

    # Translate powers of 11/10 into integer lengths from 5 to 10.
    r = Fraction(11, 10)
    powers = {r**i: 5+i for i in range(6)}
    _, pair = examples(5, r)
    d, e = (tuple(powers[x] for x in metric) for metric in pair)
    td, te = report(5, d), report(5, e)
    assert td is not None and te is not None
    pd = verify_clipping(5, d, td)[1]
    pe = verify_clipping(5, e, te)[1]
    assert max(abs(a-b) for a, b in zip(td, te, strict=True)) == 1
    assert max(abs(a-b) for a, b in zip(pd, pe, strict=True)) == 5
    print("Additive example: report error 1, clipped distance error 5")


def modulus(factor, q, u):
    """exp(m(log u)) at prescribed noise factor q."""
    return max(u**3, factor(q*q*u) / factor(q*q))


def check_radii():
    # Work with products or squares to keep all quantities rational.
    for a, b in product(RATIOS, repeat=2):
        assert full_factor(a*b)**2 <= full_factor(a*a) * full_factor(b*b)
        assert clip_factor(a*b) <= clip_factor(a) * clip_factor(b)
    assert clip_factor(2)**2 > clip_factor(1) * clip_factor(4)
    cases = 0
    for factor in (full_factor, clip_factor):
        for q, a, b in product(RATIOS, repeat=3):
            ma, mb = modulus(factor, q, a), modulus(factor, q, b)
            assert modulus(factor, q, a*b) <= ma*mb
            pa = modulus(factor, q, max(1, a/q))
            pb = modulus(factor, q, max(1, b/q))
            assert factor(a*b) <= factor(q*q)*pa*pb
            # Check the proposed formula for W(z), with z = (q*a)^2.
            z = (q*a)**2
            weight_squared = factor(q*q)*ma**2/z
            if factor(q*q) == full_factor(q*q):
                assert ma == a**3
                assert weight_squared == (1 + q**-4)*z**2
            else:
                assert weight_squared == max(q*q*z, min(z**2, z/(q*q) + q**-4))**2
            cases += 1
    assert cases == 1024
    print(f"Scalar checks: {cases} target and radius combinations")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_chains()
    five = check_metrics(5, (1, 2, 3))
    six = check_metrics(6, (1, 2))
    assert five == (23352, 17922, 2177, 13775, 0)
    assert six == (32768, 31603, 521, 1695, 4368)
    check_examples()
    check_radii()


if __name__ == "__main__":
    main()
