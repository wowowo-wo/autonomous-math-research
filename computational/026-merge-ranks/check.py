"""Decode selected merge times and check the reconstruction on finite examples."""

from collections import defaultdict
from itertools import combinations, pairwise


def sufficient(n, k, ranks):
    """Check the rank and size conditions, including all consecutive gaps."""
    ranks = set(ranks)
    if k < 3 or not {1, 2, k - 1} <= ranks <= set(range(1, k)):
        return False
    gap = 0
    for u, v in pairwise(sorted(ranks)):
        if u >= 2:
            gap = max(gap, (v - 2 * u) * ((k - 3) // (u - 1)))
    return n >= 2 * k - 1 + gap


def graph_at(n, k, positive):
    """Apply the three exclusion tests using only positive k-sets at each rank."""
    pairs = set(combinations(range(n), 2))
    independent, increase, extensions = set(), set(), set()
    larger = {u: set() for u in positive}

    # (i) A sample that misses the first merger is independent.
    for sample in combinations(range(n), k):
        if sample not in positive[k - 1]:
            independent.update(combinations(sample, 2))

    # (ii) Each positive deletion of a negative set identifies an isolated label.
    for big in combinations(range(n), k + 1):
        deletions = [(x, big[:i] + big[i + 1:]) for i, x in enumerate(big)]
        for u, good in positive.items():
            removed = [x for x, sample in deletions if sample in good]
            if len(removed) >= u + 1:
                larger[u].add(big)
            else:
                for x in removed:
                    increase.update((min(x, y), max(x, y)) for y in big if x != y)

    # (iii) For each core, collect all labels in its positive extensions.
    for u, good in positive.items():
        if u < 2:
            continue
        uncovered = pairs.copy()
        for sample in good:
            uncovered.difference_update(combinations(sample, 2))
        if not uncovered:
            continue
        unions = defaultdict(set)
        for sample in good:
            for core in combinations(sample, k - 2):
                unions[core].update(sample)
        limit = k - 3 + (k - 3) // (u - 1)
        big_cores = [core for core, labels in unions.items() if len(labels) > limit]
        for x, y in uncovered:
            if any(x not in core and y not in core for core in big_cores):
                extensions.add((x, y))

    excluded = independent, increase, extensions
    return pairs.difference(*excluded), larger, excluded


def positives(table, ranks, t):
    return {u: {s for s, row in table.items() if row[u] <= t} for u in ranks}


def shortest_paths(lengths):
    d = [row[:] for row in lengths]
    for i, via in enumerate(d):
        for row in d:
            for j, cost in enumerate(via):
                row[j] = min(row[j], row[i] + cost)
    return d


def decode(n, k, ranks, table):
    """Return first inclusion times and the reconstructed metric divided by sqrt(2)."""
    ranks = sorted(set(ranks))
    if not sufficient(n, k, ranks):
        raise ValueError("The ranks or number of labels do not guarantee recovery")
    if table.keys() != set(combinations(range(n), k)):
        raise ValueError("Expected one row per k-set")
    times = sorted({row[u] for row in table.values() for u in ranks})
    if times[0] <= 0:
        raise ValueError("Merge times must be positive")
    first = [[0] * n for _ in range(n)]
    for t in times:
        edges, _, _ = graph_at(n, k, positives(table, ranks, t))
        for x, y in edges:
            if not first[x][y]:
                first[x][y] = first[y][x] = t
    return first, shortest_paths(first)


# The remaining functions generate data and independently check the decoder.

def observations(d, k, ranks):
    """Read the selected order statistics from a Prim tree on each sample."""
    table = {}
    for s in combinations(range(len(d)), k):
        near = {x: d[s[0]][x] for x in s[1:]}
        weights = []
        while near:
            x = min(near, key=near.get)
            weights.append(near.pop(x))
            for y in near:
                near[y] = min(near[y], d[x][y])
        weights.sort()
        table[s] = {u: weights[k - u - 1] for u in ranks}
    return table


def components(sample, neighbors):
    left = set(sample)
    count = 0
    while left:
        count += 1
        stack = [left.pop()]
        while stack:
            new = neighbors[stack.pop()] & left
            left.difference_update(new)
            stack.extend(new)
    return count


def check_graphs(d, k, ranks, table):
    """Check every distinct input graph, including thresholds absent from the table."""
    n = len(d)
    pairs = set(combinations(range(n), 2))
    for t in sorted({v for row in d for v in row}):
        true = {(x, y) for x, y in pairs if d[x][y] <= t}
        neighbors = [set() for _ in d]
        for x, y in true:
            neighbors[x].add(y)
            neighbors[y].add(x)
        square = true | {(x, y) for x, y in pairs if neighbors[x] & neighbors[y]}
        pos = positives(table, ranks, t)
        edges, larger, _ = graph_at(n, k, pos)
        assert true <= edges <= square
        for size, answers in ((k, pos), (k + 1, larger)):
            for sample in combinations(range(n), size):
                count = components(sample, neighbors)
                for u in ranks:
                    assert (sample in answers[u]) == (count <= u)


def check_metric(d, k, ranks, *, ultra=False):
    n = len(d)
    table = observations(d, k, ranks)
    first, length = decode(n, k, ranks, table)
    check_graphs(d, k, ranks, table)
    if ultra:
        assert first == length == d
    for m in (d, length):
        for i in range(n):
            assert m[i][i] == 0
            for j in range(i):
                assert m[i][j] == m[j][i] > 0
                assert all(m[i][j] <= m[i][x] + m[x][j] for x in range(n))
    for i, j in combinations(range(n), 2):
        assert first[i][j] <= d[i][j] <= 2 * first[i][j]
        assert length[i][j] <= d[i][j] <= 2 * length[i][j]
        rho_sq = 2 * length[i][j] ** 2
        assert d[i][j] ** 2 <= 2 * rho_sq <= 4 * d[i][j] ** 2
    return table, first, length


def matrix(n, distance):
    return [[0 if x == y else distance(x, y) for y in range(n)] for x in range(n)]


def partitions(n, labels=(0,)):
    """Generate each partition once in order of first appearance of its parts."""
    if len(labels) == n:
        yield labels
    else:
        for color in range(max(labels) + 2):
            yield from partitions(n, labels + (color,))


def two_levels(labels):
    return matrix(len(labels), lambda x, y: 1 if labels[x] == labels[y] else 9)


def exhaustive():
    pairs = list(combinations(range(5), 2))
    graphs = 0
    for mask in range(1 << len(pairs)):
        d = matrix(5, lambda x, y: 2)
        for i, (x, y) in enumerate(pairs):
            if mask >> i & 1:
                d[x][y] = d[y][x] = 1
        check_metric(d, 3, (1, 2))
        graphs += 1
    signatures = set()
    for labels in partitions(7):
        table, _, _ = check_metric(two_levels(labels), 4, (1, 2, 3), ultra=True)
        key = tuple(tuple(row.values()) for row in table.values())
        assert key not in signatures
        signatures.add(key)
    assert (graphs, len(signatures)) == (1024, 877)
    return graphs, len(signatures)


def gap_example():
    ranks = (1, 2, 5)
    a = (0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4)
    b = (1, 0, 0, 1) + a[4:]
    assert not sufficient(13, 6, ranks) and sufficient(14, 6, ranks)
    assert two_levels(a)[0][1] != two_levels(b)[0][1]
    assert observations(two_levels(a), 6, ranks) == observations(two_levels(b), 6, ranks)
    left, _, _ = check_metric(two_levels(a + (0,)), 6, ranks, ultra=True)
    right, _, _ = check_metric(two_levels(b + (0,)), 6, ranks, ultra=True)
    witness = (0, 1, 4, 5, 6, 13)
    assert left[witness][2] == 1 and right[witness][2] == 9

    # Two isolates and three four-cliques need test (iii) for the isolated pair.
    c = (0, 1) + (2,) * 4 + (3,) * 4 + (4,) * 4
    table, _, _ = check_metric(two_levels(c), 6, ranks, ultra=True)
    _, _, (one, two, three) = graph_at(14, 6, positives(table, ranks, 1))
    assert (0, 1) not in one | two and (0, 1) in three


def several_levels():
    ranks = (1, 2, 4)
    positions = (0, 1, 2, 3, 4, 6, 7, 9, 10)
    line = matrix(9, lambda x, y: abs(positions[x] - positions[y]))
    _, first, length = check_metric(line, 5, ranks)
    assert first[0][3] == 3
    assert length[0][3] == first[0][1] + first[1][3] == 2

    # Vertices merge when their binary labels agree above the current bit.
    hierarchy = matrix(9, lambda x, y: 2 ** (x ^ y).bit_length())
    check_metric(hierarchy, 5, ranks, ultra=True)


def sharp_factor():
    equilateral = matrix(5, lambda x, y: 1)
    changed = matrix(5, lambda x, y: 2 if {x, y} == {0, 1} else 1)
    a, _, length = check_metric(equilateral, 3, (1, 2))
    b, _, other = check_metric(changed, 3, (1, 2))
    assert a == b and length == other
    rho_sq = 2 * length[0][1] ** 2
    assert 2 * equilateral[0][1] ** 2 == rho_sq
    assert changed[0][1] ** 2 == 2 * rho_sq


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active")
    graphs, parts = exhaustive()
    gap_example()
    several_levels()
    sharp_factor()
    print(f"OK graphs={graphs} partitions={parts} ambiguous=13 separated=14 factor_squared=2")
