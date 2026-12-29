"""Independent finite tests for Equal radii and the Helly gap of a graph."""

from collections import deque
from functools import lru_cache
from itertools import combinations, product
from math import prod


def bfs(graph, start):
    d = [-1] * len(graph)
    d[start] = 0
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if d[v] == -1:
                d[v] = d[u] + 1
                queue.append(v)
    return d


def balls(d):
    """Integer masks for closed balls, indexed first by center then by radius."""
    diameter = max(map(max, d))
    result = []
    for row in d:
        masks = [0] * (diameter + 1)
        for i, dist in enumerate(row):
            masks[dist] |= 1 << i
        for r in range(1, diameter + 1):
            masks[r] |= masks[r-1]
        result.append(masks)
    return result


@lru_cache(maxsize=128)
def gaps(d):
    """Exact unrestricted, equal, one-exception and three-ball gaps."""
    n = len(d)
    b = balls(d)
    alpha = beta = exceptional = triple = 0
    # Radius zero pins a solution. Use 0 to omit a center and drop universal
    # balls. At repeated centers only the smallest radius can matter.
    choices = [range(max(1, max(row))) for row in d]
    for radii in product(*choices):
        family = [(i, r) for i, r in enumerate(radii) if r]
        if len(family) < 3:
            continue
        if any(not (b[i][r] & b[j][s]) for (i, r), (j, s) in combinations(family, 2)):
            continue
        lo = min(r for i, r in family)
        for h in range(lo + 1):
            common = (1 << n) - 1
            for i, r in family:
                common &= b[i][min(r+h, len(b[i])-1)]
            if common:
                break
        assert common
        alpha = max(alpha, h)
        if all(r == lo for i, r in family):
            beta = max(beta, h)
        if max(radii.count(r) for i, r in family) >= len(family)-1:
            exceptional = max(exceptional, h)
        if len(family) == 3:
            triple = max(triple, h)

    # Recompute the two restricted gaps by eccentricities and center location.
    radius_gap = location_gap = 0
    for size in range(1, n+1):
        for subset in combinations(range(n), size):
            ecc = [max(row[i] for i in subset) for row in d]
            half = (max(ecc[i] for i in subset) + 1) // 2
            radius_gap = max(radius_gap, min(ecc) - half)
            for v, row in enumerate(d):
                need = min(max(ecc[u]-half, row[u]-ecc[v]+half) for u in range(n))
                location_gap = max(location_gap, need)
    assert (beta, exceptional) == (radius_gap, location_gap)
    assert beta <= exceptional <= alpha <= 5*exceptional
    assert triple <= min(alpha, 2*exceptional)
    assert (beta == 0) == (alpha == 0)
    return alpha, beta, exceptional, triple


def check_powers(d):
    original = gaps(tuple(map(tuple, d)))
    for s in (2, 3, 4):
        power = [[j for j, x in enumerate(row) if 0 < x <= s] for row in d]
        pd = [bfs(power, i) for i in range(len(power))]
        assert pd == [[(x+s-1)//s for x in row] for row in d]
        for old, new in zip(original, gaps(tuple(map(tuple, pd)))):
            assert old//s <= new <= (old+s-1)//s
    return original


def small_graphs():
    counts = []
    for n in range(1, 6):
        count = 0
        edges = list(combinations(range(n), 2))
        for flags in product((0, 1), repeat=len(edges)):
            graph = [[] for _ in range(n)]
            for flag, (u, v) in zip(flags, edges):
                if flag:
                    graph[u].append(v)
                    graph[v].append(u)
            if -1 in bfs(graph, 0):
                continue
            count += 1
            check_powers([bfs(graph, v) for v in range(n)])
        counts.append(count)
    assert counts == [1, 1, 4, 38, 728]
    print(f"Exact gaps and powers on {sum(counts)} connected labeled graphs")
    for n in (4, 8):
        cycle = [[(i-1) % n, (i+1) % n] for i in range(n)]
        result = check_powers([bfs(cycle, i) for i in range(n)])
        assert result == (n//4,)*3 + (n//4-1,)
        print(f"C{n} (alpha, beta, h, tau) = {result}")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def maximal_cliques(adj, chosen, possible, excluded):
    """Bron-Kerbosch search with a pivot, using open neighborhoods."""
    if not (possible | excluded):
        yield chosen
        return
    pivot = max(bits(possible | excluded), key=lambda i: (possible & adj[i]).bit_count())
    for i in bits(possible & ~adj[pivot]):
        yield from maximal_cliques(adj, chosen | (1 << i),
                                   possible & adj[i], excluded & adj[i])
        possible ^= 1 << i
        excluded |= 1 << i


def larger_exception(d, a):
    """Check all equal families and all families with one larger radius."""
    b = balls(d)
    n = len(b)
    diameter = len(b[0])-1
    full = (1 << n)-1
    count = 0
    # Once 2r >= diameter, every center can occur simultaneously.
    for r in range(1, (diameter+1)//2 + 1):
        adj = [row[min(2*r, diameter)] ^ (1 << i) for i, row in enumerate(b)]
        intersections = {}

        def solutions(centers):
            if centers not in intersections:
                common = full
                for u in bits(centers):
                    common &= b[u][r+a]
                intersections[centers] = common
            return intersections[centers]

        for clique in maximal_cliques(adj, 0, full, 0):
            count += 1
            assert solutions(clique)
            for row in b:
                for t in range(r+1, diameter-a):
                    # All ordinary centers compatible with the extra ball.
                    centers = clique & row[min(diameter, r+t)]
                    assert solutions(centers) & row[t+a]
                    if centers == clique:
                        break
    return count


def triangle(a, k):
    top = 4*a*2**k - 1
    marks = {2**h * (6*a + 2*j) - 2 for h in range(k) for j in range(1, a+1)}
    assert len(marks) == a*k and max(marks) == top-1
    rise = [2*sum(m <= y for m in marks) for y in range(top+1)]
    assert all(rise[min(top, 2*y+1)] <= f+2*a for y, f in enumerate(rise))

    # Build the graph by removing grid edges, independently of both formulas.
    grid = [(u, y-u) for y in range(top+1) for u in range(y+1)]
    index = {p: i for i, p in enumerate(grid)}
    graph = [[] for _ in grid]
    for i, (u, v) in enumerate(grid):
        for p in ((u-1, v), (u, v-1)):
            if p not in index or (p[0] < u and u+v in marks):
                continue
            j = index[p]
            graph[i].append(j)
            graph[j].append(i)
    assert max(map(len, graph)) <= 4
    xyz = [(u-v, u+v, u-v+rise[u+v]) for u, v in grid]
    paths = [(u, rise[u+v]//2, v-rise[u+v]//2) for u, v in grid]
    equal = [index[6*a-1, 2*a-1], index[2*a-1, 6*a-1], 0]
    mixed = [index[top-a*k, a*k], index[0, top], 0]
    sources = range(len(grid)) if top <= 31 else sorted(set(equal + mixed))
    d = {}
    for i in sources:
        row = d[i] = bfs(graph, i)
        x, y, z = xyz[i]
        u, g, w = paths[i]
        for j, dist in enumerate(row):
            X, Y, Z = xyz[j]
            U, G, W = paths[j]
            assert dist == max(abs(X-x), abs(Y-y), abs(Z-z))
            assert dist == abs(U-u) + abs(G-g) + abs(W-w)
    if top <= 31:
        assert max(map(max, d.values())) == 2*top

    def error(centers, radii):
        return min(max(x-r for x, r in zip(column, radii))
                   for column in zip(*(d[i] for i in centers)))

    assert max(d[i][j] for i, j in combinations(equal, 2)) == 8*a
    assert error(equal, [4*a]*3) == a
    radii = [top-a*k, top-a*k, a*k]
    for i, j in combinations(range(3), 2):
        assert d[mixed[i]][mixed[j]] == radii[i] + radii[j]
    h = error(mixed, radii)
    assert 2*a*k <= 2*h + rise[a*k+h]
    assert 2**h * k**a >= 2**(a*(k-1))
    if (a, k) == (1, 2):
        cliques = larger_exception(list(d.values()), a)
        assert cliques == 1420 and h == 2
        print(f"One larger ball on G(1,2) checked via {cliques} maximal cliques")
    print(f"G({a},{k}) has {len(grid)} vertices, triple errors {a} and {h}")


def feasible(k, point):
    """Clear denominators by multiplying the exponential budget by k * 2^L."""
    t, *x = point
    length = k * 2**k
    assert len(x) == 2**k and -length <= t <= 2*k
    assert -length <= min(x) and max(x) <= k
    cost = k * sum((1 << (v+length))-1 for v in x)
    return cost <= (4*k-t) << (t+length)


def box_corner(k, family, h):
    """In the enlarged ambient intersection maximize t and minimize each x."""
    t = min(2*k, min(p[0]+r+h for p, r in family))
    x = [max(-k * 2**k, max(p[i]-r-h for p, r in family)) for i in range(1, 2**k+1)]
    point = (t, *x)
    for p, r in family:
        assert max(abs(a-b) for a, b in zip(point, p)) <= r+h
    return point


def check_walk(k, p, q, steps):
    """Test a complete walk, including endpoints, unit moves and all budgets."""
    prev = p
    for i in range(steps+1):
        v = box_corner(k, [(p, i), (q, steps-i)], 0)
        assert feasible(k, v)
        assert i or v == p
        assert max(abs(a-b) for a, b in zip(v, prev)) <= 1
        prev = v
    assert prev == q


def budget_bfs(centers):
    """BFS in the entire k=2 graph. Each bit represents one ambient point."""
    axes = [range(-8, 5)] + [range(-8, 3)]*4
    size = prod(map(len, axes))
    allowed = bytearray((size+7)//8)
    slices = [{x: bytearray(len(allowed)) for x in axis} for axis in axes]
    for i, point in enumerate(product(*axes)):
        pos, bit = divmod(i, 8)
        if feasible(2, point):
            allowed[pos] |= 1 << bit
        for axis, x in zip(slices, point):
            axis[x][pos] |= 1 << bit
    vertices = int.from_bytes(allowed, 'little')
    layers = [{x: int.from_bytes(bits, 'little') for x, bits in axis.items()}
              for axis in slices]
    strides = [prod(map(len, axes[j+1:])) for j in range(len(axes))]

    def ambient(p, radius):
        mask = vertices
        for axis, v in zip(layers, p):
            mask &= sum(bits for x, bits in axis.items() if abs(x-v) <= radius)
        return mask

    def expand(mask):
        # Each axis permits a simultaneous move by -1, 0 or 1. Restrict
        # the resulting neighbors to the budget only after all five axes.
        for axis, stride in zip(layers, strides):
            up = (mask & ~axis[max(axis)]) << stride
            down = (mask & ~axis[min(axis)]) >> stride
            mask |= up | down
        return mask & vertices

    assert vertices.bit_count() == 85995
    common = [vertices, vertices]
    original = []
    for p, r in centers:
        reached = ambient(p, 0)
        assert reached.bit_count() == 1
        for radius in range(14):
            assert ambient(p, radius-1) & ~reached == 0
            assert reached & ~ambient(p, radius) == 0
            if radius == r:
                original.append(reached)
                common[0] &= reached
            if radius == r+1:
                common[1] &= reached
            reached = expand(reached)
        assert reached == vertices
    assert all(a & b for a, b in combinations(original, 2))
    assert not common[0] and common[1]
    print(f"Budget graph k=2 has {vertices.bit_count()} vertices, BFS from all five centers")


def hard_family(k):
    n = 2**k
    length = k*n
    bottom = (-length,)*(n+1)
    spikes = [(k, *(k if i == j else 0 for i in range(n))) for j in range(n)]
    family = [(p, k//2) for p in spikes] + [(bottom, length+k//2)]
    # Coordinate permutations leave the budget unchanged. One pair of each
    # type suffices. The walks attain the two sums of radii exactly.
    check_walk(k, spikes[0], spikes[1], k)
    check_walk(k, bottom, spikes[0], length+k)
    # The first spike itself is a solution at error k/2 by the walks.
    assert all(feasible(k, p) for p, r in family)
    for h in range(k//2):
        assert not feasible(k, box_corner(k, family, h))
    assert feasible(k, box_corner(k, family, k//2))
    if k == 2:
        budget_bfs(family)
    print(f"Budget graph k={k}, {n+1} balls with exact error {k//2}")


def stress():
    """Compatible families near and beyond the unadjusted budget."""
    cases = over = 0
    for k in (2, 4, 6):
        n = 2**k
        length = k*n
        bottom = (-length,)*(n+1)
        for width in (1, 2, 4):
            # Disjoint blocks at height zero. Each pair, including a pair
            # with the bottom, has graph distance exactly L by symmetry.
            blocks = [(0, *(0 if i//width == j else -length for i in range(n)))
                      for j in range(n//width)]
            check_walk(k, bottom, blocks[0], length)
            if len(blocks) > 1:
                check_walk(k, blocks[0], blocks[1], length)
            for r in (length//2, length//2+1, length//2+k, length):
                for b in sorted({r, length-r}):
                    family = [(bottom, b)] + [(p, r) for p in blocks]
                    assert b <= r and r+b >= length
                    over += not feasible(k, box_corner(k, family, 0))
                    point = box_corner(k, family, 1)
                    assert feasible(k, point)
                    # Within each family all blocks have equivalent paths.
                    if width == 1 and r == length//2 and b == r:
                        for p, radius in family[:2]:
                            check_walk(k, point, p, radius+2)
                    cases += 1
            # Unequal radii, with no restriction on the exceptional count.
            for m in sorted({1, len(blocks)//2, len(blocks)} - {0}):
                family = [(bottom, length//2)]
                family.extend((p, length//2 + i % 3) for i, p in enumerate(blocks[:m]))
                s = 0
                while 4**s < min(n, len(family)):
                    s += 1
                assert min(r for p, r in family) > s
                over += not feasible(k, box_corner(k, family, 0))
                assert feasible(k, box_corner(k, family, s))
                cases += 1
    assert (cases, over) == (87, 21)
    print(f"Tested {cases} more families, {over} initially exceed the budget")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run Python without -O so assertions are enabled.")
    small_graphs()
    for a, k in [(1, k) for k in range(1, 7)] + [(2, 1), (2, 2), (2, 3), (3, 1)]:
        triangle(a, k)
    for k in (2, 4, 6, 8):
        hard_family(k)
    stress()
