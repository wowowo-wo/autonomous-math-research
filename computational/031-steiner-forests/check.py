"""Independent finite checks of nested MST estimates and replacement networks."""

from collections import Counter
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, product
from random import Random


class Components:
    def __init__(self, n):
        self.parent = list(range(n))
        self.size = [1] * n

    def find(self, u):
        while self.parent[u] != u:
            self.parent[u] = self.parent[self.parent[u]]
            u = self.parent[u]
        return u

    def union(self, u, v):
        u, v = self.find(u), self.find(v)
        if u == v:
            return False
        if self.size[u] < self.size[v]:
            u, v = v, u
        self.parent[v] = u
        self.size[u] += self.size[v]
        return True


def levels(n):
    p = 2
    while p**p < n:
        p += 1
    return p


@cache
def partitions(mask):
    """Every partition once, ordered by the smallest element of each block."""
    if not mask:
        return ((),)
    first = mask & -mask
    rest = mask ^ first
    part = rest
    out = []
    while True:
        block = first | part
        out.extend((block,) + tail for tail in partitions(mask ^ block))
        if not part:
            return tuple(out)
        part = (part - 1) & rest


@cache
def vertices(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def kruskal(n, mask, edges):
    sets = Components(n)
    picked = []
    for w, u, v in edges:
        if mask >> u & 1 and mask >> v & 1 and sets.union(u, v):
            picked.append((w, u, v))
    assert len(picked) == max(0, mask.bit_count() - 1)
    return picked


def enumerate_purchases(n, edges):
    """Global optima for each component partition by literal edge enumeration."""
    costs = {}
    for subset in range(1 << len(edges)):
        sets = Components(n)
        cost = 0
        for j, (w, u, v) in enumerate(edges):
            if subset >> j & 1:
                sets.union(u, v)
                cost += w
        blocks = {}
        for i in range(n):
            root = sets.find(i)
            blocks[root] = blocks.get(root, 0) | (1 << i)
        key = tuple(blocks.values())
        costs[key] = min(cost, costs.get(key, cost))
    return costs


class Metric:
    def __init__(self, matrix):
        self.d = matrix
        self.n = n = len(matrix)
        self.pairs = list(combinations(range(n), 2))
        self.edges = sorted((matrix[i][j], i, j) for i, j in self.pairs)
        assert all(w == matrix[v][u] and w > 0 for w, u, v in self.edges)
        assert all(matrix[i][i] == 0 for i in range(n))
        assert all(w <= matrix[u][k] + matrix[k][v]
                   for w, u, v in self.edges for k in range(n))
        self.full = (1 << n) - 1
        self.trees = [kruskal(n, m, self.edges) for m in range(1 << n)]
        self.weight = [sum(w for w, _, _ in t) for t in self.trees]
        self.costs = {blocks: sum(self.weight[b] for b in blocks)
                      for blocks in partitions(self.full)}
        if n <= 4:
            assert self.costs == enumerate_purchases(n, self.edges)
        self.scores = {}
        self.capped = {}

    def band_cost(self, mask, cap, unit):
        key = mask, cap, unit
        if key not in self.capped:
            # Compare cap-after-MST, MST-after-cap and forest with a flat fee.
            score = cap + sum(min(unit * w, cap) for w, _, _ in self.trees[mask])
            clipped = sorted((min(w * unit, cap), i, j) for w, i, j in self.edges)
            direct = kruskal(self.n, mask, clipped)
            assert score == cap + sum(w for w, _, _ in direct)
            assert score == min(sum(self.weight[m] * unit + cap for m in blocks)
                                for blocks in partitions(mask))
            self.capped[key] = score
        return self.capped[key]

    def labels(self, labels):
        """Check P and Z independently of the demand list, allowing zero labels."""
        if labels in self.scores:
            return self.scores[labels]
        pay = [max((labels[i] for i in vertices(m)), default=0)
               for m in range(self.full + 1)]
        potential = min(cost + sum(pay[m] for m in blocks)
                        for blocks, cost in self.costs.items())
        p = levels(sum(x > 0 for x in labels))
        high = max(labels)
        unit = p**p
        cap = score = high * unit
        if high:
            for _ in range(p):
                mask = sum(1 << i for i, x in enumerate(labels)
                           if unit * x >= cap // p)
                assert mask
                score += self.band_cost(mask, cap, unit)
                cap //= p
        z = Fraction(score, unit)
        assert potential <= z <= (1 + 2 * p) * potential
        self.scores[labels] = (potential, z, p)
        return self.scores[labels]

    def demands(self, pairs):
        labels = [0] * self.n
        masks = set()
        for u, v in pairs:
            w = self.d[u][v]
            labels[u] = max(labels[u], w)
            labels[v] = max(labels[v], w)
            masks.add((1 << u) | (1 << v))
        potential, z, p = self.labels(tuple(labels))
        # All vertices, including unused Steiner points, belong to a block.
        opt = min(cost for blocks, cost in self.costs.items()
                  if all(any(m & b == m for b in blocks) for m in masks))
        assert opt <= potential <= 2 * opt
        assert opt <= z <= (1 + 2*p + Fraction(p, p-1)) * opt
        return opt, potential, z


def table(n, values):
    d = [[0] * n for _ in range(n)]
    for (i, j), w in zip(combinations(range(n), 2), values):
        d[i][j] = d[j][i] = w
    return d


def small_metrics():
    metrics = demands = labels = 0
    for n in range(1, 5):
        for raw in product(range(1, 4), repeat=n * (n - 1) // 2):
            d = table(n, raw)
            if any(d[i][j] > d[i][k] + d[k][j]
                   for i, j in combinations(range(n), 2) for k in range(n)):
                continue
            instance = Metric(d)
            metrics += 1
            for bits in range(1 << len(raw)):
                instance.demands([e for j, e in enumerate(instance.pairs) if bits >> j & 1])
                demands += 1
            for profile in product((0, 1, 3), repeat=n):
                instance.labels(profile)
                labels += 1
    print(f"Checked {metrics} integer metrics, {demands} demand sets "
          f"and {labels} arbitrary label profiles.")


def other_metrics():
    # The unique center is absent from every positive level set.
    star = Metric(table(6, [1] * 5 + [2] * 10))
    opt, potential, _ = star.demands([(1, j) for j in range(2, 6)])
    assert (opt, potential) == (5, 7)
    # Ties at band boundaries, a tiny terminal, repeated demands and a loop.
    line = (0, 1, 3, 9, 27, 81)
    sample = Metric([[abs(u - v) for v in line] for u in line])
    sample.demands([(0, 1), (1, 0), (0, 5), (0, 5), (2, 2)])
    sample.labels((0, 1, 3, 9, 27, 81))
    sample.labels((0, 1, 1, 1, 1, 1000))
    rng = Random(31)
    for _ in range(24):
        n = rng.randrange(5, 8)
        d = table(n, (rng.randint(1, 10_000) for _ in combinations(range(n), 2)))
        for k in range(n):
            for i in range(n):
                for j in range(n):
                    d[i][j] = min(d[i][j], d[i][k] + d[k][j])
        instance = Metric(d)
        for _ in range(6):
            pairs = rng.sample(instance.pairs, rng.randrange(len(instance.pairs) + 1))
            instance.demands(pairs)
            instance.labels(tuple(rng.choice((0, 1, 27, 91, 251, 3103)) for _ in range(n)))
    print("Checked a star, a line and 24 seeded shortest-path metrics.")


# Sparse graph checks. Here each edge is (left, right, length).
def distances(n, edges):
    adjacency = [[] for _ in range(n)]
    for u, v, w in edges:
        adjacency[u].append((v, w))
        adjacency[v].append((u, w))
    rows = []
    for s in range(n):
        row = [None] * n
        row[s] = 0
        queue = [(0, s)]
        while queue:
            cost, u = heappop(queue)
            if cost != row[u]:
                continue
            for v, w in adjacency[u]:
                if row[v] is None or cost + w < row[v]:
                    row[v] = cost + w
                    heappush(queue, (row[v], v))
        assert None not in row
        rows.append(row)
    return rows


def strict_graph(n, tree, extra):
    """The tree path under each extra edge consists of strictly lighter edges."""
    assert len(tree) == n - 1
    forest = Components(n)
    pending = sorted(tree, key=lambda edge: -edge[2])
    for u, v, w in sorted(extra, key=lambda edge: edge[2]):
        while pending and pending[-1][2] < w:
            x, y, _ = pending.pop()
            assert forest.union(x, y)
        assert forest.find(u) == forest.find(v)
    for x, y, _ in pending:
        assert forest.union(x, y)


def strict_closure(matrix, tree):
    """Compare every nontree pair with the maximum edge on its tree path."""
    n = len(matrix)
    adjacency = [[] for _ in range(n)]
    for x, y, w in tree:
        assert w == matrix[x][y]
        adjacency[x].append((y, w))
        adjacency[y].append((x, w))
    for s in range(n):
        stack = [(s, None, 0)]
        while stack:
            u, parent, high = stack.pop()
            for v, w in adjacency[u]:
                if v != parent:
                    if u != s:
                        assert matrix[s][v] > max(high, w)
                    stack.append((v, u, max(high, w)))


def compress(n, old, edges):
    """Suppress new chains, drop pendant tails and minimize parallel costs."""
    next_edge = {}
    incoming = [0] * (n - old)
    for u, v, w in edges:
        if u >= old:
            assert u not in next_edge
            next_edge[u] = (v, w)
        if v >= old:
            incoming[v-old] += 1
    assert all(x == 1 for x in incoming)
    old_costs = {}
    for u, v, w in edges:
        if u >= old:
            continue
        while v in next_edge:
            v, cost = next_edge.pop(v)
            w += cost
        if v < old:
            old_costs[u, v] = min(w, old_costs.get((u, v), w))
    assert not next_edge
    return old_costs


def replacement(h, rounds):
    """Build genuine snapshots, multiplying all lengths by B for integrality."""
    b = h*h
    ratio = b + 2*h - 1
    top = b * ratio**h
    coord = [0, top]
    tree = [(0, 1, top)]
    active = tree[:]
    demands = tree[:]
    extra = []
    receipts = []
    snapshots = []
    old_rows = [None, None]
    charges = 0

    def fresh(origin, cost):
        coord.append(coord[origin] + cost)
        return len(coord) - 1

    for depth in range(rounds + 1):
        d = b * ratio**(h-depth)
        if depth:
            old_n = len(coord)
            old_tree = {(u, v): w for u, v, w in tree}
            old_graph = old_tree | {(u, v): w for u, v, w in extra}
            removed = set(active)
            tree = [edge for edge in tree if edge not in removed]
            active = []
            e, g, c = d//b, (h+1)*d, (2*h-2)*d
            assert max(e, d, g) + b <= c
            charges += len(removed) * d
            for left, right, length in removed:
                assert length == d * ratio
                x = left
                for _ in range(h - 1):
                    y = fresh(x, g)
                    z = fresh(y, d)
                    tree.extend([(x, y, g), (y, z, d)])
                    receipts.append((y, z, d))
                    demands.append((y, z, d))
                    x = z
                tree.append((x, right, g))
                x = left
                for _ in range(b):
                    y = fresh(x, e)
                    z = fresh(y, d)
                    tree.extend([(x, y, e), (y, z, d)])
                    receipts.append((x, y, e))
                    demands.append((y, z, d))
                    active.append((y, z, d))
                    x = z
                extra.append((x, right, c))
                receipts.append((x, right, c))
            assert compress(len(coord), old_n, tree) == old_tree
            assert compress(len(coord), old_n, tree + extra) == old_graph

        n = len(coord)
        assert n == 2 + 2*(h*h + h - 1) * sum(b**j for j in range(depth))
        assert len(active) == b**depth and all(w == d for _, _, w in active)
        assert all(coord[v] - coord[u] == w > 0 for u, v, w in tree + extra)
        strict_graph(n, tree, extra)
        # Rooting the tree fixes the unique path bought for each demand.
        parent = {v: (u, w) for u, v, w in tree}
        assert len(parent) == n - 1 and 0 not in parent
        marked = set()
        labels = [None] * n
        for u, v, w in demands:
            assert labels[u] is labels[v] is None
            labels[u] = labels[v] = w
            assert coord[v] - coord[u] == w
            while v != u:
                marked.add(v)
                v = parent[v][0]
        assert min(labels) == d
        exact_tree = sum(parent[v][1] for v in marked)
        assert exact_tree == top + b * charges
        # Test the actual edges bought by the sharing solution.
        assert set(receipts + active) <= set(tree + extra)
        serving = Components(n)
        bill = 0
        for u, v, w in receipts + active:
            serving.union(u, v)
            bill += w
        assert all(serving.find(u) == serving.find(v) for u, v, _ in demands)
        assert bill == top + (h-1)*charges

        snapshots.append((d, n, Counter(w for _, _, w in tree)))
        for threshold, size, _ in snapshots:
            assert all((i < size) == (label >= threshold) for i, label in enumerate(labels))
        if n <= 648:
            for i, edges in enumerate((tree, tree + extra)):
                rows = distances(n, edges)
                strict_closure(rows, tree)
                assert all(rows[u][v] == w for u, v, w in demands)
                if old_rows[i]:
                    assert all(rows[u][:old_n] == row for u, row in enumerate(old_rows[i]))
                old_rows[i] = rows
        if depth == 1 and h == 4:
            padding(tree, extra, labels, demands, top)

        # All caps can be evaluated from the histograms at the nested levels.
        p = levels(n)
        z = Fraction(top)
        for j in range(p):
            cap = Fraction(top, p**j)
            _, _, counts = [s for s in snapshots if s[0] >= cap / p][-1]
            z += cap + sum(count*min(w, cap) for w, count in counts.items())
        assert exact_tree <= z <= (1 + 2*p + Fraction(p, p-1))*bill
    if rounds == h:
        assert exact_tree > 2*bill
    print(f"Checked h={h} through round {rounds} on {n} vertices. "
          f"Tree optimum / sharing cost = {Fraction(exact_tree, bill)}.")


def padding(tree, extra, labels, demands, top):
    """Nonuniform matched pairs below all old levels, then one unused leaf."""
    tree, labels, demands = tree[:], labels[:], demands[:]
    for w in (3, 1, 2):
        u = len(labels)
        labels.extend((w, w))
        tree.extend([(0, u, 3*top), (u, u+1, w)])
        demands.append((u, u+1, w))
    for unused in (False, True):
        if unused:
            tree.append((0, len(labels), 1))
            labels.append(0)
        rows = [distances(len(labels), edges) for edges in (tree, tree + extra)]
        assert all(d[u][v] == w for u, v, w in demands for d in rows)
        for threshold in set(labels) - {0}:
            keep = [x for x, w in enumerate(labels) if w >= threshold]
            observed = []
            for d in rows:
                matrix = [[d[x][y] for y in keep] for x in keep]
                n = len(matrix)
                edges = sorted((matrix[i][j], i, j) for i, j in combinations(range(n), 2))
                mst = kruskal(n, (1 << n) - 1, edges)
                strict_closure(matrix, [(u, v, w) for w, u, v in mst])
                observed.append([(keep[i], keep[j], w) for w, i, j in mst])
            assert observed[0] == observed[1]


def large_parameters():
    """Arithmetic checks only, with no exponential data structures."""
    for h in range(4, 129):
        b = h*h
        ratio = b+2*h-1
        paid = (ratio**h - b**h) // (ratio-b)
        assert paid == sum(b**i * ratio**(h-1-i) for i in range(h))
        tree = ratio**h + b*paid
        budget = ratio**h + (h-1)*paid
        n = 2 + 2*(b+h-1)*((b**h-1)//(b-1))
        assert n <= 4*b**h
        assert tree >= (h+1)*b**h and budget <= 16*b**h
    print("Checked the size and charge formulas for 4 <= h <= 128.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    small_metrics()
    other_metrics()
    replacement(4, 4)
    replacement(5, 2)
    large_parameters()
