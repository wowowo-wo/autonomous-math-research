"""Independent finite checks of the multicoloring constructions."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import floor


def circuit(generators, d, threshold):
    """Build the binary calculation and choose exact or rounded values."""
    k = generators[0]
    if threshold:
        assert len(generators) == 1
        exact = d >= k
        inputs = (d // k,) if exact else (Fraction(d, k),)
    else:
        choices = product(*(range(d // g + 1) for g in generators))
        witness = next((x for x in choices if sum(g * a for g, a in zip(generators, x)) == d),
                       None)
        exact = witness is not None
        inputs = witness if exact else (Fraction(d, k),) + (0,) * (len(generators) - 1)

    values, gates = [], []

    def variable(value):
        values.append(value)
        return len(values) - 1

    def add(a, b):
        c = variable(values[a] + values[b])
        gates.append((a, b, c))
        return c

    total = None
    for g, x in zip(generators, inputs):
        base = multiple = variable(x)
        for bit in bin(g)[3:]:  # the leading 1 already accounts for x
            multiple = add(multiple, multiple)
            if bit == "1":
                multiple = add(multiple, base)
        total = multiple if total is None else add(total, multiple)

    inequality = None
    if threshold:
        y = variable(d - values[total])
        inequality = (total, y)
        total = add(total, y)
    assert total == len(values) - 1 and values[total] == d
    return gates, inequality, [floor(x) for x in values], exact


def comparisons(gates, inequality):
    for t, gate in enumerate(gates):
        for i, v in enumerate(gate):
            yield v, (t, i)
            yield (t, i), v
    if inequality is not None:
        yield inequality


def graph(r, count, gates, inequality):
    """Build the manuscript graph, independently of d and all variable values."""
    edges = list(combinations(range(r), 2))

    def restrict(vertex, *support):
        edges.extend((vertex, j) for j in range(r) if j not in support)

    def variable(v):
        for i, j in permutations(range(3), 2):
            restrict((v, i, j), i, j)
            if i < j:
                edges.append(((v, i, j), (v, j, i)))
        edges.extend(combinations([(v, 0, 1), (v, 1, 2), (v, 2, 0)], 2))

    for v in range(count):
        variable(v)
    edges.append((0, (count - 1, 0, 1)))
    for t in range(len(gates)):
        a, b, c = (t, 0), (t, 1), (t, 2)
        for v in (a, b, c):
            variable(v)
        edges.extend([((a, 2, 0), (c, 0, 1)), ((b, 2, 0), (c, 0, 1)),
                      ((a, 1, 0), (b, 2, 0))])
        p = ("P", t)
        restrict(p, 0, 1, 2)
        edges.extend((p, v) for v in [(a, 0, 2), (c, 0, 1), (b, 2, 0)])
    for i, (u, v) in enumerate(comparisons(gates, inequality)):
        q = ("compare", i)
        restrict(q, 0, 1)
        edges.extend([(q, (u, 0, 2)), (q, (v, 2, 1))])
    return edges


def coloring(r, d, gates, inequality, values):
    # A mask records positions within one of the r consecutive blocks.
    full = (1 << d) - 1
    colors = {i: full << (i * d) for i in range(r)}
    subsets = {v: (1 << x) - 1 for v, x in enumerate(values)}
    for t, (x, y, z) in enumerate(gates):
        a = subsets[t, 0] = subsets[x]
        b = subsets[t, 1] = subsets[y] << values[x]
        c = subsets[t, 2] = subsets[z]
        gap = values[z] - values[x] - values[y]
        assert gap in (0, 1)
        colors["P", t] = a | ((full ^ c) << d) | (b << (2 * d)) | (gap << (r * d))
    for v, s in subsets.items():
        for i, j in permutations(range(3), 2):
            colors[v, i, j] = ((full ^ s) << (i * d)) | (s << (j * d))
    for i, (u, v) in enumerate(comparisons(gates, inequality)):
        # At most |S_u| positions are needed on axis zero.
        a, b = subsets[u], subsets[v]
        while a.bit_count() > b.bit_count():
            a &= a - 1
        colors["compare", i] = a | ((full ^ b) << d)
    return colors


def feasible(edges, options, axes, compatible):
    """Search all assignments with the clique fixed. Domains are bit masks."""
    neighbors = {}
    for u, v in edges:
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    allowed = [sum(1 << j for j, y in enumerate(options) if compatible(x, y))
               for x in options]
    domains = dict.fromkeys(neighbors, (1 << len(options)) - 1)
    for i, x in enumerate(axes):
        domains[i] = 1 << options.index(x)

    def search(left, fixed):
        while fixed:
            v = fixed.pop()
            mask = allowed[left.pop(v).bit_length() - 1]
            for u in neighbors[v]:
                if u in left:
                    new = left[u] & mask
                    if not new:
                        return False
                    if new != left[u] and new.bit_count() == 1:
                        fixed.append(u)
                    left[u] = new
        if not left:
            return True
        v = min(left, key=lambda u: (left[u].bit_count(), -len(neighbors[u])))
        choices = left[v]
        while choices:
            if search(left | {v: choices & -choices}, [v]):
                return True
            choices &= choices - 1
        return False

    return search(domains, list(range(len(axes))))


def palette_feasible(edges, r, d):
    masks = [sum(1 << i for i in s) for s in combinations(range(r * d), d)]
    axes = [((1 << d) - 1) << (i * d) for i in range(r)]
    return feasible(edges, masks, axes, lambda a, b: not a & b)


def idempotents_feasible(edges, p):
    # Each rank-one idempotent is u v^T with v^T u = 1. Scale u so
    # that its first nonzero entry is one, scaling v inversely.
    def dot(x, y):
        return sum(a * b for a, b in zip(x, y)) % p

    vectors = list(product(range(p), repeat=3))
    pairs = [(u, v) for u, v in product(vectors, repeat=2)
             if dot(u, v) == 1 and next(x for x in u if x) == 1]
    axes = [(e, e) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    return feasible(edges, pairs, axes,
                    lambda a, b: dot(a[1], b[0]) == dot(b[1], a[0]) == 0)


def main():
    families = [(1,), (2,), (4,), (5,), (8,), (16,), (2, 3), (4, 6), (3, 5, 7)]
    cases = [(g, False) for g in families] + [((k,), True) for k in (2, 4, 8, 16)]
    certificates = palettes = matrices = 0
    for generators, threshold in cases:
        for r in (3, 4, 5):
            for d in range(1, 18):
                gates, inequality, values, exact = circuit(generators, d, threshold)
                edges = graph(r, len(values), gates, inequality)
                colors = coloring(r, d, gates, inequality, values)
                assert set(colors) == {v for e in edges for v in e}
                assert len(colors) == r + 6 * len(values) + 25 * len(gates) + threshold
                assert all(c.bit_count() == d and c.bit_length() <= r * d + (not exact)
                           for c in colors.values())
                assert all(not colors[u] & colors[v] for u, v in edges)
                certificates += 1
                if d <= 2:
                    assert palette_feasible(edges, r, d) == exact
                    palettes += 1
                if r == 3 and d == 1:
                    for p in (2, 3):
                        assert idempotents_feasible(edges, p) == exact
                        matrices += 1
    print(f"{certificates} colorings, {palettes} palette searches, "
          f"{matrices} rank-one searches over F_2 and F_3 checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    main()
