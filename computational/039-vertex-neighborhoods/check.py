"""Check the radius-one decoder on small graphs with shuffled local coordinates.

Each row gives n, the number of inputs, and six counts across all inputs.
The first two counts are negative and positive triangle queries. The next
two count negative and positive high-degree queries. The last two count
nonedges and edges inferred from known positions.
"""
import itertools
import math
import random


def edge(u, v):
    return (u, v) if u < v else (v, u)


def test(n, graphs, rng):
    pairs = list(itertools.combinations(range(n), 2))
    triangles = {
        (u, v): [tuple(sorted((edge(u, w), edge(v, w))))
                 for w in range(n) if w not in (u, v)]
        for u, v in pairs
    }
    threshold = math.ceil(math.sqrt(n))
    counts = [0] * 6

    def run(balls, recorded, graph=None, positions=None):
        # The decoder receives no graph or dictionary of vertex names.
        encoding = graph is not None
        active = {e: {} for e in pairs}
        # The mask at u lists unresolved pairs containing u.
        masks = [((1 << n) - 1) ^ (1 << u) for u in range(n)]
        found = set()
        added = 0
        while 4 * len(active) > n * n:
            pivot = max(active, key=lambda x: len(active[x]))
            high_degree = len(active[pivot]) >= threshold
            if not high_degree:
                def book_size(x):
                    return (masks[x[0]] & masks[x[1]]).bit_count()

                pivot = max(active, key=book_size)
                matching = [(f, g) for f, g in triangles[pivot]
                            if f in active and g in active]
                assert len(matching) == book_size(pivot)
                assert len(matching) * 6 > n

            removed = [pivot]
            positive = pivot in (graph if encoding else recorded)
            if not encoding:
                counts[2 * high_degree + positive] += 1
            if positive:
                if encoding:
                    i, j = pivot
                    recorded[pivot] = {i: positions[i][j], j: positions[j][i]}
                found.add(pivot)
                if high_degree:
                    for g, old in active[pivot].items():
                        center, = set(old) & set(pivot)
                        row = recorded[pivot][center]
                        column = recorded[old][center]
                        value = balls[center][row][column]
                        if value:
                            found.add(g)
                        if not encoding:
                            counts[4 + value] += 1
                        removed.append(g)
                else:
                    for f, g in matching:
                        assert g not in active[f]
                        active[f][g] = active[g][f] = pivot
                        added += 1
                    assert max(map(len, active.values())) <= threshold
            for e in removed:
                u, v = e
                masks[u] &= ~(1 << v)
                masks[v] &= ~(1 << u)
                for f in active.pop(e):
                    del active[f][e]
        assert added <= threshold * len(pairs)
        return found, list(active)

    for count, graph in enumerate(graphs, 1):
        neighbors = [[j for j in range(n) if edge(i, j) in graph] for i in range(n)]
        for order in neighbors:
            rng.shuffle(order)
        positions = [{v: j for j, v in enumerate(order)} for order in neighbors]
        balls = [[[edge(u, v) in graph for v in order] for u in order]
                 for order in neighbors]
        recorded = {}
        _, residual = run(balls, recorded, graph, positions)
        bits = [e in graph for e in residual]
        decoded, residual_again = run(balls, recorded)
        assert residual == residual_again
        decoded.update(e for e, bit in zip(residual_again, bits) if bit)
        assert graph == decoded
    print(n, count, counts, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    rng = random.Random(328)
    for n in range(4, 7):
        pairs = list(itertools.combinations(range(n), 2))
        graphs = ({e for i, e in enumerate(pairs) if mask >> i & 1}
                  for mask in range(1 << len(pairs)))
        test(n, graphs, rng)
    for n in (7, 8, 9, 10, 12, 15, 16, 17, 20, 25, 31, 36):
        pairs = list(itertools.combinations(range(n), 2))
        graphs = ({e for e in pairs if rng.random() < p}
                  for p in [0, 0.2, 0.5, 0.7, 0.9, 1] * 10)
        test(n, graphs, rng)


if __name__ == "__main__":
    main()
