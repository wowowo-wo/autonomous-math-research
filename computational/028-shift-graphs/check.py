#!/usr/bin/env python3
"""Finite checks for shift graphs, exact walk lengths, and bounded components."""

from collections import deque
from itertools import combinations, product


def require(test, message):
    if not test:
        raise AssertionError(message)


def jumps(digraph, length):
    """Directed endpoints of walks of exactly length steps, including returns."""
    rows = [{v} for v in range(len(digraph))]
    for _ in range(length):
        rows = [{z for y in row for z in digraph[y]} for row in rows]
    return rows


def proper(rows, colors):
    return all(x == y or colors[x] != colors[y]
               for x, row in enumerate(rows) for y in row)


def refine(rows, colors):
    """Refine a coloring by both longest monotone chain lengths."""
    def ranks(order):
        depth = [0] * len(rows)
        done = set()
        for x in order:
            depth[x] = max((1 + depth[y] for y in rows[x]
                            if y in done and colors[x] == colors[y]), default=0)
            done.add(x)
        return depth

    alphabet = range(len(rows))
    return list(zip(colors, ranks(reversed(alphabet)), ranks(alphabet)))


def check_refinement():
    """Enumerate all serial digraphs on three symbols, allowing loops."""
    letters = range(3)
    options = [{v for v in letters if bits & (1 << v)} for bits in range(1, 8)]
    total = tested = nontrivial = 0
    for digraph in product(options, repeat=3):
        if len(set.union(*digraph)) < 3:
            continue
        total += 1
        for k, b in product((1, 2), (2, 3)):
            short = jumps(digraph, k)
            long = jumps(digraph, k * b)
            for colors in product(letters, repeat=3):
                if not proper(long, colors):
                    continue
                tested += 1
                nontrivial += not proper(short, colors)
                result = refine(short, colors)
                require(all(up < b and down < b for _, up, down in result),
                        "a monotone chain reached the forbidden length")
                require(proper(short, result), "a short jump survived refinement")
    require(total == 265 and nontrivial > 0, "incomplete refinement tests")
    print(f"Refinement: {total} digraphs, {tested} cases, "
          f"{nontrivial} initially improper at the shorter gap.")


def bit(x, y):
    """Zero marks a tie. A positive integer encodes a bit position and value."""
    difference = x ^ y
    if not difference:
        return 0
    first = (difference & -difference).bit_length() - 1
    return 1 + 2 * first + ((x >> first) & 1)


def reduced(labels, r, gap):
    rounds = (len(labels) - 1 - 4 * r) // gap
    for _ in range(rounds):
        labels = [bit(x, y) for x, y in zip(labels, labels[gap:])]
    return tuple(labels[r:2 * r])


def signature(word, r):
    """Tuple of reduced colors from the initial label sequence."""
    require(r >= 1 and 20 * r < len(word), "a longer window is needed")
    return tuple(reduced(word, r, j) for j in range(1, r + 1))


def check_ties():
    for x, y, z in product(range(16), repeat=3):
        require((bit(x, y) == bit(y, z)) == (x == y == z),
                "incorrect equality rule for neighboring comparisons")
    r, n = 2, 44
    require(signature((0,) * n, r) == ((0, 0), (0, 0)), "stationary slide")
    x = (0, 1) * (n // 2)
    y = x[2:] + (0, 0)
    sx = signature(x, r)
    require(x != y and sx == signature(y, r), "missing periodic match")
    require(sx[1] == (0, 0), "the second gap should produce ties")
    require(all(x[i] == x[i + 2] for i in range(5 * r, n - 5 * r)),
            "the matched word lost its period")

    # Test every binary continuation of an alternating word with at most
    # one flipped symbol.
    tested = matches = 0
    for i in range(-1, n):
        w = tuple(value ^ (i == p) for p, value in enumerate(x))
        sw = signature(w, r)
        for j in range(1, r + 1):
            for tail in product(range(2), repeat=j):
                other = w[j:] + tail
                tested += 1
                if sw == signature(other, r):
                    matches += 1
                    require(all(w[p] == w[p + j] for p in range(5 * r, n - 5 * r)),
                            "matching labels failed to detect a central period")
    require(0 < matches < tested, "expected both matches and mismatches")
    print(f"Ties: 4096 triples and {tested} shifted pairs, {matches} matches.")


def windows(digraph, n):
    words = [(x,) for x in range(len(digraph))]
    for _ in range(n - 1):
        words = [w + (y,) for w in words for y in sorted(digraph[w[-1]])]
    return words


def graph(digraph, words):
    """Simple undirected graph of slides. Return its adjacency lists."""
    index = {w: i for i, w in enumerate(words)}
    adj = [set() for _ in words]
    for i, w in enumerate(words):
        for y in digraph[w[-1]]:
            j = index[w[1:] + (y,)]
            if i != j:
                adj[i].add(j)
                adj[j].add(i)
    return adj


def distances(adj, start):
    dist = [-1] * len(adj)
    dist[start] = 0
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            if dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def components(dist, colors, r):
    """Use the ambient graph for each jump and each diameter measurement."""
    seen = set()
    for root in range(len(colors)):
        if root in seen:
            continue
        seen.add(root)
        part = [root]
        for x in part:
            for y, d in enumerate(dist[x]):
                if 0 < d <= r and y not in seen and colors[y] == colors[root]:
                    part.append(y)
                    seen.add(y)
        yield part


def two_color_case(digraph, n, r, target, band_color):
    words = windows(digraph, n)
    adj = graph(digraph, words)
    dist = [distances(adj, i) for i in range(len(words))]
    require(all(min(row) == 0 for row in dist), "expected a connected graph")
    diameter = max(map(max, dist))
    require(diameter > target, "one color already suffices")
    # Distinct symbols get distinct initial labels at every gap.
    labels = [signature(w, r) for w in words]
    bands = [band_color(w) for w in words]
    require(len(set(bands)) == 2, "expected both band colors")
    bounds = []
    for colors in (labels, bands):
        largest = 0
        for part in components(dist, colors, r):
            largest = max(largest, max(dist[x][y] for x in part for y in part))
            if colors is labels:
                require(len({words[x][5 * r:n - 5 * r] for x in part}) == 1,
                        "tuple component has no common middle")
        bounds.append(largest)
    require(bounds[0] <= 30 * r, "tuple diameter exceeded 30r")
    require(bounds[1] <= target, "band diameter exceeded target")
    print(f"n={n}, r={r}: {len(words)} windows, diameter {diameter}, "
          f"{len(set(labels))} tuples with component bound {bounds[0]}, "
          f"band bound {bounds[1]}, q(X,{r},{target})=2.")


def check_small_palettes():
    # A directed cycle with a choice of two vertices in its last phase.
    p = 180
    branching = [{(i + 1) % p} for i in range(p)] + [{0}]
    branching[p - 2].add(p)
    two_color_case(branching, 41, 2, 60, lambda w: (min(w[0], p - 1) // 3) % 2)

    # At n=1641 each word on the even cycle has one of two alternating
    # binary color sequences. Compute the two expensive reductions once.
    p, n = 84, 1641
    cycle = [{(i + 1) % p} for i in range(p)]
    words = windows(cycle, n)
    adj = graph(cycle, words)
    dist = [distances(adj, i) for i in range(p)]
    require(proper(jumps(cycle, 1), [i % 2 for i in range(p)]), "cycle parity")
    cache = {}
    labels = []
    for word in words:
        sequence = tuple(x % 2 for x in word)
        if sequence not in cache:
            cache[sequence] = signature(sequence, 1)
        labels.append(cache[sequence])
    require(len(cache) == len(set(labels)) == 2, "parity reduction failed")
    require(proper(adj, labels), "two labels must separate adjacent words")
    require(max(map(max, dist)) == 42 and all(min(row) == 0 for row in dist),
            "incorrect cycle distances")
    print("n=1641, r=1: 84-cycle, diameter 42, q(X,1,40)=2.")


def increments(n):
    size = 4 * n + 1
    return [{(x + j) % size for j in range(1, n + 1)} for x in range(size)]


def check_obstruction():
    q, n = 2, 17
    digraph = increments(n)
    words = windows(digraph, 2)
    adj = graph(digraph, words)
    require(all(not (adj[v] & adj[w]) for v, row in enumerate(adj) for w in row),
            "expected a triangle-free shift graph")

    # Check every witness for the transitive tournament and its increasing
    # shift graph. A proper palette of 2q colors would give at most 2^(2q)
    # distinct sets of outgoing colors on these n symbols.
    index = {w: i for i, w in enumerate(words)}
    for a, b in combinations(range(n), 2):
        require((a, b) in index and (b, a) not in index, "missing tournament")
    for a, b, c in combinations(range(n), 3):
        require(index[b, c] in adj[index[a, b]], "missing increasing shift")
    require(n > 2 ** (2 * q), "insufficient alphabet for the obstruction")
    print(f"Obstruction: {len(adj)} windows, no triangles, "
          f"{n} > 2^{2*q}, q(X,1,1) > {q}.")

    # Put a separate intermediate letter on each arrow. Original symbols
    # form one side of a bipartition. Their old jumps now take two steps.
    m = len(digraph)
    split = [set() for _ in range(m)]
    middle = {}
    for a, row in enumerate(digraph):
        for b in sorted(row):
            middle[a, b] = len(split)
            split[a].add(len(split))
            split.append({b})
    require(proper(split, [v < m for v in range(len(split))]), "bad bipartition")
    require(jumps(split, 2)[:m] == digraph, "old jumps missing after subdivision")
    for a, b, c in combinations(range(n), 3):
        path = (a, middle[a, b], b, middle[b, c], c)
        require(all(y in split[x] for x, y in zip(path, path[1:])), "bad lift")
        x, y = path[:3], path[2:]
        require(x[1:] != y[:-1] and y[1:] != x[:-1], "unexpected one-slide lift")
    print("Subdivided alphabet, n=3: q(X,1,1) <= 2 and q(X,2,1) >= 5.")


def main():
    check_refinement()
    check_ties()
    check_small_palettes()
    check_obstruction()
    print("All checks passed.")


if __name__ == "__main__":
    main()
