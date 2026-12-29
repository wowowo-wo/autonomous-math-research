"""Finite checks of the covers, color reduction and degree-three construction."""
from itertools import combinations, product


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        if x != y:
            adj[x].add(y)
            adj[y].add(x)
    return adj


def distances(adj):
    result = []
    for source in range(len(adj)):
        row = [-1] * len(adj)
        row[source] = 0
        queue = [source]
        for x in queue:
            for y in adj[x]:
                if row[y] == -1:
                    row[y] = row[x] + 1
                    queue.append(y)
        assert -1 not in row
        result.append(row)
    return result


def components(adj, colors):
    seen = set()
    for x in range(len(adj)):
        if x not in seen:
            queue = [x]
            seen.add(x)
            for y in queue:
                for z in adj[y]:
                    if z not in seen and colors[y] == colors[z]:
                        queue.append(z)
                        seen.add(z)
            yield queue


def diameter(dist, part):
    return max(dist[x][y] for x in part for y in part)


def shift_graph(words):
    # All words in the input have the same length, at least two for walks.
    return graph(len(words), ((i, j) for i, x in enumerate(words)
                              for j, y in enumerate(words) if x[1:] == y[:-1]))


def gap(x, y):
    """Word length minus the longest common contiguous substring length."""
    n = len(x)
    for k in range(n + 1):
        if any(x[i:i+n-k] == y[j:j+n-k] for i in range(k+1) for j in range(k+1)):
            return k
    raise AssertionError("The empty substring is common")


def check_partitions(words, dist, factor):
    n = len(words[0])
    for h in range((n - 1) // 2 + 1):
        tags = [x[h:n-h] for x in words]
        for i, row in enumerate(dist):
            assert max(t for j, t in enumerate(row) if tags[i] == tags[j]) <= factor * h
            nearby = {tags[j] for j, t in enumerate(row) if t <= h}
            possible = {words[i][s:s+n-2*h] for s in range(2*h+1)}
            assert nearby <= possible and len(nearby) <= 2*h+1


def two_colorings(dist):
    """All two-color assignments with monochromatic 1-components of diameter <= 1."""
    adj = [[y for y, t in enumerate(row) if t == 1] for row in dist]
    return {c for c in product(range(2), repeat=len(dist))
            if all(diameter(dist, part) <= 1 for part in components(adj, c))}


def check_words():
    triples = differences = 0
    for size, limit in [(2, 6), (3, 4)]:
        for n in range(1, limit + 1):
            words = list(product(range(size), repeat=n))
            steps = distances(shift_graph(words))
            gaps = [[gap(x, y) for y in words] for x in words]
            for i, row in enumerate(gaps):
                for j, t in enumerate(row):
                    assert (t == 0) == (i == j)
                    assert t == gaps[j][i] <= steps[i][j] <= n
                    differences += t != steps[i][j]
                    assert all(a <= t + b for a, b in zip(row, gaps[j]))
            triples += len(words) ** 3
            check_partitions(words, steps, 4)
            check_partitions(words, gaps, 2)
            if size == 3 and n == 2:
                # Only the gap metric permits separating constants from other words.
                assert not two_colorings(steps)
                assert two_colorings(gaps) == {
                    tuple((x == y) ^ swap for x, y in words) for swap in (0, 1)}
    assert differences > 0
    return triples, differences


def reduce_labels(adj, labels, N):
    # One synchronous update per round. Equal labels create no directed edge.
    q = N // 2
    left = right = [0] * len(adj)
    for _ in range(q):
        left = [max((left[y] + 1 for y in row if labels[y] < labels[x]), default=0)
                for x, row in enumerate(adj)]
        right = [max((right[y] + 1 for y in row if labels[y] > labels[x]), default=0)
                 for x, row in enumerate(adj)]
    return [l if l < q else q + r for l, r in zip(left, right)]


def check_cover(adj, dist, labels, N):
    h = (N + 1) // 2
    # Enlarge each label class by h. This member contains the closed
    # h-ball of every vertex with that label. Test pointwise multiplicity.
    cover = {a: set() for a in labels}
    for x, a in enumerate(labels):
        cover[a].update(y for y, t in enumerate(dist[x]) if t <= h)
    if any(sum(x in part for part in cover.values()) > N for x in range(len(adj))):
        return False
    colors = reduce_labels(adj, labels, N)
    assert all(0 <= c < N for c in colors)
    for part in components(adj, colors):
        a = labels[part[0]]
        assert all(labels[v] == a for v in part)
        assert diameter(dist, part) <= diameter(dist, cover[a])
    return True


def check_covers():
    count = 0
    edges = list(combinations(range(4), 2))
    for bits in product((0, 1), repeat=len(edges)):
        adj = graph(4, (e for e, bit in zip(edges, bits) if bit))
        if len(next(components(adj, [0] * 4))) < 4:
            continue
        dist = distances(adj)
        for labels in product(range(4), repeat=4):
            for N in range(1, 5):
                count += check_cover(adj, dist, labels, N)
    # Longer cycles allow more than N labels globally.
    for N in range(2, 8):
        n = (N + 2) * (N + 1)
        adj = graph(n, ((i, (i + 1) % n) for i in range(n)))
        labels = [i // (N + 1) for i in range(n)]
        assert len(set(labels)) > N and check_cover(adj, distances(adj), labels, N)
        count += 1
    return count


def check_local_obstruction():
    # On the oriented 12-cycle a one-round output is determined by the
    # three consecutive (identifier, label) pairs. Build incompatible views.
    views, edges = {}, []
    for block in combinations(range(12), 4):
        ids = block + tuple(i for i in range(12) if i not in block)
        labels = block * 3
        assert all(labels[i] != labels[i-1] for i in range(12))
        data = tuple(zip(ids, labels))
        edges.append(tuple(views.setdefault(data[i:i+3], len(views)) for i in (0, 1)))
    adj = graph(len(views), edges)
    # A parity conflict rules out a two-color output, even on these inputs.
    parity = {}
    for v in range(len(adj)):
        if v not in parity:
            parity[v] = 0
            queue = [v]
            for x in queue:
                for y in adj[x]:
                    if y not in parity:
                        parity[y] = 1 - parity[x]
                        queue.append(y)
    assert any(parity[x] == parity[y] for x, y in edges)
    return len(edges)


def check_degree_three(base, P, L):
    # Use a path of P edges at each vertex. Assign distinct positions
    # starting at 1 to leave position 0 free for the attachment to the ray.
    assert max(map(len, base)) <= P <= L and L % 24 == 0
    projection, depth, middle, edges = [], [], [], []

    def vertex(v, level, central=False):
        projection.append(v)
        depth.append(level)
        middle.append(central)
        return len(projection) - 1

    paths, port = [], {}
    for v, row in enumerate(base):
        path = [vertex(v, j) for j in range(P+1)]
        paths.append(path)
        edges.extend(zip(path, path[1:]))
        for j, u in enumerate(sorted(row), 1):
            port[v, u] = j
    for v, u in port:
        if v < u:
            line = [paths[v][port[v, u]]]
            for j in range(1, L):
                x, y = (v, u) if 2*j <= L else (u, v)
                offset = min(j, L-j)
                central = offset > L//3
                level = j - L//3 - 1 if central else port[x, y] + offset
                line.append(vertex(x, level, central))
            line.append(paths[u][port[u, v]])
            edges.extend(zip(line, line[1:]))

    adj = graph(len(projection), edges)
    assert max(map(len, adj)) == 3
    before, after = distances(base), distances(adj)
    for x, row in enumerate(after):
        for y, t in enumerate(row):
            s = before[projection[x]][projection[y]]
            assert L * (s - 2) <= t <= 3 * L * (s + 1)
    for v, u in port:
        assert after[paths[v][0]][paths[u][0]] <= L + 2*P
    for t in range(1, L//8):
        colors = [2 * m + (a // (t + 1)) % 2 for a, m in zip(depth, middle)]
        close = [[y for y, s in enumerate(row) if 0 < s <= t] for row in after]
        assert all(diameter(after, part) <= 4 * (t + 1) for part in components(close, colors))
    return len(adj)


def main():
    triples, differences = check_words()
    print(f"{triples} ordered word triples, {differences} pairs with unequal distances")
    print("512 two-color assignments on nine words checked in both metrics")
    print(f"{check_covers()} cover conversions, {check_local_obstruction()} cycle inputs")
    base = graph(5, combinations(range(5), 2))
    walks = [x for x in product(range(3), repeat=3) if x[0] != x[1] and x[1] != x[2]]
    shift = shift_graph(walks)
    check_partitions(walks, distances(shift), 4)
    sizes = [check_degree_three(g, 6, L) for g in (base, shift) for L in (24, 48)]
    print("Degree-three examples checked on", sizes, "vertices")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    main()
