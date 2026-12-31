"""Finite checks for Counting Graphs with Prescribed Rooted Balls. Run with Python 3."""


def test_upper():
    """Check the incidence decoder and one-step carving inequalities.

    Only Python's standard library is needed. The decoder gets numbered charts
    and a list of links. Vertex names are used only to set up and check a trial.
    """
    from itertools import combinations, product


    def require(condition, message):
        if not condition:
            raise AssertionError(message)


    def connected_graphs(n):
        pairs = tuple(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            adj = [set() for _ in range(n)]
            for i, (u, v) in enumerate(pairs):
                if bits >> i & 1:
                    adj[u].add(v)
                    adj[v].add(u)
            seen = {0}
            for _ in range(n - 1):
                seen = seen.union(*(adj[v] for v in seen))
            if len(seen) == n:
                yield adj


    def partitions(n, prefix=(0,)):
        """All set partitions except the single-part case."""
        if len(prefix) == n:
            if max(prefix):
                yield prefix
            return
        for i in range(max(prefix) + 2):
            yield from partitions(n, prefix + (i,))


    def encode(adj, owner):
        n = len(adj)
        charts = []
        position = []
        # Include one empty part. Each chart contains the part and all its
        # neighbors, and some extra vertices which the decoder must ignore.
        for i in range(max(owner) + 2):
            piece = {x for x in range(n) if owner[x] == i}
            chart = piece.union(*(adj[x] for x in piece))
            chart.update(x for x in range(n) if (x + i) % 2 == 0)
            order = sorted(chart, key=lambda x: (x + i) % n, reverse=bool(i % 2))
            pos = {x: (i, j) for j, x in enumerate(order)}
            position.append(pos)
            charts.append({pos[x]: {pos[y] for y in adj[x] & chart} for x in chart})
        own = [position[owner[x]][x] for x in range(n)]
        links = [(own[x], position[i][x]) for x in range(n)
                 for i in {owner[y] for y in adj[x]} - {owner[x]}]
        return charts, links, own


    def decode(charts, links):
        deleted = {b for _, b in links}
        live = {a for a, _ in links}
        todo = list(live)
        while todo:
            a = todo.pop()
            for b in charts[a[0]][a] - deleted - live:
                live.add(b)
                todo.append(b)
        recovered = {a: charts[a[0]][a] & live for a in live}
        for a, b in links:
            recovered[a].update(charts[b[0]][b] & live)
        return recovered


    def recovery_trials():
        total = 0
        for n in range(2, 6):
            for adj in connected_graphs(n):
                for owner in partitions(n):
                    charts, links, own = encode(adj, owner)
                    expected = {own[x]: {own[y] for y in adj[x]} for x in range(n)}
                    require(decode(charts, links) == expected, (n, adj, owner))
                    total += 1
        return total


    def carving_trials():
        # The possible distances on a closed unit ball have oscillation at most 2.
        # Endpoints suffice to determine intersection and containment.
        checks = 0
        for radii in ((1,), (1, 2), (1, 2, 4, 5, 7, 11), tuple(range(1, 10))):
            h = len(radii)
            for lo in range(radii[-1] + 3):
                for hi in range(lo, lo + 3):
                    k = next((i for i, r in enumerate(radii) if hi <= r), h)
                    cuts = [i for i, r in enumerate(radii) if lo <= r < hi]
                    require(all(k - 2 <= i < k for i in cuts), "partial radius")
                    require(len(cuts) <= 2, "uniform bound")
            for a, b in ((1, 2), (9, 10)):
                # Multiply the geometric weight rho^j-rho^(j+1) by b^h
                # and the inequality by a^2, where rho = a/b.
                weights = [(b-a)*a**j*b**(h-j-1) for j in range(h)]
                for ks in product(range(h + 1), repeat=4):
                    cuts = [sum(k-2 <= j < k for k in ks) for j in range(h)]
                    whole = [sum(k <= j for k in ks) for j in range(h)]
                    left = a*a*sum(w*c for w, c in zip(weights, cuts))
                    right = (b*b-a*a)*(sum(w*d for w, d in zip(weights, whole))
                                        + len(ks)*a**h)
                    require(left <= right, "geometric average")
                    require(any(a*a*c*(b**h-a**h) <= (b*b-a*a)*(d*(b**h-a**h)
                                + len(ks)*a**h) for c, d in zip(cuts, whole)),
                            "no legal choice")
                    checks += 1
        return checks

    print("Decoded graph and partition pairs", recovery_trials())
    print("Checked threshold and ratio choices", carving_trials())


def test_minor():
    """Exhaustive small checks for deleting and restoring components.

    No chart root is retained. All graphs are generated on the labeled vertices
    0,...,n-1. Isomorphism classes are found by minimizing over every ordering.
    """
    from functools import lru_cache
    from itertools import combinations, permutations


    @lru_cache(maxsize=None)
    def canonical(n, bits):
        pairs = tuple(combinations(range(n), 2))
        entries = {pair: bits >> i & 1 for i, pair in enumerate(pairs)}
        return n, min(sum(entries[tuple(sorted((p[x], p[y])))] << i
                          for i, (x, y) in enumerate(pairs))
                      for p in permutations(range(n)))


    def trial(n, bits, records):
        pairs = tuple(combinations(range(n), 2))
        adj = [set() for _ in range(n)]
        for i, (x, y) in enumerate(pairs):
            if bits >> i & 1:
                adj[x].add(y)
                adj[y].add(x)

        def induced(vertices):
            pairs = combinations(sorted(vertices), 2)
            return canonical(len(vertices), sum(1 << i for i, (x, y) in enumerate(pairs)
                                                if y in adj[x]))

        balls = [{x} for x in range(n)]
        views = []
        for radius in range(1, n + 1):
            balls = [v.union(*(adj[y] for y in v)) for v in balls]
            views.append(tuple(sorted(induced(v) for v in balls)))
        components = {frozenset(v) for v in balls}
        for radius, deck in enumerate(views, 1):
            small = sorted(induced(v) for v in components if len(v) <= radius)
            seen = sorted(item for item in deck if item[0] <= radius)
            if seen != sorted(item for item in small for _ in range(item[0])):
                raise AssertionError(("component multiplicity", n, bits, radius))
            survivors = set().union(*(v for v in components if len(v) > radius))
            key = (radius, deck, induced(survivors))
            graph = canonical(n, bits)
            if records.setdefault(key, graph) != graph:
                raise AssertionError(("reconstruction", n, bits, radius))
        return len(components) > 1

    records = {}
    total = disconnected = cases = 0
    for order in range(1, 6):
        for code in range(1 << (order * (order - 1) // 2)):
            disconnected += trial(order, code, records)
            total += 1
            cases += order
    print("Graphs", total, "disconnected", disconnected)
    print("Graph and radius pairs", cases, "distinct records", len(records))


def test_lower():
    """Exhaustively check the caterpillar families for a few small parameters.

    The verifier treats inputs only as adjacency lists. It neither remembers the
    spine during comparison nor assumes that its orientation can be recovered.
    """
    from collections import Counter, deque
    from itertools import permutations, product
    from math import factorial


    def check(condition, description):
        if not condition:
            raise AssertionError(description)


    def construct(n, r, payloads, shifts):
        blocks = [
            "0" * (4*r+j) + "1" + z + "1" + "0" * (5*r-j)
            for z, j in zip(payloads, shifts)
        ]
        bits = "".join(blocks)
        padding = n - len(bits) - bits.count("1")
        check(padding >= 0, "insufficient vertices")
        bits += "0" * padding
        adj = [[] for _ in range(n)]

        def edge(x, y):
            adj[x].append(y)
            adj[y].append(x)

        leaf = len(bits)
        for i, b in enumerate(bits):
            if i:
                edge(i-1, i)
            if b == "1":
                edge(i, leaf)
                leaf += 1
        check(leaf == n, "wrong order")
        return adj


    def rooted(adj, root, r, parent=-1):
        """Sorted parentheses encode rooted trees exactly."""
        if r == 0:
            return "()"
        children = sorted(rooted(adj, y, r-1, root) for y in adj[root] if y != parent)
        return "(" + "".join(children) + ")"


    def tree_code(adj):
        n = len(adj)
        check(sum(map(len, adj)) == 2*(n-1), "edge count")
        check(max(map(len, adj)) <= 3, "degree")
        seen = {0}
        todo = deque([0])
        while todo:
            for y in adj[todo.popleft()]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        check(len(seen) == n, "connectivity")
        deg = list(map(len, adj))
        leaves = [i for i, d in enumerate(deg) if d == 1]
        left = n
        while left > 2:
            left -= len(leaves)
            new = []
            for i in leaves:
                for y in adj[i]:
                    deg[y] -= 1
                    if deg[y] == 1:
                        new.append(y)
            leaves = new
        return min(rooted(adj, i, n) for i in leaves)


    def verify(m, p, r, extra):
        payloads = [format(i, f"0{p}b") for i in range(m)]
        n = 2*m*(9*r+p+2) + extra
        types = set()
        reference = None
        for order in permutations(payloads):
            for shifts in product(range(r+1), repeat=m):
                adj = construct(n, r, order, shifts)
                code = tree_code(adj)
                check(code not in types, "isomorphic outputs")
                types.add(code)
                deck = Counter(rooted(adj, i, r) for i in range(n))
                if reference is None:
                    reference = deck
                check(deck == reference, "unequal rooted decks")
        check(len(types) == factorial(m)*(r+1)**m, "number of types")
        print(f"n={n} R={r} m={m} p={p} trees={len(types)} decks=1")




    from collections import Counter, defaultdict
    from functools import lru_cache



    def edge(g, x, y):
        check(x != y and y not in g[x] and x not in g[y], "repeated edge")
        g[x].add(y)
        g[y].add(x)


    def short(g, x, y):
        return any((g[v] & g[z])
                   for u in g[x] - {y}
                   for v in g[u] - {x}
                   for z in g[y] - {x})


    def regular(tree, d, count):
        m = 2*d*len(tree)
        g = [set() for _ in range(m)]

        def site(x, i, s):
            return 2*d*x + 2*i + s

        for x, adj in enumerate(tree):
            for i in range(d):
                for j in range(d):
                    if i != j or i >= len(adj):
                        edge(g, site(x, i, 0), site(x, j, 1))
            for i, y in enumerate(adj):
                if x < y:
                    for s in (0, 1):
                        edge(g, site(x, i, s), site(y, tree[y].index(x), s))
        for x in range(m):
            for y in g[x]:
                check(short(g, x, y) == (x//(2*d) == y//(2*d)), "block detection")
        a, b = 0, 3
        g[a].remove(b)
        g[b].remove(a)
        free = a
        for _ in range(count):
            base = len(g)
            g.extend(set() for _ in range(d+1))
            for j in range(2, d+1):
                for i in range(j):
                    edge(g, base+i, base+j)
            edge(g, free, base)
            free = base+1
        edge(g, free, b)
        check(len(g) == m + count*(d+1), "order")
        check(all(len(nb) == d for nb in g), "regularity")
        tri = {x for x, nb in enumerate(g) if any(nb & g[y] for y in nb)}
        check(tri == set(range(m, len(g))), "triangle detection")
        check({x for y in tri for x in g[y] if x not in tri} == {a, b}, "old ends")
        reached = {0}
        queue = [0]
        for x in queue:
            queue.extend(g[x] - reached)
            reached.update(g[x])
        check(len(reached) == len(g), "connectivity")
        return g


    def ball(g, x, r):
        order = [x]
        dist = {x: 0}
        for y in order:
            if dist[y] < r:
                for z in sorted(g[y]):
                    if z not in dist:
                        order.append(z)
                        dist[z] = dist[y] + 1
        index = {v: i for i, v in enumerate(order)}
        return tuple(frozenset(index[u] for u in g[v] if u in index) for v in order)


    @lru_cache(maxsize=None)
    def signature(g):
        """Only a filter. Exact induced rooted isomorphism is checked below."""
        return tuple((i == 0, len(nb), tuple(sorted(len(g[y]) for y in nb)))
                     for i, nb in enumerate(g))


    def same(g, h):
        if g == h:
            return True
        sg, sh = signature(g), signature(h)
        if sorted(sg) != sorted(sh):
            return False
        image = []
        used = set()

        def extend():
            i = len(image)
            if i == len(g):
                return True
            for j in range(len(h)):
                if j in used or sg[i] != sh[j]:
                    continue
                if all((x in g[i]) == (y in h[j]) for x, y in enumerate(image)):
                    image.append(j)
                    used.add(j)
                    if extend():
                        return True
                    used.remove(j)
                    image.pop()
            return False
        return extend()


    def check_deck(g, h, r):
        groups = defaultdict(list)

        @lru_cache(maxsize=None)
        def classify(b):
            key = tuple(sorted(signature(b)))
            for other in groups[key]:
                if same(b, other):
                    return other
            groups[key].append(b)
            return b

        def deck(a):
            return Counter(classify(ball(a, x, r)) for x in range(len(a)))

        first = deck(g)
        check(first == deck(h), "different rooted induced decks")
        return len(first)

    for parameters in [(1, 1, 3, 2), (2, 1, 2, 0), (3, 2, 1, 3), (4, 2, 2, 0)]:
        verify(*parameters)


    for r, d, count in [(2, 3, 1), (3, 3, 4), (2, 4, 2), (3, 5, 3)]:
        s = 2*r+4
        a = construct(40*s, s, ["0", "1"], [0, s])
        b = construct(40*s, s, ["1", "0"], [0, 0])
        check(tree_code(a) != tree_code(b), "isomorphic bases")
        g = regular(a, d, count)
        h = regular(b, d, count)
        kinds = check_deck(g, h, r)
        print(f"n={len(g)} R={r} d={d} chain={count} equal decks of {kinds} types")


def test_lower_subdivision():
    """Compare induced ball decks for two distinct cubic cores before and after padding."""
    from collections import Counter


    def core(heawood):
        edges = []
        for i in range(7):
            if heawood:
                edges.extend((i, 7+(i+j)%7) for j in (0, 1, 3))
            else:
                edges.extend([(i,(i+1)%7), (i+7,7+(i+2)%7), (i,i+7)])
        return edges


    def subdivide(edges, padding):
        adj = [[] for _ in range(14)]
        for i, (x, y) in enumerate(edges):
            for _ in range(4 + (padding if i == 0 else 0)):
                a = len(adj)
                adj.append([x])
                adj[x].append(a)
                x = a
            adj[y].append(x)
            adj[x].append(y)
        return adj


    def deck(adj, radius):
        def ball(root):
            visited = {root}

            def encode(x, parent, depth):
                children = []
                if depth:
                    for y in adj[x]:
                        if y != parent:
                            if y in visited:
                                raise AssertionError("cycle inside the ball")
                            visited.add(y)
                            children.append(encode(y, x, depth-1))
                return tuple(sorted(children))
            code = encode(root, None, radius)
            if sum(y in visited for x in visited for y in adj[x]) != 2*(len(visited)-1):
                raise AssertionError("extra edge in the induced ball")
            return code
        return Counter(ball(x) for x in range(len(adj)))






    def tail(flag, count):
        original = subdivide(core(flag), 0)
        adj = [set(row) for row in original]
        endpoint = 14
        for _ in range(count):
            v = len(adj)
            adj.append({endpoint})
            adj[endpoint].add(v)
            endpoint = v
        if max(map(len, adj)) > 3:
            raise AssertionError("maximum degree")
        peeled = [set(row) for row in adj]
        while True:
            leaves = [i for i, row in enumerate(peeled) if len(row) == 1]
            if not leaves:
                break
            for i in leaves:
                j = peeled[i].pop()
                peeled[j].remove(i)
        if [row for row in peeled if row] != [set(row) for row in original]:
            raise AssertionError("recovery by leaf removal")
        return adj

    # The first graph is bipartite. The other contains the 5-cycle
    # 0,1,2,9,7,0, so suppressing degree-two vertices gives distinct graphs.
    for pad in (0, 1, 17):
        a, b = [subdivide(core(flag), pad) for flag in (True, False)]
        for r in (2, 5):
            if deck(a, r) != deck(b, r):
                raise AssertionError("different rooted-ball multisets")
            print(f"n={len(a)} R={r} padding={pad} equal decks")


    for count in (0, 1, 17):
        a, b = [tail(flag, count) for flag in (True, False)]
        for r in (2, 5):
            if deck(a, r) != deck(b, r):
                raise AssertionError("different rooted-ball multisets")
            print(f"n={len(a)} R={r} tail={count} equal decks")


def test_lower_word():
    """Check reduced words in the integral three-reflection model."""


    def reflect(v, c):
        z = 2*(v[(c+1) % 3] + v[(c+2) % 3]) - v[c]
        return v[:c] + (z,) + v[c+1:]


    def verify(t):
        modulus = 4**t + 1
        seed = (1, 1, 1)
        seen = {seed}
        layer = [(seed, None)]
        for r in range(1, t+1):
            following = []
            for v, last in layer:
                for c in range(3):
                    if c == last:
                        continue
                    w = reflect(v, c)
                    if not (min(w) > 0 and max(w) == w[c] > max(v) and max(w) <= 4**r):
                        raise AssertionError("growth")
                    if reflect(w, c) != v:
                        raise AssertionError("involution")
                    residue = tuple(i % modulus for i in w)
                    if residue in seen:
                        raise AssertionError("collision")
                    seen.add(residue)
                    following.append((w, c))
            layer = following
        if len(seen) != 3*(2**t-1)+1:
            raise AssertionError("number of reduced words")
        print(f"radius={t} modulus={modulus} distinct={len(seen)}")

    verify(12)


def test_extra():
    """Check the growth, trimming and sign-change arguments directly."""
    from itertools import combinations, product


    def require(condition, message):
        if not condition:
            raise AssertionError(message)


    def adjacency(n, edges):
        graph = [set() for _ in range(n)]
        for u, v in edges:
            graph[u].add(v)
            graph[v].add(u)
        return graph


    def distances(graph, root, allowed):
        distance = {root: 0}
        queue = [root]
        for v in queue:
            for u in graph[v] & allowed:
                if u not in distance:
                    queue.append(u)
                    distance[u] = distance[v] + 1
        return distance


    def ball(distance, radius):
        return {x for x in distance if distance[x] <= radius}


    def growth(graph, edges, dist, radius):
        n = len(graph)
        a = min(k for k in range(1, n+1) if k**radius >= n)
        charts = []
        names = []
        for x in range(n):
            vertices = sorted(ball(dist[x], radius), reverse=True)
            names.append({y: i for i, y in enumerate(vertices)})
            charts.append([{names[x][z] for z in graph[y] & set(vertices)}
                           for y in vertices])
        remaining = set(range(n))
        records = []
        while remaining:
            x = min(remaining)
            d = distances(graph, x, remaining)
            t = next(j for j in range(radius)
                     if len(ball(d, j+1)) <= a*len(ball(d, j)))
            records.extend((x, y, x, names[x][y]) for y in ball(d, t+1))
            remaining -= ball(d, t)
        require(len(records) <= a*n, "growth budget")
        recovered = {(y, z) for x, y, i, j in records
                     for w, z, k, l in records
                     if x == w and y < z and i == k and l in charts[i][j]}
        require(recovered == edges, "induced fragment decoder")


    def trim(graph, dist):
        trials = 0
        vertices = range(len(graph))
        for weights in ((1, 1, 1), (5, 9, 5)):
            def medians(triple):
                a, b, c = triple
                costs = [weights[0]*d[a]+weights[1]*d[b]+weights[2]*d[c]
                         for d in dist]
                minimum = min(costs)
                return {u for u in vertices if costs[u] == minimum}

            for terminals in product(vertices, repeat=3):
                old = medians(terminals)
                for x in old:
                    choices = [(x,) if x == y else
                               tuple(z for z in graph[x] if dist[y][z]+1 == dist[y][x])
                               for y in terminals]
                    for new in product(*choices):
                        require({x} <= medians(new) <= old, "weighted trimming")
                        trials += 1
        return trials


    def test_connected():
        count = cases = trims = 0
        for n in range(1, 6):
            vertices = set(range(n))
            pairs = list(combinations(range(n), 2))
            for mask in range(1 << len(pairs)):
                edges = {pair for i, pair in enumerate(pairs) if (mask >> i) & 1}
                graph = adjacency(n, edges)
                dist = [distances(graph, x, vertices) for x in range(n)]
                if len(dist[0]) != n:
                    continue
                count += 1
                for radius in range(1, n+1):
                    growth(graph, edges, dist, radius)
                    cases += 1
                trims += trim(graph, dist)
        print("Connected graphs", count, "growth trials", cases, "trimming trials", trims)


    def test_signs():
        trials = 0
        for v, padding in product((6, 8), (1, 2)):
            radius = v//2-1
            n = 2*v+padding
            vertices = set(range(n))

            def lift(sign):
                edges = {(2*x+i, 2*((x+1) % v)+(i ^ sign[x]))
                         for x in range(v) for i in range(2)}
                edges.update(product(range(2*v, n), (0, 1)))
                return adjacency(n, edges)

            zero = lift([0]*v)
            reference = [ball(distances(zero, x, vertices), radius) for x in vertices]
            seen = set()
            for sign in product((0, 1), repeat=v):
                graph = lift(sign)
                seen.add(tuple(map(frozenset, graph)))
                require(len(distances(graph, 0, vertices)) == n, "lift disconnected")
                for root in vertices:
                    x = root//2 if root < 2*v else 0
                    parity = {x: 0}
                    for j in range(radius):
                        y, z = (x+j) % v, (x-j-1) % v
                        parity[(y+1) % v] = parity[y] ^ sign[y]
                        parity[z] = parity[(z+1) % v] ^ sign[z]
                    reached = ball(distances(graph, root, vertices), radius)
                    phi = {y: (y ^ parity[y//2] if y < 2*v else y) for y in reached}
                    require(phi[root] == root and set(phi.values()) == reference[root],
                            "lift ball vertex set")
                    require(all({phi[z] for z in graph[y] & reached}
                                == zero[phi[y]] & reference[root] for y in reached),
                            "lift induced adjacency")
                    trials += 1
            require(len(seen) == 2**v, "different signings")
        print("Rooted lift comparisons", trials)

    test_connected()
    test_signs()


if __name__ == "__main__":
    test_upper()
    test_minor()
    test_lower()
    test_lower_subdivision()
    test_lower_word()
    test_extra()
