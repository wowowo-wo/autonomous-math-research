"""Compare the two descriptions of the replacement graph using integer units."""

from collections import defaultdict, deque


def require(test, *details):
    if not test:
        raise AssertionError(details)


def offset(n, i, k):
    """TwinPattern.fork on the half of the fan starting at a terminal."""
    if n == 1:
        return 0
    half = n // 2
    sign = -1 if i < half else 1
    if k <= half:
        return sign * max(k - 1, 0)
    return sign * half + offset(half, i % half, k - half)


def coordinates(n):
    edges = set()
    for i in range(n):
        path = [(k, offset(n, i, min(k, 2*n-k))) for k in range(2*n+1)]
        edges.update(zip(path, path[1:]))
    edges.update(((n, i), (n, i+1)) for i in range(1-n, n-1))
    return edges


def dyadic(m):
    """Use interval centers and edge lengths, independently of offset."""
    n = 2**m
    left = {((0, 0), (1, 0))}
    for depth in range(1, m+1):
        length = n >> depth
        for parent in range(2**(depth-1)):
            center = (4*parent + 2)*length - n
            for sign in [-1, 1]:
                for t in range(length):
                    h = 1 + n - 2*length + t
                    u = center + sign*t
                    left.add(((h, u), (h+1, u+sign)))
    right = {((2*n-h2, v), (2*n-h1, u)) for (h1, u), (h2, v) in left}
    row = {((n, i), (n, i+1)) for i in range(1-n, n-1)}
    return left | right | row


def graph(edges):
    adj = defaultdict(set)
    sums = set()
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
        require(max(abs(a-b) for a, b in zip(x, y)) == 1, x, y)
        key = tuple(a+b for a, b in zip(x, y))
        require(key not in sums, "shared midpoint", x, y)
        sums.add(key)
    require(max(map(len, adj.values())) <= 4, "degree")
    return adj


def distances(adj, x):
    todo = deque([x])
    dist = {x: 0}
    while todo:
        u = todo.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u]+1
                todo.append(v)
    require(len(adj) == len(dist), "disconnected")
    return dist


def refine(old, factor, tile):
    before = graph(old)
    new = set()
    for x, y in old:
        def place(h, b):
            return tuple((factor-h)*a + h*c for a, c in zip(x, y)) + (b,)
        new.update((place(*u), place(*v)) for u, v in tile)
    after = graph(new)
    vertices = {u for e in tile for u in e}
    require(len(new) == len(old)*len(tile), "edge count")
    require(len(after) == len(before) + len(old)*(len(vertices)-2), "vertex count")
    images = {x: tuple(factor*a for a in x) + (0,) for x in before}
    for x, px in images.items():
        start = distances(before, x)
        finish = distances(after, px)
        for y, py in images.items():
            require(finish[py] == factor*start[y], "old distance", x, y)
    print(f"{len(after)} vertices, {len(new)} edges, {len(before)**2} ordered pairs")
    return new


def main():
    for m in range(1, 9):
        n = 2**m
        edges = coordinates(n)
        require(edges == dyadic(m), "dyadic model", m)
        require(len(edges) == 2*n*(m+1), m)
        graph(edges)
    print("Dyadic and coordinate edges agree for depths 1 to 8")
    initial = {((0,), (1,))}
    first = refine(initial, 16, coordinates(8))
    second = refine(first, 4, {((i, 0), (i+1, 0)) for i in range(4)})
    refine(second, 32, coordinates(16))


if __name__ == "__main__":
    main()
