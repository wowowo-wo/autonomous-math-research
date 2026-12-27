"""Small instances checked by direct propagation, with no imports from the Lean project."""
from functools import lru_cache
from itertools import combinations


def graph(n, edges):
    rows = [0] * n
    for a, b in edges:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return tuple(rows)


def path(n, cycle=False):
    return graph(n, [(i, (i + 1) % n) for i in range(n if cycle else n - 1)])


def graphs(n):
    edges = list(combinations(range(n), 2))
    for z in range(1 << len(edges)):
        yield graph(n, (e for i, e in enumerate(edges) if (z >> i) & 1))


def connected(g):
    seen = {0}
    todo = [0]
    while todo:
        for u in bits(g[todo.pop()]):
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return len(seen) == len(g)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def product(g, h):
    w = len(h)
    rows = []
    for i, neighbours in enumerate(g):
        external = sum(((1 << w) - 1) << (w * j) for j in bits(neighbours))
        rows.extend(external | (internal << (w * i)) for internal in h)
    return tuple(rows)


def cooling(g):
    full = (1 << len(g)) - 1

    @lru_cache(None)
    def remaining(cold):
        if cold == full:
            return 0
        after = cold
        for i in bits(cold):
            after |= g[i]
        if after == full:  # final spreading round
            return 1
        return 1 + max(remaining(after | (1 << u)) for u in bits(full ^ after))

    result = remaining(0)
    remaining.cache_clear()
    return result


def category(h):
    return 0 if len(h) == 1 else 1 + min(2, len(h) - 1 - min(x.bit_count() for x in h))


def formula(n, cycle, t):
    if cycle:
        return (n + 4 + t) // 3 - ((n, t) in [(3, 2), (5, 3)])
    return (n + 2 + t) // 2 - ((n, t) in [(2, 2), (3, 3)])


def construction(m, tree):
    # m edges on the spine, with the initial extra vertices described in the paper.
    edges = [(i, i + 1) for i in range(m)]
    leaves = set()
    n = m + 1

    def attach(i, triangle=False):
        nonlocal n
        edges.append((i, n))
        if triangle:
            edges.append((i - 1, n))
        else:
            leaves.add(i)
        n += 1

    if tree:
        for i in range(3, m - 1, 2):
            attach(i)
    else:
        a, r = divmod(m, 3)
        word = 'DS' * a + ['', 'S', 'D'][r]
        start = 3
        for letter in word[1:-1]:
            attach(start, letter == 'S')
            start += 1 + (letter == 'D')
    yield graph(n, edges)
    for i in range(1, m):
        if i not in leaves:
            attach(i)
            yield graph(n, edges)


def check():
    if not __debug__:
        raise RuntimeError("Run without -O")
    factors = [h for n in range(1, 5) for h in graphs(n)]
    count = 0
    for cyc in (False, True):
        for n in range(2 + cyc, 9):
            for h in factors:
                actual = cooling(product(path(n, cyc), h))
                assert actual == formula(n, cyc, category(h)), (n, cyc, h, actual)
                count += 1
    print("Path and cycle products", count, flush=True)
    count = 0
    observed = set()
    for n in range(2, 6):
        for g in graphs(n):
            if not connected(g):
                continue
            tf = not any(g[i] & g[j] for i in range(n) for j in bits(g[i]))
            base = cooling(g)
            for h in (path(1), path(2), path(4)):
                q = cooling(product(g, h))
                assert base <= q <= 3 * base // 2 + (base == 3)
                if tf:
                    assert q <= 4 * base // 3 + 1
                observed.add((base, q))
                count += 1
    assert {(3, 3), (3, 4), (3, 5)} <= observed
    print("Connected labelled bases times three factors", count, flush=True)
    count = 0
    for tree in (True, False):
        for m in range(3, 8):
            values = []
            for g in construction(m, tree):
                values.append(cooling(g))
                assert cooling(product(g, path(4))) == m + 1
                count += 1
            bound = (3 * m + 3) // 4 if tree else (2 * (m + 1) + 2) // 3
            assert values[0] <= bound and values[-1] == m + 1
            assert all(0 <= b - a <= 1 for a, b in zip(values, values[1:]))
    print("Construction and interpolation", count)


if __name__ == "__main__":
    check()
