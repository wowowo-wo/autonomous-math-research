"""Build the 274-vertex conflict graph and check integer upper witnesses."""
from itertools import combinations


# Lowercase means inverse. The leftmost entry acts first.
SQUARES = ((0, "I"), (1, "I"), (2, "I"), (3, "I"),
           (0, "A"), (1, "A"), (2, "a"), (1, "B"), (3, "b"),
           (1, "C"), (3, "c"), (0, "D"), (2, "d"))
TESTS = ("IIII", "AAdI", "ACdc", "DBdb", "ABab",
         "AIaI", "IAaI", "IBIb", "ICIc", "DIdI")
LABELS = ((1, 1), (-1, 1), (1, -1), (-1, -1))


def graph():
    """Construct H from sign conflicts, independently of the coordinates."""
    edges, squares, marked, tests = set(), {}, {}, {}
    for i, name in SQUARES:
        vertices = {}
        for line in ("r0", "r1", "r2", "c0", "c1", "c2"):
            parity = -1 if line == "c2" else 1
            for j, (s, t) in enumerate(LABELS):
                if line == "r0":
                    v = (i + j) % 4
                else:
                    v = 4 + len(squares)
                    squares[v] = i, name, line, s, t
                vertices[line, (s, t, parity * s * t)] = v
                if line == "c1" and s == 1:
                    marked[i, name, t] = v
        # All rows precede all columns in the insertion order.
        for ((a, x), u), ((b, y), v) in combinations(vertices.items(), 2):
            if a == b or (a[0] == "r" and b[0] == "c" and x[int(b[1])] != y[int(a[1])]):
                edges.add(tuple(sorted((u, v))))
    for word in TESTS:
        v = 4 + len(squares) + len(tests)
        tests[v] = word
        for i, name in enumerate(word):
            # The last factor of the fifth test is -B^{-1}.
            sign = -1 if word == "ABab" and i == 3 else 1
            edges.add((marked[i, name, sign], v))
    neighbors = [set() for _ in range(4 + len(squares) + len(tests))]
    assert (len(neighbors), len(edges)) == (274, 1372)
    for u, v in edges:
        assert u < v
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors, squares, tests


def contains_clique(neighbors, candidates, size):
    if size == 0:
        return True
    while len(candidates) >= size:
        v = candidates.pop()
        if contains_clique(neighbors, candidates & neighbors[v], size - 1):
            return True
    return False


def operators(d):
    """Images of the basis vectors, using signed one-based indices."""
    identity = list(range(1, d + 1))
    m = d - d % 2
    a = identity[1:m] + [1] + identity[m:] if m else identity
    b = [j if j % 2 else -j for j in identity]
    c = identity[:m:2] + identity[1:m:2] + identity[m:]
    maps = {"I": identity, "A": a, "B": b, "C": c, "D": [a[j - 1] for j in a]}
    for letter in "ABCD":
        inverse = [0] * d
        for j, target in enumerate(maps[letter], 1):
            inverse[abs(target) - 1] = j if target > 0 else -j
        maps[letter.lower()] = inverse
    assert all(sorted(map(abs, op)) == identity for op in maps.values())
    return maps


def check_words(maps, d):
    identity = maps["I"]
    for word in TESTS:
        result = identity
        for letter in word:
            op = maps[letter]
            result = [op[j - 1] if j > 0 else -op[-j - 1] for j in result]
        if word == "ABab":
            result = [-j for j in result]
        if word == "ACdc" and d > 1:
            assert sorted(result) == identity
            assert sum(a != b for a, b in zip(result, identity)) == 2
        elif word == "ABab" and d % 2:
            assert result == identity[:-1] + [-d]
        else:
            assert result == identity


def vector(entries):
    """Pack a vector with coefficients 0, 1, -1 as support and negative bits."""
    support = negative = 0
    for x in entries:
        bit = 1 << (abs(x) - 1)
        assert not support & bit
        support |= bit
        if x < 0:
            negative |= bit
    return support, negative


def dot(x, y):
    common = x[0] & y[0]
    opposite = common & (x[1] ^ y[1])
    return common.bit_count() - 2 * opposite.bit_count()


def square_plane(d, maps, i, name, line, s, t):
    # Joint eigenvectors in the order (++), (-+), (+-), (--).
    weights = {
        "r1": (1, t, s, s * t),
        "r2": (1, t, s, -s * t),
        "c0": (1, 0, t, 0) if s == 1 else (0, 1, 0, t),
        "c1": (1, t, 0, 0) if s == 1 else (0, 0, 1, t),
        "c2": (1, 0, 0, t) if s == 1 else (0, 1, t, 0),
    }[line]
    plane = []
    for j in range(d):
        entries = []
        for k, w in enumerate(weights):
            if w:
                # Change the target basis by -T, leaving the other axes fixed.
                x = -maps[name][j] if k == 1 else j + 1
                index = ((i + k) % 4) * d + abs(x)
                entries.append(w * (index if x > 0 else -index))
        plane.append(vector(entries))
    return plane


def test_plane(d, planes, neighbors):
    """Solve for common normals using the four adjacent planes."""
    relations = [[] for _ in range(4 * d)]
    assert len(neighbors) == 4
    for v in neighbors:
        for support, negative in planes[v]:
            assert support.bit_count() == 2
            i = (support & -support).bit_length() - 1
            j = support.bit_length() - 1
            sign = 1 if negative.bit_count() == 1 else -1
            relations[i].append((j, sign))
            relations[j].append((i, sign))

    # The equations x_j = sign * x_i leave one free coordinate per
    # consistent component. A sign contradiction forces the component to zero.
    signs = [0] * (4 * d)
    plane = []
    for root in range(4 * d):
        if signs[root]:
            continue
        signs[root] = 1
        stack, entries = [root], []
        consistent = True
        while stack:
            i = stack.pop()
            entries.append((i + 1) * signs[i])
            for j, sign in relations[i]:
                if not signs[j]:
                    signs[j] = sign * signs[i]
                    stack.append(j)
                elif signs[j] != sign * signs[i]:
                    consistent = False
        if consistent:
            plane.append(vector(entries))
    assert len(plane) in (d - 1, d)
    if len(plane) == d - 1:
        plane.append(vector([4 * d + 1]))
    return plane


def check(d, neighbors, squares, tests):
    maps = operators(d)
    check_words(maps, d)
    planes = {i: [vector([i * d + j]) for j in range(1, d + 1)] for i in range(4)}
    for v, label in squares.items():
        planes[v] = square_plane(d, maps, *label)
    for v in tests:
        planes[v] = test_plane(d, planes, neighbors[v])
    extra = {tests[v] for v in tests if any(mask >> (4 * d) for mask, _ in planes[v])}
    expected = {"ACdc"} if d > 1 else set()
    if d % 2:
        expected.add("ABab")
    assert extra == expected

    assert set(planes) == set(range(len(neighbors)))
    for v, plane in planes.items():
        assert len(plane) == d
        assert all(x[0].bit_length() <= 4 * d + 1 for x in plane)
        assert all(dot(x, x) in (1, 2, 4, 8) for x in plane)
        assert all(dot(x, y) == 0 for x, y in combinations(plane, 2))
        for u in neighbors[v]:
            if u < v:
                assert all(dot(x, y) == 0 for x in plane for y in planes[u])


def main():
    neighbors, squares, tests = graph()
    assert all(v in neighbors[u] for u, v in combinations(range(4), 2))
    assert not contains_clique(neighbors, set(range(len(neighbors))), 5)
    for d in range(1, 9):
        check(d, neighbors, squares, tests)
    print("274 vertices, 1372 conflicts, clique number 4, upper witnesses for d=1..8 checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    main()
