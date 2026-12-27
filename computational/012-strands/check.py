"""Independent finite checks for noncrossing stranded cellular automata."""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

ALPHABET = "EABCLR"
KIND = dict(zip(ALPHABET, "ESSSTT"))
BITS = tuple(a+b for a, b in product("SET", repeat=2))


def turns(r):
    return {b for i, b in enumerate(BITS) if (r >> i) & 1}


def table(rule, incoming_only=False):
    result = {}
    for x, y in product(ALPHABET, repeat=2):
        a, b = x in "BCR", y in "ACL"
        u = KIND[x] if a or not incoming_only else "E"
        v = KIND[y] if b or not incoming_only else "E"
        turn = u+v in rule
        # A dash rejects an attempted crossing.
        if a and b:
            z = "-" if turn else "C"
        elif a:
            z = "R" if turn else "A"
        elif b:
            z = "L" if turn else "B"
        else:
            z = "E"
        result[x, y] = z
    return result


def components(graph):
    """Return induced graphs of all cyclic strongly connected components."""
    incoming = {x: [] for x in graph}
    for u, edges in graph.items():
        for v in edges:
            incoming[v].append(u)
    order = []
    seen = set()
    for root in graph:
        if root in seen:
            continue
        stack = [(root, iter(graph[root]))]
        seen.add(root)
        while stack:
            u, edges = stack[-1]
            v = next(edges, None)
            if v is None:
                order.append(u)
                stack.pop()
            elif v not in seen:
                stack.append((v, iter(graph[v])))
                seen.add(v)
    while order:
        root = order.pop()
        if root not in seen:
            continue
        seen.remove(root)
        block = {root}
        queue = [root]
        for u in queue:
            for v in incoming[u]:
                if v in seen:
                    queue.append(v)
                    block.add(v)
                    seen.remove(v)
        if len(block) > 1 or root in graph[root]:
            yield {u: block.intersection(graph[u]) for u in block}


def positive(block, left):
    weight = {u: ((u[-1] == 'L') - (u[-1] == 'R')) * (1 if left else -1)
              for u in block}
    level = dict.fromkeys(block, 0)
    for _ in block:
        new = level.copy()
        for u, children in block.items():
            for v in children:
                new[v] = max(new[v], level[u] + weight[u])
        if level == new:
            assert all(level[v] >= level[u] + weight[u] for u in block for v in block[u])
            return False
        level = new
    return True


def step(w, local, shift, end):
    middle = ''.join(local[x, y] for x, y in zip(w, w[1:]))
    if '-' in middle:
        return set()
    if shift:
        return {local[x, w[0]] + middle for x in ALPHABET if local[x, w[0]] != '-'}
    return {middle + end} if end != '-' else set()


def edge_graph(rule, width):
    local = table(rule)
    vertices = set(ALPHABET) - {"E"}
    for size in range(1, width+1):
        graph = {u: vertices.intersection(step(u, local, u[-1] in "AL", local[u[-1], 'E']))
                 for u in vertices}
        blocks = list(components(graph))
        if size < width:
            vertices = {x + u for block in blocks for u in block for x in ALPHABET}
    return blocks


def screen():
    screens = [[], []]
    for r in range(512):
        rule = turns(r)
        if "SE" not in rule or rule.intersection({"EE", "ET", "TE"}):
            continue
        if any(any(w[-1] != 'L' for w in block) and positive(block, True)
               for block in edge_graph(rule, 4)):
            screens[0].append(r)
        if any(positive(block, False) for block in edge_graph({s[::-1] for s in rule}, 4)):
            screens[1].append(r)
    assert screens[0] == [14, 15, 78, 79, 259]
    assert screens[1] == [10, 14, 74, 75, 78, 330, 331]
    print("Width four, surviving both screens:", sorted(set.intersection(*map(set, screens))))


def two_inputs():
    # Item 24 of Renner's Theorem 6.5, encoded as trimmed rows.
    rows = ["BB", "AA", "LB", "BEA", "AL", "LL"]
    for clipped in (False, True):
        rules = []
        for r in range(512):
            if r & 16:
                continue
            local = table(turns(r), clipped)
            if all(''.join(local[x, y] for x, y in zip('E'+u, u+'E')).strip('E') == v
                   for u, v in zip(rows, rows[1:]+rows[:1])):
                rules.append(r)
        assert bool(rules) == (not clipped)
        print("Incoming only:", clipped, "rules for item 24:", rules)


def forced_column():
    boundary = ["ACELBBRB", "BRBEARRR", "RRRLEAAA", "EAACELBB",
                "LBBRBEAR", "EARRRLEA", "RLEAACEL"]
    rule = turns(78)
    assert rule == {s[::-1] for s in rule}
    blocks = edge_graph(rule, 8)
    assert len(blocks) == 59 and sum(map(len, blocks)) == 18324
    assert [b for b in blocks if positive(b, False)] == [
        {w: {boundary[(t+1) % 7]} for t, w in enumerate(boundary)}
    ]
    b = [w[0] for w in boundary]
    shift = [int(w[-1] in "AL") for w in boundary]
    assert shift == [0, 0, 1, 0, 0, 1, 1]
    local = table(rule)
    states = set(enumerate(b))
    sizes = []
    for depth in range(1, 17):
        vertices = {(t, x+w) for t, w in states for x in ALPHABET}
        graph = {}
        for t, w in vertices:
            s = (t+1) % 7
            cand = step(w, local, shift[t], b[s])
            graph[t, w] = {(s, z) for z in cand if (s, z) in vertices}
        states = {u for block in components(graph) for u in block}
        sizes.append(len(states))
    assert sizes == [12, 9, 10, 9, 8, 13, 11, 12, 9, 10, 8, 12, 8, 9, 12, 7]
    assert {t for t, w in states} == set(range(7))
    for t, w in sorted(states):
        assert w[0] == w[-1] == b[t]
        print(t, boundary[t], shift[t], w)
    print("Rule 78 forces the same moving column 16 cells to the left")


if __name__ == "__main__":
    two_inputs()
    screen()
    forced_column()
