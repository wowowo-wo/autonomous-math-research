"""Exhaust small patrol words and test the visible-game fixed point."""
from itertools import product


def device(paths):
    # Edge words use signed edge labels, with negation for reversal.
    q = ()
    suffixes = []
    for path in paths:
        e = path + tuple(-x for x in reversed(path))
        suffixes.append((e, q))
        q = q + e + e + q
    for path, (e, a2) in zip(paths, suffixes):
        i = len(q) - len(a2) // 2
        j = i - len(a2) // 2 - len(e)
        # Replay actual unit index increments through the two turns.
        obs = []
        pos = 0
        for stop in (i, j, len(q)):
            while pos != stop:
                if pos < stop:
                    obs.append(q[pos])
                    pos += 1
                else:
                    pos -= 1
                    obs.append(-q[pos])
        n = len(q)
        assert j >= 0 and pos == n and len(obs) <= 2 * n
        assert tuple(obs[:n]) == q
        assert tuple(obs[n:n + len(path)]) == path


def full(n, edges, radius):
    adj = [{v} for v in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    states = set(product(range(n), repeat=2))
    caught = {(v, v) for v in range(n)}
    for _ in range(radius):
        caught = {(c, s) for c, r in caught for s in adj[r]}
    win = caught.copy()
    while True:
        change = {(c, r) for c, r in states - win
                  if any((y, r) in caught or all((y, s) in win for s in adj[r])
                         for y in adj[c])}
        if not change:
            return any(all((c, r) in win for r in range(n)) for c in range(n))
        win.update(change)


def main():
    words = [(1,), (2,), (1, 3), (1, 3, -3), (2, 4, 5)]
    count = 0
    for m in range(1, 6):
        for walks in product(words, repeat=m):
            device(walks)
            count += 1
    trees = 0
    for n in range(1, 8):
        for parents in product(*(range(i) for i in range(1, n))):
            assert full(n, enumerate(parents, 1), 0)
            trees += 1
    for n in range(3, 11):
        cycle = [(i, (i + 1) % n) for i in range(n)]
        for radius in range(n // 2 + 1):
            assert full(n, cycle, radius) == (radius >= n // 2 - 1)
    print(f"Passed {count} word lists, {trees} increasing trees and cycles C3 to C10.")


if __name__ == "__main__":
    main()
