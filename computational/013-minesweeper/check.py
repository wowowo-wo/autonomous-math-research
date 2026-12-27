"""Independent small checks for Fours and Sevens (standard library only).
Optionally pass --certificate PATH/TO/R013Packed.lean for a local sample.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
import re

OFFSETS = set(product((-1, 0, 1), repeat=2)) - {(0, 0)}


def labels(mines, digit):
    counts = Counter((x + i, y + j) for x, y in mines for i, j in OFFSETS)
    return {p for p, count in counts.items() if count == digit} - mines


def minimum(k):
    a = 3*k + k % 2
    h = isqrt(a)
    extra = k % 2 and h*h == a and h % 6 == 4
    return 2*k + 2 + isqrt(4*a - 1) + int(extra)


def invert(limit):
    exceptions = {24*r*r + u*r + v for r in range(isqrt(limit // 24) + 1)
                  for u, v in [(36, 13), (44, 19)]}
    k = 0
    for n in range(1, limit + 1):
        while minimum(k + 1) <= n:
            k += 1
        value = (n + 1 - isqrt(6*n + 2)) // 2 - (n in exceptions)
        assert k == value, (n, k, value)


def tiles(k):
    """Yield (left, top, width, height), with downward y."""
    area = 3*k + k % 2
    h = isqrt(area)
    if k % 2 and h*h == area and h % 6 == 2:
        yield h - 2, 0, 2, 2
        for x in range(0, h - 2, 3):
            yield x, 0, 3, 2
        for x in range(0, h, 2):
            for y in range(2, h, 3):
                yield x, y, 2, 3
        return
    target = 6*((k + 1)//2)
    p = 1 + isqrt(4*target - 1)
    h, j = p//2, (p+1)//2
    if h == j and h % 6 == 3:
        strips = [2]*((h-3)//2) + [3]
        b = h
    else:
        delta = {0: 0, 1: 1, 4: 2, 2: 1}[h*j % 6]
        a, b = h-delta, j+delta
        if a % 2 == b % 3 == 0:
            strips = [2]*(a//2)
        elif a % 3 == b % 2 == 0:
            strips = [3]*(a//3)
        else:
            if b % 6:
                a, b = b, a
            strips = [3] + [2]*((a-3)//2)
    x = 0
    for i, w in enumerate(strips):
        height = 6//w
        start = 0
        if i == len(strips)-1:
            start = (sum(strips)*b - target)//w
            if k % 2:
                yield x, start + height - 2, 2, 2
                start += height
        for y in range(start, b, height):
            yield x, y, w, height
        x += w


def board(k):
    selected, empty = set(), set()
    for x, y, w, h in tiles(k):
        selected.add((x, y))
        if w == h:
            empty.add((x+1, y-1))
        else:
            selected.add((x+w-2, y+h-2))
    mines = {(x+i, y+j) for x, y in selected for i, j in OFFSETS}
    mines -= selected | empty
    assert len(selected) == k and len(mines) == minimum(k)
    assert labels(mines, 7) == selected


def sample(path):
    """Check all locally first mines and 4096 other windows drawn with replacement."""
    encoded = re.search(r'encoded : String := "([0-9 ]+)"', path.read_text(encoding='utf8'))
    table = {v//17: v % 17 - 8 for v in map(int, encoded[1].split())}
    assert len(table) == 5768 and 0 not in table
    rng = Random(13)
    for z in [4096 + (i << 13) for i in range(4096)] + [rng.randrange(1 << 25) for _ in range(4096)]:
        mines = {(i % 5, i//5) for i in range(25) if z >> i & 1}

        def transfer(dx, dy, swap):
            key = sum(1 << (i + 4*j) for i, j in product(range(4), range(5))
                      if ((j+dx, i+dy) if swap else (i+dx, j+dy)) in mines)
            return table.get(key, 0)

        divergence = (transfer(1, 0, False) - transfer(0, 0, False)
                      + transfer(0, 1, True) - transfer(0, 0, True))
        around = {(2+i, 2+j) for i, j in OFFSETS}
        charge = 8*(6 - len(around & labels(mines, 4))) if (2, 2) in mines else 0
        assert charge - divergence >= (22 if z % 8192 == 4096 else 0)
    print("Passed all 4096 first-mine windows and 4096 random draws.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path)
    args = parser.parse_args()
    for mines, sevens, w, h in [(10, 2, 4, 3), (27, 8, 7, 5)]:
        m = {(x, y) for x, y in product(range(w), range(h)) if x % 3 == 0 or y % 2 == 0}
        assert len(m) == mines and len(labels(m, 7)) == sevens
    invert(100000)
    for k in range(1, 513):
        board(k)
    for k in range(1, 21):
        m = {(x, y) for x, y in product(range(5*k), repeat=2) if (x+2*y) % 5 < 2}
        count = len(labels(m, 4))
        assert len(m) == 10*k*k and 15*k*k - 20*k <= count and 2*count < 3*len(m)
    print("Passed two example boards, 100000 inverse checks, 512 tilings and 20 periodic cutouts.")
    if args.certificate:
        sample(args.certificate)


if __name__ == '__main__':
    main()
