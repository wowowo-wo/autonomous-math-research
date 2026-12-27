"""Independent finite checks. Pass an optional path to the Lean forest certificates."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")

OFFSETS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def forests(path):
    """Read coordinate leaves and merge operations, without evaluating Lean code."""
    certs = {}
    source = path.read_text(encoding="utf-8-sig")
    for h, w, raw in re.findall(r'def f(\d+)_(\d+) : List Tree := \[(.*?)\]', source, re.S):
        h, w = int(h), int(w)
        tokens = re.findall(r'merge|seed|\d+', raw)
        used = set()
        index = 0

        def read():
            nonlocal index
            tok = tokens[index]
            index += 1
            if tok == 'seed':
                cell = (int(tokens[index]), int(tokens[index + 1]))
                index += 2
                assert cell not in used and cell[0] < w and cell[1] < h
                used.add(cell)
                return cell, 1
            assert tok == 'merge'
            (x, y), p = read()
            (u, v), q = read()
            assert (u - x, v - y) in OFFSETS and 0 < q <= p
            return (x, y), p + q

        sizes = []
        while index < len(tokens):
            sizes.append(read()[1])
        assert len(used) == sum(sizes) == h * w
        certs[h, w] = len(sizes)
    expected = {(5, w): (w+5)//6 for w in (5,7,8,9,10,11,12,18)}
    expected[9,16] = 5
    assert certs == expected
    print("Verified the nine upper-bound forests")


# Bit i represents (column, row) = divmod(i, 5).
BLOCK = range(60)
ALL = (1 << 60) - 1
NEIGHBORS = [[j for j in BLOCK if (j//5-i//5, j%5-i%5) in OFFSETS] for i in BLOCK]
CENTER = {27, 32}
STAR = set(NEIGHBORS[27] + NEIGHBORS[32])


@lru_cache(None)
def branch(i, m):
    if m == 1:
        return {1 << i}
    result = set()
    for b in range(1, 1 + m//2):
        for j in NEIGHBORS[i]:
            if j not in STAR:
                for x in branch(i, m-b):
                    for y in branch(j, b):
                        if x & y == 0:
                            result.add(x | y)
    return result


@lru_cache(None)
def half(i, m):
    partial = {1 << i}
    for b in (1, 2, 4, m-8):
        pieces = set().union(*(branch(j, b) for j in NEIGHBORS[i] if j not in CENTER))
        partial = {x | y for x in partial for y in pieces if x & y == 0}
    return partial


def separable(footprint):
    """Flood the free components. Dynamic programming chooses their colours."""
    free = ALL ^ footprint
    possible = {0}
    while free:
        bit = free & -free
        free ^= bit
        component = bit
        stack = [bit.bit_length() - 1]
        while stack:
            for j in NEIGHBORS[stack.pop()]:
                if free >> j & 1:
                    free ^= 1 << j
                    component |= 1 << j
                    stack.append(j)
        sizes = set()
        if component < 1 << 35:
            sizes.add(component.bit_count())
        if component % (1 << 25) == 0:
            sizes.add(0)
        possible = {x+y for x in possible for y in sizes}
    return any(13 <= x <= 47 - footprint.bit_count() for x in possible)


def cuts():
    seen = set()
    for a, b, count in [(15,16,5444), (16,15,5444), (16,16,23544)]:
        union = {x | y for x in half(27, a) for y in half(32, b) if x & y == 0}
        assert len(union) == count
        for t in union:
            assert t.bit_count() == a+b and separable(t)
        seen.update(union)
    assert len(seen) == 34172
    print("Verified separators for 34,172 distinct width-five footprints")


def budgets():
    """Test the arithmetic reduction for four vs. five directed stacks."""
    count = 0
    for x, d, y, e in product(range(4), repeat=4):
        if x+d+y+e > 3:
            continue
        for l, m, a in product(range(2*x+1), range(2*y+1), range(e+1)):
            edge = 32-3*d-x-l
            if edge+a < 32:
                continue
            if 60-6*d-3*l + m+5*e < 64:
                continue
            if 75-6*e-a-3*m + l+5*d < 64:
                continue
            assert d == 0 and e == 1 and m <= 1 and edge >= 31 and a <= 1
            count += 1
    assert count > 0
    print("Checked the width-nine directional budget inequalities")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        source = Path(sys.argv[1])
    else:
        source, = Path(__file__).resolve().parents[2].glob('lean/AutonomousMath/*/Bases.lean')
    forests(source)
    cuts()
    budgets()
