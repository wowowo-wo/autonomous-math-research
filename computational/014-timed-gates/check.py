"""Replay every timed gate with full lattice dynamics and all square symmetries."""
from collections import Counter


# Each row lists missing grains, except that a period denotes zero height.
GATES = [
  {
    "key": "A",
    "ids": [
      99,
      103,
      227
    ],
    "t": 6,
    "n": [
      4,
      0
    ],
    "s": [
      1,
      6
    ],
    "w": [
      0,
      1
    ],
    "e": [
      6,
      5
    ],
    "diagram": [
      "....1..",
      "1...1..",
      ".1.11..",
      "..12...",
      "..21...",
      ".1..111",
      ".1....."
    ],
    "traces": {
      "A n": "40|41|32 42|23 33|24 34|15 45|16 55",
      "99 w": "01|12|23|34|45|55|65",
      "103 w": "01|12|23|32 34|33 41 42 45|24 55|15 65",
      "227 w": "01|12|23|34|33 45|24 32 55|15 42 65"
    }
  },
  {
    "key": "B",
    "ids": [
      163
    ],
    "t": 8,
    "n": [
      5,
      0
    ],
    "s": [
      2,
      8
    ],
    "w": [
      0,
      1
    ],
    "e": [
      6,
      7
    ],
    "diagram": [
      ".....1.",
      "11...1.",
      ".11..1.",
      "...1.1.",
      "...11..",
      "...12..",
      "..1..1.",
      "..1...1",
      "..1...."
    ],
    "traces": {
      "B n": "50|51|52|53|44|35|26 34|27 33 45|28 56",
      "B w": "01|12|11|22|33|34 44|35 45|26 56|27 67"
    }
  },
  {
    "key": "C",
    "ids": [
      115,
      119,
      243,
      247,
      255
    ],
    "t": 9,
    "n": [
      5,
      0
    ],
    "s": [
      2,
      9
    ],
    "w": [
      0,
      1
    ],
    "e": [
      7,
      5
    ],
    "diagram": [
      ".....1..",
      "111..11.",
      "..12.2..",
      "...31...",
      "...13...",
      "..1..111",
      "..1.....",
      "..1.....",
      "..1.....",
      "..1....."
    ],
    "traces": {
      "C n": "50|51 61|52|43|34|25|26|27|28|29",
      "C w": "01|11|21 22|32|43|33 34|25 44|26 55|27 65|28 75"
    }
  }
]

# Direction bits, in descending order.
STEPS = [(0,-1), (1,0), (0,1), (-1,0), (-1,-1), (1,-1), (1,1), (-1,1)]
BITS = {d: 128 >> i for i, d in enumerate(STEPS)}


def transform(p, symmetry):
    x, y = p
    if symmetry & 1:
        x, y = y, x
    return (-x if symmetry & 2 else x, -y if symmetry & 4 else y)


def trial(g, code, symmetry, vertical):
    def move(p):
        return transform(p, symmetry)

    directions = [move(d) for d in STEPS if code & BITS[d]]
    degree = len(directions)
    rows = g["diagram"]
    width, height = len(rows[0]), len(rows)
    assert all(len(row) == width for row in rows)
    assert g["t"] > 0
    assert g["n"][1] == 0 and g["s"][1] == height - 1
    assert g["w"][0] == 0 and g["e"][0] == width - 1
    assert all(0 < g[k][0] < width-1 for k in "ns")
    assert all(0 < g[k][1] < height-1 for k in "we")
    h = Counter()
    for y, row in enumerate(rows):
        for x, char in enumerate(row):
            value = 0 if char == "." else degree - int(char)
            assert 0 <= value < degree
            h[move((x, y))] = value
    if vertical:
        blocked = {move((x, y)) for x in (0, width-1) for y in range(height)}
        source, target = "n", "s"
    else:
        blocked = {move((x, y)) for x in range(width) for y in (0, height-1)}
        source, target = "w", "e"
    h[move(g[source])] += 1
    total = sum(h.values())
    label = (str(code) if g["key"] == "A" and not vertical else g["key"]) + " " + source
    trace = g["traces"][label].split("|")
    assert len(trace) == g["t"] + 1
    for time, entry in enumerate(trace):
        active = {p for p, value in h.items() if value >= degree}
        expected = {move((int(s[0]), int(s[1]))) for s in entry.split()}
        assert active == expected, (code, label, time, active, expected)
        assert active.isdisjoint(blocked)
        assert (move(g[target]) in active) == (time == g["t"])
        for x, y in active:
            h[x, y] -= degree
            for dx, dy in directions:
                h[x + dx, y + dy] += 1
        assert sum(h.values()) == total and min(h.values()) >= 0
    if code == 255 and not vertical:
        assert h[move(g["s"])] >= degree  # transverse output one step late
    return sum(BITS[d] for d in directions)


def main():
    yes = set()
    for g in GATES:
        for code in g["ids"]:
            for symmetry in range(8):
                for vertical in (True, False):
                    yes.add(trial(g, code, symmetry, vertical))
    south = [d for d in STEPS if 35 & BITS[d]]
    assert set(south) == {(-1, 1), (0, 1), (1, 1)}
    orbit = {sum(BITS[transform(d, s)] for d in south) for s in range(8)}
    assert orbit == {25, 35, 70, 140} and yes.isdisjoint(orbit)
    assert len(yes) == 45
    print("Passed 144 replays, 45 affirmative codes and the four symmetries of 35.")


if __name__ == "__main__":
    main()
