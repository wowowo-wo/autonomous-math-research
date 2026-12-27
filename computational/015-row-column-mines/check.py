"""Build one board per order and count the displayed clues directly."""
def check(n):
    p = n - 2
    r = (p + 1) // 2
    empty = {(n, i) for i in range(1, n + 1)} | {(i, n) for i in range(1, n + 1)}
    empty.add((p + 1, p + 1))
    empty.update((p, i) for i in range(1, p + 1))
    empty.update((i, i) for i in range(1, r + 1))
    for j in range(1, p // 2 + 1):
        empty.update((i, r + j) for i in range(j + 1, p - j + 1))
    rows, cols = [n] * (n + 1), [n] * (n + 1)
    for i, j in empty:
        rows[i] -= 1
        cols[j] -= 1
    assert {rows[i] + cols[j] for i, j in empty} == set(range(2*n - 3)), n


if __name__ == "__main__":
    for order in range(5, 151):
        check(order)
    print("Orders 5 through 150 passed")
