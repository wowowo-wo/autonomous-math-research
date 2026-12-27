"""Finite cross-checks. Does not rely on Lean, reflection or the period lemma."""
if not __debug__:
    raise SystemExit("Assertions must be enabled")

def nullity(n):
    pivots = {}
    for i in range(n):
        for j in range(n):
            v = 0
            for a,b in ((i,j),(i+1,j),(i-1,j),(i,j+1),(i,j-1)):
                if 0 <= a < n and 0 <= b < n:
                    v ^= 1 << (a*n+b)
            while v:
                pivot = v.bit_length()-1
                if pivot not in pivots:
                    pivots[pivot] = v
                    break
                v ^= pivots[pivot]
    return n*n-len(pivots)

def check(n):
    odd = sum(1 << (j-1) for j in range(1,n+1) if j%2)
    thirds = sum(1 << (j-1) for j in range(1,n+1) if j%3)
    first = set()
    mask = (1<<n)-1
    for a in (0,1):
        for b in (0,1):
            rows = [0]+[(odd if a and i%3 else 0) ^ (thirds if b and i%2 else 0)
                         for i in range(1,n+1)]+[0]
            first.add(rows[1])
            for i in range(1,n+1):
                z = rows[i]
                assert (rows[i-1]^z^(z>>1)^(z<<1)^rows[i+1]) & mask == 0
    assert len(first)==4

for k in range(1,8):
    n = 2*3**k-1
    check(n)
    if k <= 3:
        assert nullity(n)==2
    print(n,"basis verified", "full rank check" if k <= 3 else "")

