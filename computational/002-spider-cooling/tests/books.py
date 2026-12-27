"""Compare the two capacity frontiers for each fixed Book, before any DP."""
from itertools import product


def minimal(vectors):
    out = set()
    for v in sorted(vectors, key=sum):
        if not any(all(x <= y for x, y in zip(w, v)) for w in out):
            out.add(v)
    return out


def check(d, h, c, e, x, y):
    u = 2*c+1-e
    left = list(reversed(range(c+1-e)))
    right = list(range(c+1, h))
    arms = range(1, d+1)
    floor = lambda t: abs(2*t-u)//2+1
    direct, packed = set(), set()
    for word in product(arms, repeat=len(left)+len(right)):
        cols = word[:len(left)], word[len(left):]
        timed = list(zip(left+right+[h,h], word+(x,y)))
        needs, prices = [], []
        for a in arms:
            times = [t for t, i in timed if i == a]
            if times:
                lo, hi = min(times), max(times)
                needs.append(hi-lo+len(times)-1+min(floor(lo), floor(hi)))
            else:
                needs.append(0)
        direct.add(tuple(needs))
        for a in arms:
            L, R = [[i+1 for i, z in enumerate(col) if z == a] for col in cols]
            if any(row and row[-1]-row[0]+1 != len(row) for row in (L,R)):
                break
            k = (x,y).count(a)
            if k and L:
                t = c+1-e-L[-1]
                price = h-t+len(L)+len(R)+k-1+min(floor(t),floor(h))
            elif k:
                price = floor(h)+len(R)+k-1
            elif L and R:
                price = L[-1]+R[-1]+len(L)+len(R)+min(L[-1],R[-1])-2+2*e
            elif L or R:
                price = (L or R)[-1]+len(L or R)-1+e
            else:
                price = 0
            prices.append(price)
        else:
            assert prices == needs, (c,e,h,x,y,word,prices,needs)
            packed.add(tuple(prices))
    assert minimal(direct) == minimal(packed), (d,h,c,e,x,y)
    return d**(len(left)+len(right))


if __name__ == "__main__":
    books = words = 0
    for d, h in product(range(1,4),range(1,7)):
        for c,e,x,y in product(range(h+1),range(2),range(d+1),range(d+1)):
            if c+1-e>h or x==y==0 or (0 in (x,y) and (c,e)!=(h,1)):
                continue
            words += check(d,h,c,e,x,y)
            books += 1
    print(books, "books,", words, "allocations PASS")

