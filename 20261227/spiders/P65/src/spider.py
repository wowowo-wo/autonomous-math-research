"""Exact cooling number on an explicitly given spider. Standard Python 3."""
from itertools import combinations_with_replacement, product
from functools import lru_cache
import sys


def pack(lengths, tracks, e):
    # tracks contain actual ranks after removing reserved positions.
    stop = tuple(map(len, tracks))
    if sum(stop) == 0:
        return True
    if not lengths or any(t and t[-1]+e > lengths[-1] for t in tracks):
        return False

    def gaps(p, end):
        result = []
        for t, i, j in zip(tracks, p, end):
            while i < j:
                first = i
                i += 1
                while i < j and t[i] == t[i-1]+1:
                    i += 1
                result.append((t[first]-1, t[i-1]))
        return tuple(result)

    def blocks(t, start):
        for i in range(start, len(t)):
            for j in range(i+1, len(t)+1):
                if t[j-1]-t[i] != j-i-1:
                    break
                if 2*t[j-1]-(t[i]-1) > lengths[-1]:
                    break
                yield i, j, t[i]-1, t[j-1]

    @lru_cache(None)
    def boundaries(p):
        A, B = tracks
        result = []
        for i, j, x, X in blocks(A,p[0]):
            for k, l, y, Y in blocks(B,p[1]):
                w = 2*(X+Y)-x-y+min(X,Y)-2+2*e
                if w <= lengths[-1]:
                    result.append(((j,l), (gaps(p,(i,k)),w)))
        return result

    # Q contains incomplete groups, each represented by remaining intervals
    # and the required length of its unfilled split (0 if none).
    # p points just after the last guessed split; None means tail declared.
    @lru_cache(None)
    def step(idx, p, Q):
        if not Q and (p is None or p == stop):
            return True
        if idx == len(lengths):
            return False
        if sum(len(g)+int(w>0) for g,w in Q) > len(lengths)-idx:
            return False
        L = lengths[idx]
        for k,(g,w) in enumerate(Q):
            def fill(f,c):
                mid = ((f,c),) if f or c else ()
                return step(idx+1,p,Q[:k]+mid+Q[k+1:])
            if w and w <= L and fill(g,0):
                return True
            for i,(x,y) in enumerate(g):
                z = min(y,(x+L+1-e)//2)
                if z > x:
                    new = () if z == y else ((z,y),)
                    if fill(g[:i]+new+g[i+1:],w):
                        return True
        if p is not None and len(Q)<4:
            if step(idx,None,Q+((gaps(p,stop),0),)):
                return True
            for nxt,group in boundaries(p):
                if step(idx,nxt,Q+(group,)):
                    return True
        return step(idx+1,p,Q)

    answer = step(0,(0,0),())
    step.cache_clear()
    return answer


def cut(row):
    yield (),row
    for i in range(len(row)):
        for j in range(i+1,len(row)+1):
            if row[j-1][0]-row[i][0] != j-i-1:
                break
            yield row[i:j],row[:i]+row[j:]


def feasible(arms,T):
    arms=tuple(sorted(arms))
    if T<=1:
        return True
    if T>1+sum(arms[-2:]):
        return False
    sys.setrecursionlimit(max(sys.getrecursionlimit(),30*len(arms)+200))
    h=T-1

    @lru_cache(None)
    def regular(L,A,B,e):
        return pack(L,(A,B),e)

    def markers(L,A,B,items,f,e):
        if not items:
            return regular(L,tuple(i for i,t in A),tuple(i for i,t in B),e)
        length,mult=items[0]
        for a,left in cut(A):
            for b,right in cut(B):
                times=[t for i,t in a+b]+[h]*mult
                lo,hi=min(times),max(times)
                if hi-lo+len(times)-1+min(f(lo),f(hi))<=length:
                    if markers(L,left,right,items[1:],f,e):
                        return True
        return False

    def test(c,q):
        if c:
            f=lambda t: abs(t-c)+1
            e=1
            axis=lambda t:int(t>c)
        else:
            f=lambda t:max(q-t,t-q+1)
            e=int(q==h+1)
            axis=lambda t:int(t>=q)
        A,B=(tuple(sorted((f(t)-e,t) for t in range(1,h) if t!=c and axis(t)==k))
             for k in (0,1))
        special=set()
        for ids in combinations_with_replacement(range(len(arms)),2-int(c==h)):
            L=tuple(l for j,l in enumerate(arms) if j not in ids)
            items=tuple((arms[j],ids.count(j)) for j in sorted(set(ids)))
            if items in special:
                continue
            special.add(items)
            if markers(L,A,B,items,f,e):
                return True
        return False

    ans=any(test(0,q) for q in range(2,h+2)) or any(test(c,0) for c in range(1,h+1))
    regular.cache_clear()
    return ans


def cooling(arms):
    assert len(arms)>=2 and min(arms)>=1
    a,b=1,2+sum(sorted(arms)[-2:])
    while a+1<b:
        m=(a+b)//2
        if feasible(arms,m):
            a=m
        else:
            b=m
    return a


if __name__=="__main__":
    arms=list(map(int,sys.argv[1:])) or [2,5,5,5]
    print(arms,cooling(arms))
