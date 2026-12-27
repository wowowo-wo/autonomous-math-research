import eca57 as e
import random
from collections import Counter
from itertools import permutations,product
random.seed(72)

def step(x,n,S):
    y=x
    for i in S:
        h=sum(((x>>((i+1-j)%n))&1)<<j for j in range(3))
        y=(y&~(1<<i))|((57>>h&1)<<i)
    return y

def table(n,W):
    r=list(range(1<<n))
    cache={}
    for w in W:
        assert sorted(i for S in w for i in S)==list(range(n))
        if w not in cache:
            z=list(range(1<<n))
            for S in w:z=[step(x,n,S) for x in z]
            cache[w]=z
        r=[cache[w][i] for i in r]
    return r

for n in range(3,12):
    for k in set([n,n-1,n-2]):
        if k<2 or k>=10:continue
        c=Counter(step(x,n,range(k)) for x in range(1<<n))
        p=sum(z//2 for z in c.values())
        if n==3:assert p==0
        else:assert p>=1<<(n-3)
        print(n,k,p)
used=set()
for i in range(5):
    for x in range(1024):
        y=x^(12<<i)
        if (x>>i)&51==17 and x not in used and y not in used:
            assert step(x,10,range(10))==step(y,10,range(10))
            used.update([x,y])
assert len(used)==282
print('matching',len(used)//2)

def gate(x,g):
    return x^(int(all(x>>i&1 for i in g[:-1]))<<g[-1])
for n in [4,5,6]:
    for g in [(1,),(2,1),(0,1),(0,3,1),(2,1,0)]+([(0,1,2,3)] if n>4 else []):
        assert table(n,e.emit(n,g))==[gate(i,g) for i in range(1<<n)]
for n in range(4,9):
    I=list(range(1<<n))
    for _ in range(30):
        p=I.copy()
        random.shuffle(p)
        if e.odd(p):p[0],p[1]=p[1],p[0]
        x=I.copy()
        for g in e.gates(n,p):x=[gate(i,g) for i in x]
        assert x==p
        f=[random.randrange(len(I)//2) for i in I]
        x=I.copy()
        for w in e.plan(f):
            if isinstance(w[0],tuple):w=table(n,[w])
            else:assert not e.odd(w)
            x=[w[i] for i in x]
        assert x==f
print('gates and plans OK')
assert len(e.small())==40320
for f in [list(range(1,8))+[0],[1,2,0]+list(range(3,16)),[(i>>2)*(i&3) for i in range(16)]]:
    n=len(f).bit_length()-1
    print(f,sum(1 for _ in e.compile57(f)),flush=True)
    assert table(n,e.compile57(f))==f
print('OK')
