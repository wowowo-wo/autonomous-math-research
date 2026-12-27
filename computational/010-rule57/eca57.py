"""Truth table in integer order, site 0 is the low bit. Gates list controls first."""
from itertools import permutations
from collections import deque
from functools import lru_cache
NOT='2121 3232 312123 123231 321213 321213 2121 312123 123231 3232 132321 132321 2121 321213'
CX='2121 1 3232 132321 312123 1 312123 2323 123231'

def layer(n,x,S):
    return x^sum(1<<i for i in S if x>>((i-1)%n)&1 or not x>>((i+1)%n)&1)

def local(n,t,word,sign=1):
    for w in word.split():
        p=[(t+sign*(int(c)-2))%n for c in w]
        if len(p)==1:
            yield from local(n,p[0],NOT)
        else:
            m=len(p)//2
            rest=sorted(set(range(n))-set(p))
            for order in (p[:m]+rest,rest[::-1]+p[m:]):
                yield tuple((i,) for i in order)

def near(n,c,t):
    if c==(t+1)%n:
        yield from local(n,t,CX)
    else:
        assert c==(t-1)%n
        yield from local(n,t,CX,-1)
        yield from local(n,t,NOT)

def swap(i,j):
    return [(i,j),(j,i),(i,j)]

def emit(n,g):
    *cs,t=g
    if not cs:
        yield from local(n,t,NOT)
    elif len(cs)==1:
        c,=cs
        step=1 if t>c else -1
        path=list(range(c,t,step))
        moves=[v for i,j in zip(path,path[1:]) for v in swap(i,j)]
        for i,j in moves+[(path[-1],t)]+moves[::-1]:
            yield from near(n,i,j)
    elif len(cs)==2:
        pos=list(range(n))
        moves=[]
        for bit,dst in zip(cs+[t],[0,3,1]):
            i=pos.index(bit)
            if i!=dst:
                moves+=swap(i,dst)
                pos[dst],pos[i]=pos[i],pos[dst]
        for v in moves:yield from emit(n,v)
        for _ in range(2):
            yield from local(n,2,'1212 '*3)
            yield from near(n,2,1)
        for v in reversed(moves):yield from emit(n,v)
    else:
        b=next(i for i in range(n) if i not in g)
        m=(len(cs)+1)//2
        for _ in range(2):
            yield from emit(n,(*cs[:m],b))
            yield from emit(n,(b,*cs[m:],t))

def triple(n,a,b,c):
    pre=[(i,) for i in range(n) if a>>i&1]
    x,y=b^a,c^a
    for j in range(2):
        v=x if j==0 else y
        k=next(i for i in range(j,n) if v>>i&1)
        for s,t in (swap(k,j) if k!=j else []):
            pre.append((s,t))
            x^=((x>>s)&1)<<t
            y^=((y>>s)&1)<<t
        for i in range(n):
            if i!=j and (x if j==0 else y)>>i&1:
                pre.append((j,i))
                x^=((x>>j)&1)<<i
                y^=((y>>j)&1)<<i
    assert (x,y)==(1,2)
    pre.extend((i,) for i in range(n))
    A=tuple(i for i in range(n) if i not in (0,2))+(0,)
    B=tuple(i for i in range(n) if i not in (1,3))+(1,)
    return pre+[B,A,B,A]+pre[::-1]

def cycles(p):
    seen=set()
    for i in range(len(p)):
        j=i
        while j not in seen:
            seen.add(j)
            if i!=j:yield (i,j)
            j=p[j]

def gates(n,p):
    it=cycles(p)
    for (a,b),(c,d) in zip(it,it):
        if a==c:
            yield from triple(n,a,b,d)
        else:
            yield from triple(n,a,b,c)
            yield from triple(n,c,a,d)

@lru_cache(None)
def small():
    I=tuple(range(8))
    edges=[]
    for p in permutations(range(3)):
        f=list(I)
        for i in p:f=[layer(3,x,[i]) for x in f]
        edges.append((f,tuple((i,) for i in p)))
    for i in range(3):
        pair=((i+1)%3,(i+2)%3)
        for w in [(pair,(i,)),((i,),pair)]:
            edges.append(([layer(3,layer(3,x,w[0]),w[1]) for x in I],w))
    paths={I:()}
    q=deque([I])
    while q:
        x=q.popleft()
        for f,w in edges:
            y=tuple(f[i] for i in x)
            if y not in paths:
                paths[y]=paths[x]+(w,)
                q.append(y)
    assert len(paths)==40320
    return paths

def odd(p):
    return len(list(cycles(p)))%2

def plan(f):
    N=len(f)
    n=N.bit_length()-1
    R=range(N)
    if n<3 or 1<<n!=N or any(type(x)!=int or x not in R for x in f):
        raise ValueError('invalid table')
    if len(set(f))==N:
        if n>3 and odd(f):raise ValueError('odd permutation')
        yield tuple(f)
        return
    if n==3:raise ValueError('nonpermutation')
    T=((1,2),)+tuple((i,) for i in range(n) if i not in (1,2))
    image=list(R)
    for S in T:image=[layer(n,x,S) for x in image]
    def groups(d):
        g={}
        for x,y in d.items():g.setdefault(y,[]).append(x)
        return list(g.values())
    slots=groups(dict(enumerate(image)))
    double=[v for v in slots if len(v)==2]
    singles=[v[0] for v in slots if len(v)==1]
    h=N//8
    assert len(double)==h and len(singles)==6*h
    live=dict(enumerate(f))
    while len(live)>len(set(f)):
        pairs=[p for v in groups(live) for p in zip(v[::2],v[1::2])]
        if len(live)==N:
            if len(pairs)<h:raise ValueError('too few pairs')
            match=pairs[:h]
        else:
            holes=[i for i in R if i not in live]
            busy=set(pairs[0])
            pool=[i for i in R if i not in busy and i not in holes[:h-1]]
            match=pairs[:1]+list(zip(holes[:h-1],pool))
        p=[None]*N
        for (a,b),(u,v) in zip(match,double):p[a],p[b]=u,v
        for i,j in zip((i for i in R if p[i]==None),singles):p[i]=j
        if odd(p):
            a,b=match[0]
            p[a],p[b]=p[b],p[a]
        yield tuple(p)
        yield T
        live={image[p[i]]:y for i,y in live.items()}
    holes=[i for i in R if i not in live]
    live.update(zip(holes,sorted(set(R)-set(f))))
    p=list(map(live.get,R))
    if odd(p):
        i,j=holes[:2]
        p[i],p[j]=p[j],p[i]
    yield tuple(p)

def compile57(f):
    n=len(f).bit_length()-1
    for p in plan(f):
        if type(p[0])==tuple:yield p
        elif n==3:yield from small()[p]
        else:
            for g in gates(n,p):yield from emit(n,g)

def signs(w):
    pos={i:j for j,S in enumerate(w) for i in S}
    return ''.join(
        '>' if pos[i]<pos[(i+1)%len(pos)] else '=' if pos[i]==pos[(i+1)%len(pos)] else '<' for i in range(len(pos)))

if __name__=='__main__':
    import sys,json
    for w in compile57(json.load(sys.stdin)):print(signs(w))
