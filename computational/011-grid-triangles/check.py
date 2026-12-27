"""Exact support-function bound, no floating point. Run with python -B check.py."""
from itertools import combinations
from math import gcd

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def check(m):
    V=[(x,y) for x in range(m+1) for y in range(-m,m+1)
       if (x or y>0) and gcd(x,y)==1]
    H=[m*(x+abs(y))-2*x*abs(y) for x,y in V]
    D=[[abs(det(a,b)) for b in V] for a in V]
    K=(m-1)**2+1
    num,den=(K*K,1) if m>=3 else (m**2+(m-1)*(5),2)
    count=0
    eq=set()
    for i,j,k in combinations(range(len(V)),3):
        a,b,c=D[j][k],D[k][i],D[i][j]
        count+=1
        gap=8*a*b*c*num-den*(a*H[i]+b*H[j]+c*H[k])**2
        assert gap>=0
        if gap==0:eq.add(frozenset([V[i],V[j],V[k]]))
    if m>=3:
        expected=set()
        for s in (1,-1):
            expected.add(frozenset((1,s*t) for t in range(m-2,m+1)))
            expected.add(frozenset((t,s) for t in range(m-2,m+1)))
        assert eq==expected
    assert eq
    print(m,len(V),count,len(eq),num,den)

for m in range(1,14):check(m)
