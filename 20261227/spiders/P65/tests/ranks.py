from itertools import combinations_with_replacement as comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from spider import pack
from functools import lru_cache

def direct(L,U,V,e):
    # Exhaustively partition ranks, no contiguity or normal form.
    ranks=[-x for x in U]+list(V)
    full=(1<<len(ranks))-1
    @lru_cache(None)
    def need(s):
        pts=[v for i,v in enumerate(ranks) if s>>i&1]
        a,b=min(pts),max(pts)
        return b-a-(1-e)*(a<0<b)+len(pts)-1+min(abs(a),abs(b))+e
    @lru_cache(None)
    def dp(i,s):
        if s==0:return True
        if i==len(L):return False
        t=s
        while t:
            if need(t)<=L[i] and dp(i+1,s^t):return True
            t=(t-1)&s
        return dp(i+1,s)
    return dp(0,full)

total=0
for e in [0,1]:
    for a,b in [(3,3),(2,3),(1,4),(4,2),(2,2),(3,4)]:
        A,B=tuple(range(1,a+1)),tuple(range(1,b+1))
        for L in comb(range(1,9),3):
            assert pack(L,(A,B),e)==direct(L,A,B,e),(L,A,B,e)
            total+=1
print(total,'PASS')
for L in [(3,4,4),(2,5,5,5)]:
    print(L,[i for i in range(1,11) if pack(L,(tuple(range(1,i+1)),)*2,0)])
