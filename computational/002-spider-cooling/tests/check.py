from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from spider import feasible,cooling
from functools import lru_cache
from itertools import combinations_with_replacement

def direct(L):
    adjacent=[1]
    for length in L:
        parent=0
        for _ in range(length):
            u=len(adjacent)
            adjacent[parent]|=1<<u
            adjacent.append((1<<u)|(1<<parent))
            parent=u
    @lru_cache(None)
    def play(warm):
        if not warm:return 0
        left=warm
        for i,m in enumerate(adjacent):
            if not (warm>>i)&1:left &= ~m
        if left==0:return 1
        return 1+max(play(left^(1<<i)) for i in range(len(adjacent)) if (left>>i)&1)
    t=play((1<<len(adjacent))-1)
    play.cache_clear()
    return t

def partitions(s,lo=1):
    if not s:yield ()
    for i in range(lo,s+1):
        for rest in partitions(s-i,i):yield (i,)+rest

count=0
for n in range(3,18):
    total=0
    for L in partitions(n-1):
        if len(L)<2:continue
        expected=direct(L)
        actual=cooling(L)
        assert expected==actual and feasible(L,expected) and not feasible(L,expected+1),(L,expected,actual)
        total+=1
    count+=total
    print(n,total,'PASS',flush=True)
print('total',count,flush=True)
for L in [(3,4,4),(2,5,5,5),(1,4,6,7),(2,4,5,6,7),(2,3,3,3,4,4)]:
    q=cooling(L)
    assert direct(L)==q
    print(L,q,'PASS',flush=True)
