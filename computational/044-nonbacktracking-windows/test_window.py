"""Directed-edge count, entropy and window checks. Python standard library only."""
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
import unittest


def transitions(adj):
    edges = [(x, y) for x, row in enumerate(adj) for y in row]
    index = {e:i for i,e in enumerate(edges)}
    return edges, [[index[y,z] for z in adj[y] if z != x] for x,y in edges]


def examples():
    for n in (4, 5):
        yield [[y for y in range(n) if y != x] for x in range(n)], False
    # Petersen graph, as the disjointness graph on pairs.
    pairs = list(combinations(range(5), 2))
    yield [[i for i,b in enumerate(pairs) if set(a).isdisjoint(b)] for a in pairs], False
    yield [[y for y in range(6) if y//3 != x//3] for x in range(6)], True
    yield [[x^1, x^2, x^4] for x in range(8)], True


def samples(edges, n):
    size = len(edges)
    if n == 4:
        for k in range(1, size+1):
            yield from combinations(range(size), k)
        return
    for k in range(1, size+1):
        yield tuple(range(k))
        yield tuple(sorted(range(size), key=lambda i: edges[i][::-1])[:k])
    yield tuple(i for i,(x,y) in enumerate(edges) if x < y)
    yield tuple(range(0,size,2))


class Window(unittest.TestCase):
    def check_graph(self, adj, bipartite):
        n, d = len(adj), len(adj[0])
        q = d-1
        edges, out = transitions(adj)
        size = len(edges)
        self.assertEqual(size, d*n)
        self.assertEqual(len(set(edges)), size)
        self.assertTrue(all(len(row)==q and len(set(row))==q for row in out))
        self.assertEqual(sorted(z for row in out for z in row), sorted(list(range(size))*q))
        eps, b = Fraction(1,3), 3
        tol = Decimal("1e-42")

        @lru_cache(None)
        def ln(i):
            return Decimal(i).ln()

        @lru_cache(None)
        def statistics(hist):
            total = sum(hist)
            # KL = log |Ω| - log(total) + sum_i count_i log(count_i)/total.
            kl = ln(size)-ln(total)+sum(a*ln(a) for a in hist if a)/total
            tv = Fraction(sum(abs(size*a-total) for a in hist), 2*size*total)
            return tv, kl

        tested = early = late = tied = large = 0
        for start in samples(edges, n):
            tested += 1
            k = len(start)
            centers = [j for j in range(size.bit_length()+1)
                       if k*q**j <= size <= k*q**(j+1)]
            self.assertTrue(centers)
            tied += len(centers)==2
            large += k>n
            counts = [0]*size
            for i in start:
                counts[i] += 1
            previous_tv, previous_kl = Fraction(1), ln(size)
            for t in range(max(centers)+b+3):
                total = k*q**t
                self.assertEqual(sum(counts), total)
                self.assertLessEqual(max(counts), q**t)
                support = sum(a>0 for a in counts)
                self.assertLessEqual(support, total)
                tv, kl = statistics(tuple(sorted(counts)))
                self.assertGreaterEqual(tv, 1-Fraction(support,size))
                self.assertGreaterEqual(tv, 1-Fraction(total,size))
                self.assertLessEqual(tv, previous_tv)
                self.assertGreaterEqual(kl, -tol)
                self.assertLessEqual(kl, previous_kl+tol)
                if t == 0:
                    self.assertEqual(tv, 1-Fraction(k,size))
                    self.assertLessEqual(abs(kl-(ln(size)-ln(k))),tol)
                if k == size:
                    self.assertEqual(counts, [q**t]*size)
                    self.assertEqual(tv, 0)
                    self.assertLessEqual(abs(kl),tol)
                if k > n:
                    self.assertLessEqual(kl, ln(d)+tol)
                if size <= total*q:
                    if k <= n:
                        m = max(i for i in range(t+1) if k*q**i <= n)
                        self.assertLessEqual(n,k*q**(m+1))
                    # A finite sample envelope, not a proposed universal D.
                    self.assertLessEqual(kl,ln(2*d)+tol)
                for j in centers:
                    if t+b <= j:
                        early += 1
                        self.assertGreaterEqual(tv,1-eps)
                    if t >= j+b and not bipartite:
                        late += 1
                        self.assertLessEqual(tv,eps,(n,k,j,t,start))
                if bipartite and k == 1:
                    self.assertGreaterEqual(tv,Fraction(1,2))
                previous_tv, previous_kl = tv, kl
                nxt = [0]*size
                for a,row in zip(counts,out):
                    for z in row:
                        nxt[z] += a
                counts = nxt
        if n==4:
            self.assertEqual(tested,4095)
            self.assertEqual(large,sum(comb(size,i) for i in range(n+1,size+1)))
            self.assertGreater(early,0)
        self.assertEqual(tied > 0, size % q == 0)
        self.assertGreater(large,0)
        if not bipartite:
            self.assertGreater(late,0)

    def test_edge_windows(self):
        with localcontext() as ctx:
            ctx.prec = 60
            for adj,bipartite in examples():
                with self.subTest(n=len(adj)):
                    self.check_graph(adj,bipartite)


if __name__ == "__main__":
    unittest.main()
