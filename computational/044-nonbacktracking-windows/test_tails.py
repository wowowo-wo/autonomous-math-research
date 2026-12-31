"""Independent rational checks for the transfer from sets to arbitrary laws."""
from fractions import Fraction as F
from itertools import combinations, permutations
import unittest


def kernels(order, last):
    """Rows count legal continuations from each single edge, by terminal edge."""
    edges = list(permutations(range(order), 2))
    n = len(edges)
    outgoing = [[i for i,(y,z) in enumerate(edges) if y == b and z != a]
                for a,b in edges]
    rows = [[int(i == j) for i in range(n)] for j in range(n)]
    for _ in range(last+1):
        yield rows
        nxt = [[0]*n for _ in edges]
        for start, row in enumerate(rows):
            for x, count in enumerate(row):
                for y in outgoing[x]:
                    nxt[start][y] += count
        rows = nxt


def worst_sets(rows, scale):
    """Exact TV maximum for every nonempty subset size on K4."""
    n = len(rows)
    worst = {}
    for k in range(1,n+1):
        total = k*scale
        gap = max(sum(abs(n*sum(col)-total) for col in zip(*subset))
                  for subset in combinations(rows,k))
        worst[k] = F(gap,2*n*total)
    return worst


def push(rows, scale, p):
    return [sum(a*b for a,b in zip(p,col))/scale for col in zip(*rows)]


def tv(p):
    return sum(abs(x-F(1,len(p))) for x in p)/2


def laws(n):
    for weights in ([1], [1]*n, [3,1], [4,2,1,1], [1,1,1,1,4],
                    [n-1]+[1]*(n-1), list(range(n)), [1,2,2,3,0,0,1,1]):
        yield [F(w,sum(weights)) for w in weights]+[F(0)]*(n-len(weights))


class Tails(unittest.TestCase):
    def capped(self, rows, scale, p, k):
        n = len(rows)
        self.assertEqual(sum(p),1)
        self.assertLessEqual(max(p)*k,1)
        result = push(rows,scale,p)
        event = [i for i,x in enumerate(result) if n*x>1]
        scores = [sum(row[i] for i in event) for row in rows]
        top = sorted(range(n), key=scores.__getitem__, reverse=True)[:k]
        cutoff = scores[top[-1]]
        for i,a in enumerate(p):
            baseline = F(1,k) if i in top else 0
            self.assertLessEqual((a-baseline)*(scores[i]-cutoff),0)
        gain = F(sum(scores[i] for i in top),k*scale)-F(len(event),n)
        self.assertLessEqual(tv(result),gain)
        return gain

    def test_transfer(self):
        n = 12
        flags = set()
        for t,rows in enumerate(kernels(4,8)):
            scale = 2**t
            worst = worst_sets(rows,scale)
            for p in laws(n):
                out = push(rows,scale,p)
                distance = tv(out)
                for u in set(p) | {F(1,24),F(1,8),F(1,4),F(2)}:
                    heavy = [i for i,a in enumerate(p) if a>u]
                    tail = sum((p[i] for i in heavy),F(0))
                    z = 1-tail
                    reach = {y for i in heavy for y,c in enumerate(rows[i]) if c}
                    self.assertLessEqual(len(reach),len(heavy)*scale)
                    self.assertGreaterEqual(sum(out[i] for i in reach),tail)
                    if u>0:
                        self.assertLessEqual(tail-F(scale,n)/u,distance)
                    # Take the least admissible epsilon on this finite graph,
                    # subject to a positive floor, for each k.
                    for k in range(1,n+1):
                        eps = max(worst[k],k*u if k>1 else 0,F(1,16))
                        if eps>F(1,2):
                            continue
                        self.assertLessEqual(distance,tail+eps)
                        if k==1:
                            flags.add("singleton")
                        if z==eps:
                            flags.add("equal")
                        if k==n:
                            self.assertLessEqual(z,eps)
                            flags.add("full")
                        if z<=eps:
                            continue
                        if k>1 and tail:
                            flags.add("mixed")
                        law = [a/z if a<=u else F(0) for a in p]
                        gain = self.capped(rows,scale,law,k)
                        self.assertLessEqual(gain,worst[k])
                        self.assertLessEqual(distance,tail+z*gain)
        self.assertEqual(flags,{"singleton","equal","mixed","full"})

    def test_information(self):
        # Complete graphs have delta=0. Use a finite trial shift A=2/eps.
        flags = set()
        for order in (4,5):
            q = order-2
            n = order*(order-1)
            for t,rows in enumerate(kernels(order,12)):
                scale = q**t
                self.assertTrue(all(sum(row)==scale for row in rows))
                self.assertTrue(all(sum(col)==scale for col in zip(*rows)))
                for eps in (F(1,2),F(1,3),F(1,4)):
                    A = int(2/eps)
                    upper = F(scale,n*q**A)
                    lower = F(scale,n)/eps
                    for p in laws(n):
                        distance = tv(push(rows,scale,p))
                        left = sum(a for a in p if a>lower)-eps
                        self.assertLessEqual(left,distance)
                        if left>0:
                            flags.add("positive lower")
                        if upper in p or lower in p:
                            flags.add("tie")
                        z = sum((a for a in p if a<=upper),F(0))
                        self.assertLessEqual(distance,1-z+eps)
                        if z<=eps:
                            continue
                        k = max(1,z//upper)
                        self.assertLessEqual(k,n)
                        self.assertGreaterEqual(2*k*upper,z)
                        j = 0
                        while k*q**(j+1)<=n:
                            j += 1
                        self.assertLessEqual(j,t)
                        self.assertLessEqual(q**j*eps*q**A,2*scale)
                        law = [a/z if a<=upper else F(0) for a in p]
                        gain = self.capped(rows,scale,law,k)
                        self.assertLessEqual(gain,eps)
                        if eps<z<1:
                            flags.add("proper retention")
        self.assertEqual(flags,{"positive lower","tie","proper retention"})


if __name__ == "__main__":
    unittest.main()
