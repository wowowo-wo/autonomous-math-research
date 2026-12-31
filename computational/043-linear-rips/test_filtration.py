"""Finite face enumerations and oriented cycle checks, using exact arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import unittest


def faces(vertices):
    return {frozenset(s) for k in range(1,len(vertices)+1)
            for s in combinations(vertices,k)}


def image(p, s):
    return frozenset(p[x] for x in s)


def rounded(a):
    r = Q(1)
    while r < a:
        r *= 2
    while r >= 2*a:
        r /= 2
    return r


class Filtration(unittest.TestCase):
    def enumerate_levels(self, points, merges):
        n = len(points)
        X = tuple(range(n))
        def d(x,y):
            return abs(points[x]-points[y])
        all_faces = faces(X)
        diameter = {s:max(d(x,y) for x in s for y in s) for s in all_faces}
        radius = {s:min(max(d(x,y) for y in s) for x in X) for s in all_faces}
        events = sorted({rounded(a) for a in diameter.values() if a})
        for a in set(diameter.values())-{0}:
            self.assertLessEqual(min(r for r in events if r>=a),2*a)
        D = 8192*(4*n-1).bit_length()
        # Unscaled time u=2t/c. The two interleaving endpoints are u/2
        # and c^2*u/2=(2D+2)u. No rounded square roots are needed.
        end = 2*D+2
        cuts = {Q(0),*events}
        for a in set(radius.values()) | set(diameter.values()):
            cuts.update([2*a,Q(a,end)])
        ordered = sorted(cuts)
        probes = sorted(cuts | {(a+b)/2 for a,b in zip(ordered,ordered[1:])}
                        | {Q(-1),ordered[-1]+1})
        start = {frozenset([i]) for i in X}
        active = start
        projections = [X]
        additions = []
        levels = [start]
        for r in events:
            p = merges.get(r,projections[-1])
            for old in projections:
                self.assertEqual(tuple(p[x] for x in old),p)
                self.assertEqual(tuple(old[x] for x in p),p)
            for x,y in product(X,repeat=2):
                if p[x]==p[y]:
                    self.assertLessEqual(d(x,y),D*r)
            balls = [{y for y in X if d(x,y)<=r} for x in X]
            new = set().union(*(faces(image(p,b)) for b in balls))
            cones = set().union(*(faces(s|image(p,s)) for s in active))
            additions.append(new|cones)
            projections.append(p)
            levels.append(new)
            active = new
        full = start.union(*additions)
        self.assertLessEqual(len(full),104*n)
        prevF = prevH = union = set()
        for u in probes:
            i = sum(r<=u for r in events)
            p = projections[i]
            F = start.union(*additions[:i])
            H = {s for s in all_faces if image(p,s) in levels[i]}
            self.assertTrue(prevF<=F<=H and prevH<=H)
            for K in (F,H):
                self.assertTrue(all(faces(s)<=K for s in K))
            for s in H:
                self.assertIn(image(p,s),F)
                self.assertIn(s|image(p,s),H)
            for a,b in zip(projections[:i],projections[1:i+1]):
                for s in F:
                    self.assertIn(image(a,s)|image(b,s),F)
            if u>=0:
                def at(values,time):
                    return {s for s,v in values.items() if v<=time}
                self.assertTrue(at(diameter,u/2)<=at(radius,u/2)<=H)
                self.assertTrue(H<=at(diameter,end*u)<=at(radius,end*u))
            union = union|F
            prevF,prevH = F,H
        self.assertEqual(union,full)
        self.assertEqual(sum(len(a-start.union(*additions[:i]))
                             for i,a in enumerate(additions))+n,len(full))
        if n==6:
            # A direct jump to the final representative would need edge 05.
            self.assertNotIn(frozenset((0,5)),full)
            self.assertEqual(projections[-1][5],0)
        return len(full)

    def test_levels(self):
        self.assertEqual(self.enumerate_levels((0,),{}),1)
        self.assertEqual(self.enumerate_levels((0,2,3),{2:(0,0,0)}),7)
        self.assertEqual(self.enumerate_levels((0,Q(1,2),1),{}),7)
        self.assertEqual(self.enumerate_levels((0,1,3,4,9,10),{
            2:(0,0,2,2,4,4),4:(0,0,0,0,4,4),16:(0,)*6}),11)
        # Attain the diameter allowance exactly at the first merge.
        self.assertEqual(self.enumerate_levels((0,1,32768),{1:(0,0,0)}),5)


def dist(n,x,y):
    return min((y-x)%n,(x-y)%n)


def label(n,x,y):
    """Integral period of the shortest arc relative to the spanning path."""
    delta = (y-x)%n
    if 2*delta==n:
        raise ValueError("two shortest arcs")
    if 2*delta>n:
        delta -= n
    return (x+delta-y)//n


def routes(n,start,t):
    states = {(start,0)}
    for _ in range(t):
        states = {(y,a+label(n,x,y)) for x,a in states for y in ((x+1)%n,(x-1)%n)}
    return states


class LowerExamples(unittest.TestCase):
    def test_short_loops(self):
        for n in (3,4,6,8,9):
            for x in range(n):
                y = (x+1)%n
                self.assertEqual(label(n,x,y),-label(n,y,x))
                for t in range(n):
                    self.assertEqual({a for z,a in routes(n,x,t) if z==x}-{0},set())
                self.assertTrue({(x,1),(x,-1)}<=routes(n,x,n))
        # Both two-edge arcs in C4 bound intrinsic triangles of radius one.
        self.assertEqual({a for y,a in routes(4,0,2) if y==2},{0,-1})
        with self.assertRaises(ValueError):
            label(4,0,2)
        # At length six even unique two-step arcs need not close on a Rips triangle.
        self.assertEqual(sum(label(6,x,y) for x,y in [(0,2),(2,4),(4,0)]),1)
        for n in (8,9):
            self.assertGreater(n-1,6)
            for x,y,z in product(range(n),repeat=3):
                if max(dist(n,x,y),dist(n,y,z),dist(n,x,z))<=2:
                    self.assertEqual(label(n,x,y)+label(n,y,z),label(n,x,z))

    def test_product(self):
        m,n = 8,9
        def cup(a,b,c):
            return label(m,a[0],b[0])*label(n,b[1],c[1])
        def near(a,b):
            return max(dist(m,a[0],b[0]),dist(n,a[1],b[1]))<=1
        X = list(product(range(m),range(n)))
        for x in X:
            ball = [y for y in X if near(x,y)]
            for a,b,c,d in combinations(ball,4):
                self.assertEqual(cup(b,c,d)-cup(a,c,d)+cup(a,b,d)-cup(a,b,c),0)
        boundary = Counter()
        values = [0,0]
        for i,j in X:
            # Orient the wrap edges by sign after sorting their endpoints.
            a,b = sorted((i,(i+1)%m))
            c,d = sorted((j,(j+1)%n))
            sign = (1 if a==i else -1)*(1 if c==j else -1)
            for index,mid in enumerate(((b,c),(a,d))):
                triangle = ((a,c),mid,(b,d))
                coeff = sign*(-1)**index
                self.assertTrue(all(near(x,y) for x,y in combinations(triangle,2)))
                values[index] += coeff*cup(*triangle)
                if index==1:
                    self.assertEqual(cup(*triangle),0)
                for h in range(3):
                    boundary[triangle[:h]+triangle[h+1:]] += coeff*(-1)**h
        self.assertFalse(any(boundary.values()))
        self.assertEqual(values,[1,0])


if __name__ == "__main__":
    unittest.main()
