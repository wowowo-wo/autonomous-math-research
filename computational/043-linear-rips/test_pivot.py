"""Exact small-box and projected-ball checks. No third-party dependencies."""
from fractions import Fraction
from itertools import combinations, product
import unittest


def weight(a, M, Q):
    # Common denominator 2^(Q*n), including the enlarged box.
    return 1 << (Q*len(a)-sum(x//M for x in a))


def scores(a, d):
    return tuple(x+y for x,y in zip(a,d))


def decode(b, d, k, h):
    """Recover the promoted coordinates and the height vector without a witness."""
    w = scores(b,d)
    order = sorted(range(len(b)), key=w.__getitem__, reverse=True)
    top = order[:h]
    outside = w[order[h]]
    stride = k+1
    offsets = [0]*len(b)
    for i in top:
        offsets[i] = (w[i]-outside+k)//stride
    return tuple(v-stride*l for v,l in zip(b,offsets)), tuple(offsets)


class Pivot(unittest.TestCase):
    def run_box(self, d, M, k, Q):
        n = len(d)
        stride = k+1
        B = M//stride
        p = Fraction(8*stride,M)
        self.assertGreaterEqual(M,stride)
        self.assertGreaterEqual(2**Q,4*n)
        scale = 2**(Q*n)
        size = M*Q
        large = size+M
        Z = sum(weight(b,M,Q) for b in product(range(large),repeat=n))
        self.assertEqual(Z,(M*(2**(Q+1)-1))**n)
        tail = [0]*(n+2)
        seen = [set() for _ in range(n)]
        selected_mass = [0]*n
        output_mass = [0]*n
        for a in product(range(size),repeat=n):
            wa = weight(a,M,Q)
            w = scores(a,d)
            best = max(w)
            near = [i for i,v in enumerate(w) if best-v<=k]
            maxima = {i for i,v in enumerate(w) if v==best}
            tail[0] += wa
            for h in range(1,len(near)):
                tail[h] += wa
                # Count the first eligible S per a for the amplify identity.
                # Check injectivity on the larger family of ALL eligible S.
                first = True
                for S in combinations(near,h):
                    if not maxima.difference(S):
                        continue
                    for digits in product(range(1,B+1),repeat=h):
                        offsets = [0]*n
                        for i,r in zip(S,digits):
                            offsets[i] = r
                        b = tuple(x+stride*l for x,l in zip(a,offsets))
                        self.assertLess(max(b),large)
                        self.assertGreater(min(b[i]+d[i] for i in S),best)
                        self.assertEqual(decode(b,d,k,h),(a,tuple(offsets)))
                        if b in seen[h]:
                            self.fail(("collision",h,b))
                        seen[h].add(b)
                        wb = weight(b,M,Q)
                        self.assertLessEqual(wa,2**h*wb)
                        if first:
                            selected_mass[h] += wa
                            output_mass[h] += wb
                    first = False
                self.assertFalse(first)
        total = tail[0]
        self.assertEqual(total,(2*M*(2**Q-1))**n)
        self.assertGreater(total,0)
        self.assertLessEqual(Z,2*total)
        for h,mass in enumerate(tail):
            self.assertLessEqual(mass,p**h*total)
            self.assertLessEqual(B**h*mass,2**h*Z)
            if 0<h<n:
                self.assertEqual(selected_mass[h],B**h*mass)
                self.assertLessEqual(selected_mass[h],2**h*output_mass[h])
                self.assertLessEqual(output_mass[h],sum(weight(b,M,Q) for b in seen[h]))
                self.assertLessEqual(sum(weight(b,M,Q) for b in seen[h]),Z)
        return [Fraction(x,scale) for x in tail]

    def test_ties(self):
        self.assertEqual(self.run_box((0,0),2,0,3),
                         [Fraction(49,4),Fraction(21,8),0,0])
        # For equal biases, the h=2 event includes all three coordinates only
        # when all heights agree (strict tail cardinality > 2).
        values = self.run_box((0,0,0),9,0,4)
        self.assertEqual(values[2],9*sum(Fraction(1,8**i) for i in range(4)))
        self.assertGreater(values[1],values[2])

    def test_boundaries(self):
        self.run_box((-5,),1,0,2)
        self.run_box((0,0,0,0),2,1,4)
        self.run_box((-4,0,3),5,1,4)
        # p<1 with nonzero tolerance and nondivisible block length.
        self.run_box((0,-3),17,1,3)
        # p=1, exact gap k at the most favorable heights and then k+1.
        at = self.run_box((0,-48),16,1,3)
        beyond = self.run_box((0,-49),16,1,3)
        self.assertEqual(at[1],Fraction(1,4))
        self.assertEqual(beyond[1],0)

    def test_weight_comparison(self):
        # Heights may decrease on S in Heights.weight_le.
        for M in (1,2,3):
            Q = 3
            for a in product(range(2*M+1), repeat=2):
                for b in product(*(range(x+M+1) for x in a)):
                    changed = sum(x!=y for x,y in zip(a,b))
                    self.assertLessEqual(weight(a,M,Q),2**changed*weight(b,M,Q))
                self.assertEqual(weight(a,M,Q),4*weight(tuple(x+M for x in a),M,Q))


def generated(generators):
    return {frozenset(face) for g in generators
            for k in range(1,len(g)+1) for face in combinations(g,k)}


class Triangle(unittest.TestCase):
    def test_projection_cylinder(self):
        # z=0 is least and outside the close pair x=1, y=2.
        for gap in (2,2**12):
            dist = ((0,gap,gap),(gap,0,1),(gap,1,0))
            X = range(3)
            xy, xyz = frozenset((1,2)), frozenset(X)
            active = generated([{i} for i in X])
            filtration = active.copy()
            prior = tuple(X)
            for t,blocks in [(1,[(0,),(1,),(2,)]),(gap,[(0,1,2)])]:
                rep = {i:min(block) for block in blocks for i in block}
                self.assertEqual([rep[prior[i]] for i in X],[rep[i] for i in X])
                image = lambda face: frozenset(rep[i] for i in face)
                balls = [{y for y in X if dist[x][y]<=t} for x in X]
                new = generated(image(ball) for ball in balls)
                cylinders = generated(face | image(face) for face in active)
                if t==1:
                    self.assertEqual(new,active|{xy})
                    self.assertNotIn(xyz,cylinders)
                else:
                    self.assertEqual(new,{frozenset({0})})
                    self.assertNotIn(xyz,filtration|new)
                    self.assertEqual({face for face in active if face|image(face)==xyz},{xy})
                    self.assertIn(xyz,cylinders)
                filtration |= new | cylinders
                hull = {face for face in generated([xyz]) if image(face) in new}
                self.assertTrue(new<=filtration<=hull)
                self.assertTrue(all(face|image(face) in filtration for face in active))
                active,prior = new,rep
            self.assertEqual(filtration,generated([xyz]))
            self.assertEqual(len(filtration),7)


if __name__ == "__main__":
    unittest.main()
