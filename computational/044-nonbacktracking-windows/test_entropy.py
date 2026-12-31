"""Small independent oracles for endpoint laws and the finite entropy estimate."""
from collections import defaultdict
from decimal import Decimal as R, localcontext
from fractions import Fraction as F
import unittest


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def real(x):
    return R(x.numerator) / R(x.denominator)


def log0(x):
    return real(x).ln() if x else R(0)


def le(a, b, name, equality=False):
    delta = abs(a-b) if equality else a-b
    require(delta <= R("1e-42") * max(1, abs(a), abs(b)), (name, a, b))


def constants(q):
    c = R(q).ln()/2
    A = 1 + c*(q+1)/(q-1)
    r = 2*R(q).sqrt()/(q+1)
    v = real(F(q-1, 2*(q+1)))
    kap = (A*(q+1)-c*(q-1))/(2*R(q).sqrt())
    require(0 < A < kap, "slope gap")
    le(A, v*R(q).ln()+kap*r, "tangent intercept", True)
    return A, kap, r, v


def entropy_check(G, alpha, nu, V, k, j, eigen):
    n, d = len(G), len(G[0])
    q = d-1
    A, kap, r, v = constants(q)
    f = [a+b for a, b in zip(V, nu)]
    S = real(sum(f))
    g = list(map(log0, f))
    root = [real(a).sqrt() for a in f]
    le(sum(root)**2, R(10000*k*q**j), "root mass")
    H = -sum(real(p)*log0(p) for p in nu)
    src = sum(real(a)*b for a, b in zip(alpha, g))
    sink = sum(real(a)*b for a, b in zip(nu, g))
    cross = test = R(0)
    zeros = set()
    for x, row in enumerate(G):
        for y in row:
            if not f[x]:
                require(not V[y], "neighbor of a zero")
                zeros.add(bool(f[y]))
            cross += root[x]*root[y]/d
            term = real(V[x]-V[y])*(g[x]-g[y])
            test += term/d
            le(2*A*real(f[x]+f[y])-4*kap*root[x]*root[y],
               term+16*(A+1)*real(nu[x]+nu[y]), "corrected edge")
    le(test, 4*(src-sink), "Dirichlet identity", True)
    le(-sink, H, "sink")
    le(A*S-kap*cross, H+src+8*(A+1), "aggregate")
    overlap = sum(a*b for a, b in zip(alpha, f))
    le(src, log0(overlap), "Jensen")
    le(R(k).ln()-R(d).ln(), H, "atom cap")
    # Explicit finite residuals, including the constant eigenfunction.
    lam = real(eigen)
    excess = max(R(0), lam-r)
    mean = sum(root)**2/n
    le(cross, lam*S+(1-lam)*mean, "centered quadratic form")
    budget = 8*(A+1) + log0(k*overlap) + kap*(1-lam)*mean
    budget += (v*R(q).ln()-kap*excess)*(R(j)/v-S)
    target = R(k).ln()+j*R(q).ln()-kap*j*excess/v
    le(target-budget, H, "endpoint lower bound")
    return zeros


def paths(G, starts, steps):
    """Enumerate complete legal paths from weighted one- or two-vertex prefixes."""
    d = len(G[0])
    frontier = starts
    for _ in range(steps):
        frontier = [(path+(z,), p/(d if len(path)==1 else d-1))
                    for path, p in frontier for z in G[path[-1]]
                    if len(path)==1 or path[-2] != z]
    heads = [F(0)]*len(G)
    edges = defaultdict(F)
    for path, p in frontier:
        heads[path[-1]] += p
        if len(path)>1:
            edges[path[-2:]] += p
    return heads, dict(edges)


def push(G, edge):
    q = len(G[0])-1
    return {(x, y): sum((edge.get((z, x), F(0)) for z in row if z != y), F(0))/q
            for x, row in enumerate(G) for y in row}


def same_edges(edge, expected):
    require({e:p for e,p in edge.items() if p} == expected, "last-edge law")
    require(sum(edge.values()) == 1 and min(edge.values()) >= 0, "edge mass")


def vertex_case(G, eigen, support, k, stop=5):
    d, n = len(G[0]), len(G)
    q = d-1
    X = range(n)
    require(d >= 3 and all(len(set(row)) == len(row) == d and x not in row
                           and all(x in G[y] for y in row) for x,row in enumerate(G)),
            "regularity")
    alpha = [F(support.count(x), len(support)) for x in X]
    require(len(set(support)) <= k and max(alpha)*k <= d, "source")
    starts = [((x,), a) for x,a in enumerate(alpha) if a]
    edge = {(x,y):alpha[x]/d for x in X for y in G[x]}
    V = [F(0)]*n
    D = [2*a for a in alpha]
    K = alpha
    zeros = set()
    for j in range(stop+1):
        expected, last = paths(G, starts, j+1)
        same_edges(edge, last)
        require(max(edge.values())*k <= 1, "edge cap")
        require(len(last) <= 2*k*q**(j+1), "active edges")
        require([sum(edge[x,y] for y in G[x]) for x in X] == K, "outgoing")
        nxt = [sum(edge[y,x] for y in G[x]) for x in X]
        require(nxt == expected, "path marginal")
        require(sum(K)==1 and min(K)>=0 and max(K)<=max(alpha), "vertex law")
        require(sum(bool(x) for x in K)<=2*k*q**j, "endpoint support")
        require(sum(bool(x) for x in D)<=4*k*q**j, "increment support")
        require(min(D)>=0 and sum(D)<=6 and min(V)>=0, "occupation positivity")
        require((q-1)*sum(V)==2*j*d+q*(2-sum(D)), "mass identity")
        require(abs(sum(V)+1-F(2*j*d,q-1))<=20, "mass error")
        def Q(a,x):
            return sum(a[y] for y in G[x])/d
        for x in X:
            if j:
                require(d*Q(K,x)==prev[x]+q*nxt[x], "radial recurrence")
            else:
                require(Q(K,x)==nxt[x], "first step")
            require(D[x]-Q(D,x)==2*(K[x]-nxt[x]), "increment flow")
            require(V[x]-Q(V,x)==2*(alpha[x]-K[x]), "cumulative flow")
        zeros.update(entropy_check(G, alpha, K, V, k, j, eigen))
        V = [a+b for a,b in zip(V,D)]
        D = [(2*d*a+b)/q for a,b in zip(nxt,D)]
        prev, K = K, nxt
        edge = push(G, edge)
    return zeros


def fixtures():
    # Each value is a certified-by-hand upper bound on the nonconstant spectrum.
    yield [[y for y in range(4) if x!=y] for x in range(4)], F(-1,3)
    yield [[y for y in range(6) if x//3 != y//3] for x in range(6)], F(0)
    yield [[x^1,x^2,x^4] for x in range(8)], F(1,3)
    yield [[y for y in range(5) if x!=y] for x in range(5)], F(-1,4)
    yield [[(x+i)%40 for i in (-1,1,20)] for x in range(40)], F(97,100)


class Checks(unittest.TestCase):
    def test_scalar(self):
        with localcontext() as ctx:
            ctx.prec = 60
            for q in (2,3,4,9,31,128):
                A, kap, _, _ = constants(q)
                for ratio in (F(1),F(q),F(1,q),F(q)+F(1,10**10),F(1,10**12),F(37,9)):
                    for b in (F(1,7),F(1),F(23)):
                        a = ratio*b
                        le(2*A*real(a+b)-4*kap*real(a*b).sqrt(),
                           real(a-b)*(log0(a)-log0(b)), "support",
                           ratio in (q,F(1,q)))

    def test_radial(self):
        with localcontext() as ctx:
            ctx.prec = 60
            zeros = set()
            for G, lam in fixtures():
                for roots in ([0], [0,1], [0,1,2], [0,0,1], list(range(len(G)))):
                    zeros.update(vertex_case(G,lam,roots,len(roots)))
            self.assertEqual(zeros,{False,True})

    def test_directed(self):
        for G,_ in fixtures():
            for initial in ([(0,G[0][0])], [(x,0) for x in G[0]], [(x,G[x][0]) for x in range(3)]):
                edge = {e:F(1,len(initial)) for e in initial}
                starts = list(edge.items())
                heads = [sum((p for (_,z),p in starts if z==x),F(0)) for x in range(len(G))]
                unrestricted = [((x,),p) for x,p in enumerate(heads) if p]
                for j in range(6):
                    nu,last = paths(G,starts,j)
                    same_edges(edge,last)
                    self.assertEqual(nu,[sum(edge.get((y,x),F(0)) for y in row)
                                         for x,row in enumerate(G)])
                    free,free_edges = paths(G,unrestricted,j)
                    d = len(G[0])
                    self.assertTrue(all((d-1)*a<=d*b for a,b in zip(nu,free)))
                    if j:
                        # Split unrestricted first steps by whether they reverse.
                        reverse = [((y,x),p) for (x,y),p in starts]
                        _, bad = paths(G,reverse,j-1)
                        for e in set(free_edges) | set(last) | set(bad):
                            self.assertEqual(d*free_edges.get(e,0),
                                             (d-1)*last.get(e,0)+bad.get(e,0))
                        with localcontext() as ctx:
                            ctx.prec = 60
                            def H(law):
                                return -sum(real(p)*log0(p) for p in law)
                            cap = R(d*len(G)).ln()
                            le(H(free), H(free_edges.values()), "head entropy")
                            le((d-1)*(cap-H(last.values()))/d,
                               cap-H(free_edges.values())+R(2).ln(), "conditioning")
                    if j==1 and len(initial)==1:
                        self.assertNotEqual(nu,free)
                    edge = push(G,edge)


if __name__ == "__main__":
    unittest.main()
