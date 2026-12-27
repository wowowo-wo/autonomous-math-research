"""Independent integer checks on the tetrahedron in research note 005.

Run with Python 3.10 or later. No Lean files or generated data are read.
"""
from collections import defaultdict
from itertools import combinations

X = dict(A=(0, 0, 0), B=(0, 12, 12), C=(12, 0, 12), D=(12, 12, 0),
         P=(12, 3, 9), Q=(12, 6, 6), R=(12, 9, 3), U=(0, 6, 6),
         V=(8, 4, 12), W=(8, 8, 0))
SIDES = ("ACP AQW QWR BRQ CPV AUC UVC AUW", "APQ DRW BDR BQV VQP UBV BUD UWD")
LOOP = "APVUWRBQ"
FACES = ("ABC", "ABD", "ACD", "BCD")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def vec(a, b):
    return tuple(y - x for x, y in zip(X[a], X[b]))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return y*c - z*b, z*a - x*c, x*b - y*a


def normal(tri):
    a, b, c = tri
    return cross(vec(a, b), vec(a, c))


def in_face(p, f):
    a, b, c = f
    n = normal(f)
    if dot(n, vec(a, p)):
        return False
    return all(dot(n, cross(vec(i, j), vec(i, p))) >= 0
               for i, j in ((a, b), (b, c), (c, a)))


def same_face_disjoint(t, s, n):
    # Seek a separating line along a side of either triangle. Each point
    # of contact must belong to the shared vertex or the shared edge.
    shared = set(t).intersection(s)
    for a, b in combinations(t + s, 2):
        if a == b or not any(a in r and b in r for r in (t, s)):
            continue
        signs = {p: dot(n, cross(vec(a, b), vec(a, p))) for p in t + s}
        for u, v in ((t, s), (s, t)):
            if min(signs[p] for p in u) < 0 or max(signs[p] for p in v) > 0:
                continue
            # The intersection lies in both zero sets. If one has only
            # the shared vertices, its convex hull is the intersection.
            if any({p for p in tri if not signs[p]} == shared for tri in (u, v)):
                return True
            # Collinear, nonoverlapping boundary edges.
            ends = [{dot(vec(a, b), vec(a, p)) for p in tri if not signs[p]}
                    for tri in (u, v)]
            if any(max(i) < min(j) or (max(i) == min(j) and len(shared) == 1)
                   for i, j in (ends, ends[::-1])):
                return True
    return False


def check_mesh():
    require(len(set(X.values())) == len(X), "Repeated point")
    require(dot(normal("ABC"), vec("A", "D")) != 0, "Flat tetrahedron")
    require(all(dot(vec(a, b), vec(a, b)) == 288 for a, b in combinations("ABCD", 2)),
            "The six lengths differ")
    faces, edges = defaultdict(list), defaultdict(list)
    for color, names in enumerate(SIDES):
        for tri in names.split():
            where = [f for f in FACES if all(in_face(i, f) for i in tri)]
            require(len(where) == 1 and any(normal(tri)), tri)
            faces[where[0]].append(tri)
            for edge in combinations(sorted(tri), 2):
                edges[edge].append(color)
    for f in FACES:
        n = normal(f)
        require(sum(abs(dot(n, normal(t))) for t in faces[f]) == dot(n, n),
                "Wrong area on " + f)
        for t, s in combinations(faces[f], 2):
            require(same_face_disjoint(t, s, n), "Bad intersection " + t + s)
    require(len(edges) == 24 and all(len(v) == 2 for v in edges.values()),
            "Unpaired subdivision edge")
    boundary = {edge for edge, colors in edges.items() if len(set(colors)) == 2}
    cycle = list(zip(LOOP, LOOP[1:] + LOOP[:1]))
    require(len(set(LOOP)) == 8 and boundary == {tuple(sorted(e)) for e in cycle},
            "Incorrect boundary cycle")
    require(set(LOOP).intersection("ABCD") == {"A", "B"}, "Wrong vertices")
    require(all(X[i][0] or X[j][0] for i, j in cycle), "Segment in x = 0")
    require({i for i in LOOP if X[i][0] == 0} == set("AUB"), "Wrong intersection")


def check_straightness():
    # The forward unit tangents at a crossing have equal projections
    # on the crossed edge. Clear the square roots and check the sign.
    for i, p in enumerate(LOOP):
        if p in "AB":
            continue
        a, b = dict(P="CD", V="BC", U="AB", W="AD", R="CD", Q="CD")[p]
        e = vec(a, b)
        require(not any(cross(e, vec(a, p))) and dot(vec(a, p), vec(b, p)) < 0, p)
        u, v = vec(LOOP[i-1], p), vec(p, LOOP[(i+1) % len(LOOP)])
        r, s = dot(u, e), dot(v, e)
        require(r*s >= 0 and r*r * dot(v, v) == s*s * dot(u, u), "Angle at " + p)
        require(any(cross(u, e)) and any(cross(v, e)), "Nontransverse at " + p)
        require(not any(all(in_face(q, f) for q in (LOOP[i-1], p, LOOP[(i+1) % len(LOOP)]))
                        for f in FACES), "Same face at " + p)


if __name__ == "__main__":
    check_mesh()
    check_straightness()
    print("005 passed: 16 triangles, 24 edges, 8 boundary segments, 6 straight crossings.")
