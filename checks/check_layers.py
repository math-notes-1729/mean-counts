"""Exact geometric check of the 12 rational cubics in constant_exact.txt.

No external module or program is used. Each 4-polytope is reconstructed
from the seven scores. Slice its edges and triangulate its 3D sections.
All arithmetic is performed over the rationals. Run without -O.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Turn on assertions")

HERE = Path(__file__).resolve().parent
FROZEN = HERE / "constant_exact.txt"
HALF = Q(1, 2)


def table_input():
    raw = FROZEN.read_bytes()
    assert sha256(raw).hexdigest() == "ff6e147f943e2dc3d39bbda0c8785d35a0bd33008f8728b906439a8644aad04f"
    rows = []
    for line in raw.decode("ascii").splitlines():
        if re.match(r"[0-9/]+ [0-9/]+ : ", line):
            a, b, *p = map(Q, line.replace(" : ", " ").split())
            assert len(p) == 4 and a < b
            rows.append((a, b, tuple(p)))
    assert len(rows) == 12
    for block in [rows[:8], rows[8:]]:
        assert block[0][0] == 0 and block[-1][1] == HALF
        assert all(a[1] == b[0] for a,b in zip(block,block[1:]))
    return rows[:8], rows[8:]


class Affine(tuple):
    """Coordinates are (alpha, delta, theta, r, 1) or (alpha, gamma, delta, r, 1)."""
    def __add__(self, v):
        return Affine(x+y for x, y in zip(self, v, strict=True))

    def __sub__(self, v):
        return Affine(x-y for x, y in zip(self, v, strict=True))

    def __rmul__(self, k):
        return Affine(k*x for x in self)

    def at(self, pt):
        return self[-1] + sum(x*y for x, y in zip(self[:-1], pt, strict=True))


a, y, z, r, one = [Affine(Q(i == j) for j in range(5)) for i in range(5)]
limits = (r, HALF*one-r)
g = one-a-y
lam = 2*a+y-z
baseI = (a, y, g, z, one-z, lam)
simple = baseI + (r-g, r-y+z, r-a+z, r-z+2*a)
w, u = 4*r-g, z-a-HALF*y
outer = simple + (a-HALF*y-w, HALF*y-w, z-HALF*y-w, lam-HALF*y-w)
inner = outer + (w-u, w+u)
lam2 = one-a-y-z
baseII = (a, y, z, lam2, one-2*a-z)
second = baseII + (r-y, r-lam2, r-z)


def solve(rows):
    """Solve four supporting hyperplane equations or report rank loss."""
    m = [list(v) for v in rows]
    for i in range(4):
        j = next((j for j in range(i, 4) if m[j][i]), None)
        if j is None:
            return None
        m[i], m[j] = m[j], m[i]
        m[i] = [x/m[i][i] for x in m[i]]
        for j in range(4):
            if j != i and m[j][i]:
                m[j] = [x-m[j][i]*y for x, y in zip(m[j], m[i])]
    return tuple(-row[4] for row in m)


def det(x, y, z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1]) + x[1]*(y[2]*z[0]-y[0]*z[2])
            + x[2]*(y[0]*z[1]-y[1]*z[0]))


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def polygon(face, normal):
    """Exact planar convex hull using an injective coordinate projection."""
    i, j = [k for k in range(3) if k != next(t for t in range(3) if normal[t])]
    v = sorted(face, key=lambda p: (p[i], p[j]))

    def turn(x, y, z):
        return (y[i]-x[i])*(z[j]-x[j]) - (z[i]-x[i])*(y[j]-x[j])

    def chain(points):
        h = []
        for a in points:
            while len(h) > 1 and turn(h[-2], h[-1], a) <= 0:
                h.pop()
            h.append(a)
        return h[:-1]

    return chain(v) + chain(v[::-1])


class Prism:
    def __init__(self, name, region):
        self.name = name
        self.rows = region + limits
        self.v = set()
        for basis in combinations(self.rows, 4):
            p = solve(basis)
            if p is not None and all(h.at(p) >= 0 for h in self.rows):
                self.v.add(p)
        assert self.v
        self.levels = {p[3] for p in self.v}
        # A non-horizontal edge is cut out by three active planes whose
        # spatial rows have rank three. A height cut needs no horizontal edges.
        active = {p: {h for h in self.rows if not h.at(p)} for p in self.v}
        self.edges = []
        for x, y in combinations(sorted(self.v, key=lambda p: p[3]), 2):
            if x[3] < y[3] and any(det(*t) for t in combinations(active[x] & active[y], 3)):
                self.edges.append((x, y))
        print(name, "vertices", len(self.v), "sloping edges", len(self.edges),
              "heights", *(str(h) for h in sorted(self.levels)))

    @cache
    def volume(self, h):
        points = {p[:3] for p in self.v if p[3] == h}
        for x, y in self.edges:
            if x[3] < h < y[3]:
                t = (h-x[3])/(y[3]-x[3])
                points.add(tuple((1-t)*x[k]+t*y[k] for k in range(3)))
        if len(points) < 4:
            return Q(0)
        centre = tuple(sum(p[k] for p in points)/len(points) for k in range(3))
        faces, boundaries = set(), Counter()
        mass = Q(0)
        for row in self.rows:
            if not any(row[:3]):
                continue
            face = frozenset(p for p in points if not row.at((*p, h)))
            if face in faces or len(face) < 3:
                continue
            faces.add(face)
            hull = polygon(face, row)
            if len(hull) < 3:
                continue
            for x, y in zip(hull, hull[1:]+hull[:1]):
                boundaries[tuple(sorted((x, y)))] += 1
            for j in range(1, len(hull)-1):
                mass += abs(det(*(diff(pt, centre)
                                  for pt in (hull[0], hull[j], hull[j+1]))))/6
        if mass:
            assert set(boundaries.values()) == {2}, (self.name, h)
        return mass


def check(name, table, signed, raw, target):
    assert raw.volume(Q(0)) == raw.volume(HALF) == target
    levels = sorted({Q(0), HALF} | {t for s, p in signed for t in p.levels}
                    | {t for l, h, _ in table for t in (l, h)})
    checked = set()
    for a, b in zip(levels, levels[1:]):
        coeff, = [p for l, h, p in table if l <= a and b <= h]
        # Four distinct interior points fix a cubic on this slab.
        # The midpoint and both endpoints are extra consistency checks.
        for w in [Q(i, 5) for i in range(6)] + [HALF]:
            t = a + (b-a)*w
            actual = sum(s*p.volume(t) for s, p in signed)
            expected = sum(c*t**i for i, c in enumerate(coeff))
            assert actual == expected, (name, a, b, t, actual, expected)
            checked.add(t)
    print(name, "domain", target, "slabs", len(levels)-1,
          "distinct test heights", len(checked), "P(1/2)",
          sum(s*p.volume(HALF) for s, p in signed))


if __name__ == "__main__":
    left, right = table_input()
    check("I", left, [(1, Prism("base", simple)), (-1, Prism("band", outer)),
                      (1, Prism("central", inner))], Prism("D_I", baseI), Q(5, 12))
    check("II", right, [(1, Prism("second", second))], Prism("D_II", baseII), Q(1, 8))
    print("PASS")
