"""Finite cross-check for the two assignments of t in the Type I count.

Run with Python 3.10+ and no dependencies. This file reads no Lean output.
For 1 <= m <= 8 and 1 <= X <= 64 compare every ordered Type I triple
for X/2 < n <= X against a small-factor and clipped-fibre search.
A second test fixes a full separated box at X = 65536, using labels as the
reference. All counts retain multiplicity, n, the original f-bin and copy.
The negative controls address specific changes in the matching rule.
Density estimates and the unit-fraction conjecture are outside their scope.
"""

from collections import Counter
from functools import cache
from math import gcd, isqrt
from typing import NamedTuple


MAX_M = 8
MAX_X = 64


class Row(NamedTuple):
    m: int
    n: int
    a: int
    D: int
    e: int
    f: int
    c: int
    copy: int
    x: int
    y: int
    z: int
    f_bin: int  # lower endpoint of the original dyadic f-interval


def equal(left, right, case):
    if left != right:
        raise AssertionError((case, "only left", (left - right).most_common(2),
                              "only right", (right - left).most_common(2)))


@cache
def square_divisors(y):
    """All divisors of y^2, without factoring any a^2 D + 1."""
    divs = []
    for d in range(1, y + 1):
        q, r = divmod(y * y, d)
        if not r:
            divs.append(d)
            if d != q:
                divs.append(q)
    return tuple(divs)


def exact(a, b):
    q, r = divmod(a, b)
    assert r == 0 and q > 0, (a, b)
    return q


def denominators(m, n):
    """Solve m/n = 1/x + 1/y + 1/z with n | x and gcd(n,yz) = 1."""
    # x=n*u implies m*u*y*z=y*z+n*u*(y+z), so m and n are coprime.
    if gcd(m, n) != 1:
        return
    # With y<=z, x>=n (x>=2n if m=1) gives the indicated upper bound.
    upper = 4 * n if m == 1 else 2 * n // (m - 1)
    for y in range(n // m + 1, upper + 1):
        if gcd(n, y) != 1:
            continue
        p, q = m * y - n, n * y
        # (p*x-q)(p*z-q)=q^2. The positive factor r=p*z-q is
        # coprime to n, so it divides y^2. This works for composite n.
        for r in square_divisors(y):
            z, rem = divmod(q + r, p)
            if rem or z < y or gcd(n, z) != 1:
                continue
            x, rem = divmod(q * z, r)
            if rem or x % n:
                continue
            assert m * x * y * z == n * (y*z + x*z + x*y)
            # Recover labels only after the original equation has passed.
            g = gcd(y, z)
            a, b = y // g, z // g
            d = exact(x, n * a * b)
            c = exact(g, d)
            e = exact(a + b, c)
            D = m * d
            f = a * D * c - n
            assert f > 0 and e * f == a*a*D + 1
            base = 1 << (f.bit_length() - 1)
            yield Row(m, n, a, D, e, f, c, 0, x, y, z, base)
            if y != z:
                yield Row(m, n, a, D, e, f, c, 1, x, z, y, base)


def points(a, D):
    """Sorted factors, including the diagonal once for the unrestricted test."""
    product = a*a*D + 1
    for t in range(1, isqrt(product) + 1):
        h, rem = divmod(product, t)
        if not rem:
            yield t, a, D, h


def assignments(t, h):
    # (e,f) order. A diagonal is outside the strict small-factor list.
    yield t, h
    if t < h:
        yield h, t


def fibre(X, moduli, point, e, f):
    """Both FirstWindow copies. Retain n for arbitrary subsequent tests P(n)."""
    t, a, D, h = point
    # Select on f, including when f is the complementary factor h.
    F = 1
    while 2*F <= f:
        F *= 2
    if e == t:
        assert F*t <= a*a*D + 1 < 2*F*t
    else:
        assert F <= t < 2*F
    K = a * D
    lo, hi = (X // 2 + f) // K, (X + f) // K
    # BoxPoints uses (t,a,D,h). Restore the order for original residue tests.
    tag = (t, a, D, h) if e == t else (h, a, D, t)
    assert tag == (e, a, D, f)
    valid_m = [m for m in moduli if D % m == 0]
    if not valid_m:
        return
    for s in (0, 1):
        cut = (2*a - 1 + s) // e
        for c in range(max(lo, cut) + 1, hi + 1):
            if gcd(c, a*f) != 1:
                continue
            n, b = K*c - f, c*e - a
            assert X // 2 < n <= X and b >= a + s
            for m in valid_m:
                d = D // m
                x = n * a * b * d
                y, z = d*c*a, d*c*b
                if s:
                    y, z = z, y
                yield Row(m, n, a, D, e, f, c, s, x, y, z, F)


def band_rows(X):
    # For a valid row n+f=aDc, ef=a^2 D+1 and ce>=2a give 2f<=aDc+c/a.
    # When a^2 D>=2, aDc<=4n. In the exceptional case a=D=1,
    # f<=2 and aDc=n+f<=3n. Thus aD<=4X covers the whole band.
    for a in range(1, 4*X + 1):
        for D in range(1, 4*X // a + 1):
            for pt in points(a, D):
                for e, f in assignments(pt[0], pt[3]):
                    yield from fibre(X, range(1, MAX_M + 1), pt, e, f)


def small_bands():
    direct = {n: [r for m in range(1, MAX_M + 1) for r in denominators(m, n)]
              for n in range(1, MAX_X + 1)}
    counts = Counter()
    for rows in direct.values():
        assert len({(r.m, r.x, r.y, r.z) for r in rows}) == len(rows)
        for r in rows:
            counts["distinct"] += 1
            counts["tie"] += r.y == r.z
            counts["diagonal"] += r.e == r.f
            counts["both"] += r.e == r.f and r.y == r.z
            if r.y == r.z:
                assert r.a == 1
    for X in range(1, MAX_X + 1):
        want = Counter(r for n in range(X // 2 + 1, X + 1) for r in direct[n])
        got = Counter(band_rows(X))
        # Equality before projection checks all tests P(n), both copies,
        # and every original (log2(a)+2, log2(D)+1, log2(f)) cell.
        equal(want, got, ("band", X))
        counts["band_rows"] += got.total()
        counts["occupied"] += len({r.m for r in got})
        counts["e_small"] += sum(r.e < r.f for r in got)
        counts["f_small"] += sum(r.f < r.e for r in got)
        counts["equal"] += sum(r.f == r.e for r in got)
        counts["base"] += sum(r.copy == 0 for r in got)
        counts["strict"] += sum(r.copy == 1 for r in got)
    return counts


def separated_box():
    """Test the original f bins on one complete first-range box."""
    X, m, A, D0, F = 65536, 4, 4, 8, 2
    # FirstLogBox.first, c=16 (growth exponent), P=2, J=N=0, k=1.
    # The trivial tag set contains the unique residue class modulo one.
    assert X == 2**(2**4) == 2**16
    assert min(A, F) >= 2 and 2*F <= D0 and (2*F)**2 <= A*A*D0
    labels, lifted = Counter(), Counter()
    bins = Counter()
    ordered_points = 0
    by_point = {}
    allowed = 0
    for a in range(A, 2*A):
        for D in range(D0, 2*D0):
            # Reference side. Loop over f itself, filter by min(e,f)
            # and use the original inequalities in c, without a cut formula.
            product = a*a*D + 1
            if D % m == 0:
                d = D // m
                for f in range(1, product + 1):
                    e, rem = divmod(product, f)
                    if rem or not F <= min(e, f) < 2*F:
                        continue
                    base = 1 << (f.bit_length() - 1)
                    for c in range(1, (X + product) // (a*D) + 1):
                        n = a*D*c - f
                        if not X < 2*n <= 2*X or gcd(c, a*f) != 1:
                            continue
                        b = c*e - a
                        if b < a:
                            continue
                        x, y, z = n*a*b*d, a*c*d, b*c*d
                        labels[Row(m, n, a, D, e, f, c, 0, x, y, z, base)] += 1
                        if a < b:
                            labels[Row(m, n, a, D, e, f, c, 1, x, z, y, base)] += 1
            # Point side. Loop over t in the box independently of f.
            for t in range(F, 2*F):
                h, rem = divmod(product, t)
                if rem:
                    continue
                assert t < 2*F < h
                ordered_points += 1
                allowed += D % m == 0
                pt = (t, a, D, h)
                sizes = []
                for e, f in assignments(t, h):
                    block = list(fibre(X, (m,), pt, e, f))
                    sizes.append(len(block))
                    lifted.update(block)
                    bins.update(row.f_bin for row in block)
                if sum(sizes):
                    by_point[pt] = tuple(sizes)  # t=e then t=f
    equal(labels, lifted, "separated box")
    assert all(row.e*row.c > 2*row.a for row in labels)
    return ordered_points, allowed, by_point, bins


def controls():
    """Minimize (n,m,a,D,f,c,e) with X=n in the stated finite raw domain."""
    best = {}

    def save(name, key):
        best[name] = min(best.get(name, key), key)

    # Candidate scope includes the original outer caps f<=3n, aDc<=4n.
    # Each mutation below changes only the stated rule. For a bad m,
    # impose m<=D and gcd(m,n)=1 so neither check repairs divisibility.
    for a in range(1, 4*MAX_X + 1):
        for D in range(1, 4*MAX_X // a + 1):
            for t, _, _, h in points(a, D):
                for e, f in assignments(t, h):
                    for c in range(1, (MAX_X + f) // (a*D) + 1):
                        n = a*D*c - f
                        if n < 1 or f > 3*n:
                            continue
                        assert a*D*c <= 4*n
                        ca, cf = gcd(c, a) == 1, gcd(c, f) == 1
                        assert cf == (gcd(c, n) == 1)
                        # All controls except the m-test have a witness
                        # at m=1 whenever they have one at any m.
                        key = (n, 1, a, D, f, c, e)
                        if c*e < 2*a:
                            if a < c*e and ca and cf and t < h:
                                save("drop-order-positive-b", key)
                            continue
                        if not (ca and cf):
                            if t < h and c*e > 2*a:
                                if ca:
                                    save("drop-gcd-c-f", key)
                                if cf:
                                    save("drop-gcd-c-a", key)
                                if ca and gcd(c, t) == 1:
                                    save("use-t-for-f-in-gcd-admits", key)
                            continue
                        if t == h:
                            save("drop-or-double-diagonal", key)
                            if c*e > 2*a:
                                save("diagonal-with-two-copies", key)
                            continue
                        if c*e == 2*a:
                            save("double-tie-off-diagonal", key)
                        if f.bit_length() != t.bit_length():
                            save("use-t-for-original-f-bin", key)
                        if gcd(c, t) != 1:
                            save("use-t-for-f-in-gcd-rejects", key)
                        if (e % 4 == 0) != (t % 4 == 0):
                            save("read-tag-t-as-e-mod-4", key)
                        for m in range(2, min(MAX_M, D) + 1):
                            if D % m and gcd(m, n) == 1:
                                save("drop-m-divides-D", (n, m, a, D, f, c, e))
                                if c*e > 2*a:
                                    save("drop-m-on-strict-copy", (n, m, a, D, f, c, e))
                                break
    return best


def separated_gcd_controls():
    """At a fixed valid point, the wrong gcd admits and rejects strict rows."""
    X = 65536
    t, a, D, h = pt = (3, 4, 8, 43)
    allowed = {(r.c, r.copy) for r in fibre(X, (4,), pt, t, h)}
    first = {}
    for c in range(1, (X + h) // (a*D) + 1):
        n = a*D*c - h
        if X < 2*n <= 2*X and c*t > 2*a:
            truth, wrong = gcd(c, a*h) == 1, gcd(c, a*t) == 1
            assert ((c, 0) in allowed) == ((c, 1) in allowed) == truth
            if truth != wrong:
                first.setdefault("false-negative" if truth else "false-positive", (c, n))
    return first


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    counts = small_bands()
    assert counts == Counter(
        distinct=6676, diagonal=256, tie=226, both=2,
        band_rows=115504, occupied=498, base=59628, strict=55876,
        e_small=33778, f_small=76940, equal=4786,
    ), counts
    print(f"m=1..{MAX_M} X=1..{MAX_X} bands={MAX_M * MAX_X}")
    for names in ("distinct diagonal tie both", "band_rows occupied base strict",
                  "e_small f_small equal"):
        print(" ".join(f"{name}={counts[name]}" for name in names.split()))

    point_count, allowed, sizes, bins = separated_box()
    assert (point_count, allowed) == (17, 3)
    assert sizes == {(3, 4, 8, 43): (1000, 684), (3, 5, 8, 67): (1292, 874),
                     (3, 7, 8, 131): (996, 668)}, sizes
    assert bins == {2: 2226, 32: 1000, 64: 1292, 128: 996}, bins
    print(f"X=65536 m=4 A=4 D0=8 F=2 k=1 points={point_count} m|D={allowed}")
    for pt, (small_e, small_f) in sorted(sizes.items()):
        print(f"(t,a,D,h)={pt} t=e rows={small_e} t=f rows={small_f}")
    print("original f bins", sorted(bins.items()), "total", bins.total())
    bad = separated_gcd_controls()
    assert bad == {"false-negative": (1029, 32885), "false-positive": (1075, 34357)}
    print("gcd(c,a*t) at (3,4,8,43), t=e, (c,n)", sorted(bad.items()))

    # With A=2, D0=8, F=4, P=2 the first inequality PF<=D0 holds,
    # but the gap condition fails. A diagonal may carry both copies.
    assert 7*7 == 2**2 * 12 + 1 and (2*4)**2 > 2**2 * 8
    diag = list(fibre(17, (4,), (7, 2, 12, 7), 7, 7))
    assert [(r.n, r.c, r.copy) for r in diag] == [(17, 1, 0), (17, 1, 1)]
    print("without gap (t,a,D,h)=(7,2,12,7) m=4 n=17 copies=2")

    best = controls()
    assert len(best) == 12, best
    print("bounded counterexamples in (n,m,a,D,f,c,e) order with X=n")
    for name, row in sorted(best.items()):
        print(name, row)


if __name__ == "__main__":
    main()
