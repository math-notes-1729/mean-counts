"""Audit of the two integrals in averages.tex, sections 7-8.

No input files, no floating point and no reliance on the authors' programs.
Run from this folder with python -B -S constant_exact.py (assertions on).
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Assertions are required.")

# An affine row (a1,...,an,b) means a.x+b >= 0. The last variable is r.
def add(*rows):
    return tuple(map(sum, zip(*rows, strict=True)))

def mul(k, row):
    return tuple(k * x for x in row)

def sub(f, g):
    return add(f, mul(-1, g))

def clean(rows):
    """Remove exact duplicates and discard empty or flat regions."""
    out = set()
    for row in rows:
        if not any(row[:-1]):
            if row[-1] < 0:
                return None
            continue
        m = lcm(*(x.denominator for x in row))
        v = tuple(int(x * m) for x in row)
        d = gcd(*v)
        v = tuple(x // d for x in v)
        if mul(-1, v) in out:
            return None
        out.add(v)
    return tuple(sorted(out))

def bounds(rows):
    lo, hi, free = set(), set(), []
    for a, *tail in rows:
        if a:
            (lo if a > 0 else hi).add(tuple(Q(-x, a) for x in tail))
        else:
            free.append(tuple(tail))
    assert lo and hi  # each coordinate is bounded explicitly
    return sorted(lo), sorted(hi), free

def pieces(rows, spans=()):
    """Choose active lower/upper bounds, retaining all remaining inequalities."""
    if rows is None:
        return
    lo, hi, free = bounds(rows)
    if len(rows[0]) == 2:
        assert not free
        left, right = lo[-1][0], hi[0][0]
        if left < right:
            yield left, right, spans
        return
    for u, v in product(lo, hi):
        if u == v:
            continue
        req = free + [sub(v, u)]
        req.extend(sub(u, w) for w in lo if w != u)
        req.extend(sub(w, v) for w in hi if w != v)
        yield from pieces(clean(req), spans + ((u, v),))

def times_affine(poly, affine):
    # Polynomial keys give the exponents of the remaining variables.
    out = defaultdict(Q)
    for exps, coeff in poly.items():
        out[exps] += coeff * affine[-1]
        for j, k in enumerate(affine[:-1]):
            if k:
                key = list(exps)
                key[j] += 1
                out[tuple(key)] += coeff * k
    return {key: val for key, val in out.items() if val}

def primitive_at(poly, affine):
    out = defaultdict(Q)
    for (n, *tail), coeff in poly.items():
        part = {tuple(tail): coeff / (n + 1)}
        for _ in range(n + 1):
            part = times_affine(part, affine)
        for key, val in part.items():
            out[key] += val
    return out

def integrate_spans(spans):
    poly = {(0, 0, 0, 0): Q(1)}
    for low, high in spans:
        upper = primitive_at(poly, high)
        lower = primitive_at(poly, low)
        poly = {k: upper[k] - lower[k] for k in upper.keys() | lower.keys()}
    assert all(len(k) == 1 and k[0] <= 3 for k in poly)
    return tuple(poly.get((k,), Q()) for k in range(4))

# (theta, delta, alpha, r, 1) in I. In II use (delta, gamma, alpha, r, 1).
x, y, a, r, one = (tuple(int(i == j) for i in range(5)) for j in range(5))
half = Q(1, 2)
limits = [r, sub(mul(half, one), r)]

def regions(kind):
    if kind == "II":
        d, g = x, y
        e = sub(one, add(a, g, d))
        domain = [a, g, d, e, sub(one, add(mul(2, a), d))]
        scores = [g, e, d]
        yield 1, domain + [sub(r, s) for s in scores]
        return

    theta, d = x, y
    g = sub(one, add(a, d))
    e = sub(add(mul(2, a), d), theta)
    domain = [a, d, g, theta, sub(one, theta), e]
    scores = [g, sub(d, theta), sub(a, theta), sub(theta, mul(2, a))]
    main = domain + [sub(r, s) for s in scores]
    yield 1, main
    # Remove v+gamma>4r separately for each choice of min(theta,lambda).
    # The strict boundary has measure zero.
    for t, other in [(theta, e), (e, theta)]:
        b = mul(half, d)
        slopes = [sub(add(a, b), t), sub(a, b), b, sub(t, b)]
        yield -1, main + [sub(other, t)] + [
            sub(add(s, g), mul(4, r)) for s in slopes
        ]

def at(coeffs, t):
    return sum(c * t**j for j, c in enumerate(coeffs))

def cumulative(kind):
    # Add an exact cubic contribution on every interval where a prism exists.
    events = defaultdict(lambda: [Q(0)] * 4)
    events[Q(0)]
    events[half]
    for sign, region in regions(kind):
        count = 0
        for l, h, spans in pieces(clean(limits + region)):
            coef = integrate_spans(spans)
            assert at(coef, (l+h)/2) > 0
            count += 1
            for j, c in enumerate(coef):
                events[l][j] += sign * c
                events[h][j] -= sign * c
        print(kind, "signed region", sign, "nonempty prisms", count)
    ans = []
    cur = (Q(0),) * 4
    knots = sorted(events)
    for l, h in zip(knots, knots[1:]):
        new = add(cur, events[l])
        assert at(cur, l) == at(new, l)
        assert at(new, h) >= at(new, l) >= 0
        if ans and ans[-1][2] == new:
            ans[-1] = (ans[-1][0], h, new)
        else:
            ans.append((l, h, new))
        cur = new
    assert add(cur, events[half]) == (0, 0, 0, 0)
    assert ans[0][2][:2] == (0, 0)
    return ans

def log_ratio(out, x, coeff):
    # A nonzero dictionary key p represents log p, key 0 is the rational part.
    assert x > 0
    for n, s in [(x.numerator, 1), (x.denominator, -1)]:
        p = 2
        while n > 1:
            while n % p == 0:
                out[p] += s * coeff
                n //= p
            p += 1

def integral(kind):
    pieces_r = cumulative(kind)
    total = Q(5,12) if kind == "I" else Q(1,8)
    low = at(pieces_r[-1][2], half)
    assert total - low == (Q(23,192) if kind == "I" else Q(11,192))
    print(kind, "volume with s>1/2", total-low, "remaining", low)
    print("left right : coefficients of 1 r r^2 r^3")
    out = defaultdict(Q)
    # For 0<w<=1/2, 2/w = 4 + integral_w^(1/2) 2/r^2 dr.
    out[0] = total - low + 4 * low
    for l,h,coeffs in pieces_r:
        print(l, h, ":", *coeffs)
        c0,c1,c2,c3 = coeffs
        if l:
            out[0] += 2*c0*(1/l - 1/h)
            log_ratio(out, h/l, 2*c1)
        else:
            assert c0 == c1 == 0
        out[0] += 2*c2*(h-l) + c3*(h*h-l*l)
    ans = {p: x for p,x in sorted(out.items()) if x}
    print(kind, "rational and prime logs", " ".join(f"{p}:{x}" for p,x in ans.items()))
    return ans

@cache
def log_enclosure(p):
    # log p = sum_{b=2}^p -log(1-1/b), all coefficients positive.
    l = remainder = Q(0)
    N = 90
    for b in range(2,p+1):
        l += sum(Q(1, j * b**j) for j in range(1,N+1))
        remainder += Q(1, (N+1)*b**N*(b-1))
    return l, l + remainder

def enclose(expr):
    l = h = expr[0]
    for p, c in expr.items():
        if p:
            x,y = log_enclosure(p)
            l += min(c*x,c*y)
            h += max(c*x,c*y)
    return l,h

def zeta_interval():
    # Round each positive summand down on an integer grid.
    N = 10**6
    unit = 10**32
    s = sum(unit // (j**3) for j in range(1,N+1))
    return Q(s,unit) + Q(1,2*(N+1)**2), Q(s+N,unit) + Q(1,2*N**2)

def show(name, interval, places=16):
    l,h = interval
    assert 0 < l < h
    def fmt(k):
        u,v = divmod(k, 10**places)
        return f"{u}.{v:0{places}d}"
    print(name, "in", fmt((l * 10**places)//1), "to", fmt(-((-h * 10**places)//1)))

def main():
    i = integral("I")
    ii = integral("II")
    assert i == {0: Q(713,192), 2: Q(4211,108), 3: Q(-13,4), 5: Q(10,9),
                 7: Q(70,9), 13: Q(-208,27), 17: Q(-221,36), 19: Q(-133,108)}
    assert ii == {0: Q(341,192), 2: Q(9,4), 3: Q(-9,2), 5: Q(5,4)}
    l,h = enclose(i)
    x,y = enclose(ii)
    z,w = zeta_interval()
    show("A_I", (l,h))
    show("A_II", (x,y))
    show("zeta(3)", (z,w))
    assert Q("3.314080944144") < l < h < Q("3.314080944145")
    assert Q("0.403664914462") < x < y < Q("0.403664914463")
    c,d = 9*(l+x)/(7*w), 9*(h+y)/(7*z)
    show("9(A_I + A_II)/(7 zeta(3))", (c,d))
    show("margin below 3.976484", (Q("3.976484")-d, Q("3.976484")-c))
    assert z > Q("1.202056903159")
    # An additional check using only the shorter printed decimal bounds.
    coarse = 9*(Q("3.314080944145")+Q("0.403664914463"))/(7*Q("1.202056903159"))
    print("coarse upper bound", coarse)
    print("coarse positive margin", Q("3.976484")-coarse)
    assert d < coarse < Q("3.976484")
    print("PASS")

if __name__ == "__main__":
    main()
