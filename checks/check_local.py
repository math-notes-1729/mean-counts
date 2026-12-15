"""Exhaust local rows in Sections 6 and 7. Python 3.10+, standard library."""
from itertools import product
from math import gcd, lcm
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Do not use -O")

def matching(p, N, m):
    """Compare the bijection and both marginal counts, for each n modulo N."""
    def unit(x):
        return x % p != 0
    def inv(x):
        return pow(x,-1,N)
    left, right, free = [0]*N, [0]*N, [0]*N
    rows = set()
    for a,c,d,f in product(range(N), repeat=4):
        if gcd(a,c,p) == 1 and gcd(f,a*d,p) == 1:
            n = (m*a*d*(c*f-a)-f)%N
            free[n] += 1
            if gcd(n,m,p) == 1:
                right[n] += 1
        if not (unit(c) or (unit(a) and unit(f))):
            continue
        # For each (a,d,f), solve ef=1+ma^2d in the full residue ring.
        z = 1+m*a*a*d
        g = gcd(f,N)
        if z % g:
            continue
        h = N//g
        e0 = ((z//g)*pow(f//g,-1,h))%h if h > 1 else 0
        n = (m*a*d*c-f)%N
        for e in range(e0,N,h):
            left[n] += 1
            if unit(f):
                C,D = ((c+a)*inv(f))%N,d
                back = ((C*f-a)%N, D, ((1+m*a*a*D)*inv(f))%N)
            else:
                C,D = e,(d*c*inv(e*f-a))%N
                d0 = ((C*f-1)*inv(m*a*a))%N
                back = ((D*(C*f-a)*inv(d0))%N, d0, C)
            assert back == (c,d,e)
            assert gcd(a,C,p) == gcd(f,m*a*D,p) == 1
            assert (m*a*D*(C*f-a)-f)%N == n
            key = (a,C,D,f)
            assert key not in rows
            rows.add(key)
    assert left == right and len(rows) == sum(right)
    v,u = N//p,N-N//p
    for n,cnt in enumerate(left):
        expected = (N**3-v**3 if unit(n) else u**3) if unit(m) else (
                    N*(N**2-v**2) if unit(n) else 0)
        assert expected == cnt, (p,N,m,n,cnt,expected)
    assert sum(free) == N*u*u*(N+2*v)
    return sum(left)

def lifts():
    """Test W0 by explicit unit classes and inclusion-exclusion for G dividing M."""
    cases = zeros = 0
    for M in range(1,11):
        for G in range(1,M+1):
            if M%G:
                continue
            H = [h for h in range(1,G+1) if G%h == 0]
            mu = {1:1}
            for h in H[1:]:
                mu[h] = -sum(mu[d] for d in H if d<h and h%d==0)
            rad = max(d for d in H if mu[d])
            for q in (1,2,4,6,9):
                K = lcm(M*rad,q)
                units = [n for n in range(K) if gcd(n,K)==1]
                for a,b in product(range(M),range(q)):
                    if gcd(a,M)>1 or gcd(b,q)>1:
                        continue
                    V=[(n-a)//M for n in units if n%M==a and n%q==b]
                    for t in range(G):
                        observed = Q(sum(gcd(t+i,G)==1 for i in V),len(units))
                        expanded = Q()
                        for h in H:
                            k=lcm(M*h,q)
                            if mu[h] and (a-M*t-b)%gcd(M*h,q)==0:
                                expanded += Q(mu[h],sum(gcd(i,k)==1 for i in range(k)))
                        assert observed == expanded
                        cases += 1
                        zeros += observed==0
    assert 0 < zeros < cases
    return cases, zeros

def guard():
    for j in range(2,12):
        P=2**j
        A,D,F=P,P**8,P**6
        assert F<=D//P and A*A*D<P**2*F**2
        assert 1+8*A*A*D < F**2
    assert Q(9,7)*Q(13383885091609,3600000000000)/Q(12020567,10000000) < Q(39764839,10**7) < Q(3976484,10**6)

if __name__ == "__main__":
    cases = rows = 0
    for p,N in ((2,2),(2,4),(2,8),(2,16),(3,3),(3,9),(5,5),(7,7)):
        for m in sorted({0,1,2,3,p,p*p}):
            rows += matching(p,N,m)
            cases += 1
    print("Local matching, cases and reduced rows:",cases,rows)
    print("Progression lifts, cases and zero masses:",*lifts())
    guard()
    print("PASS separation counterexamples and strict decimal gap")
