"""Integer tests of b_gamma, its local geometric identity, orbit fibres and sieve.
Use exact phase histograms and root-order cancellations, no floating point.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd,prod
from check_energy import div,mu,factors

def vectors(l):return product(range(l),repeat=2)
def matrices(l):return product(range(l),repeat=3)
def mv(m,v):
    a,b,d=m;x,y=v
    return (a*x+b*y,b*x+d*y)
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def mod(x,l):return tuple(a%l for a in x)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def mul(i,x):return tuple(i*a for a in x)
def phase():
    counts=Counter()
    for l,n in product(range(1,7),repeat=2):
        g=gcd(l,n)
        ws={x:[w for w in vectors(l) if mod(mul(n,w),l)==x] for x in vectors(l)}
        for v in vectors(n):
            if gcd(n,*v)!=1:continue
            for m in matrices(l):
                lifts=[]
                if mod(mv(m,v),g)==(0,0):
                    for a in matrices(n):
                        M=add(m,mul(l,a))
                        if mod(mv(M,v),n)==(0,0):lifts.append(M)
                    assert len(lifts)==n*g*g
                for x in vectors(l):
                    c=Counter(dot(v,mv(M,x))%(n*l) for M in lifts)
                    c.subtract({j:n*k for j,k in Counter(n*dot(v,mv(m,w))%(n*l) for w in ws[x]).items()})
                    if all(t==0 for t in c.values()):
                        counts["matching"]+=1
                    else:
                        # Left or right vanishes by a complete cycle of nonzero shifts
                        assert not lifts or not ws[x]
                        assert any(all(c[i]==c[(i+d)%(n*l)] for i in range(n*l)) for d in div(n*l) if d<n*l)
                        counts["cancellation"]+=1
    print("phase b_gamma",dict(counts))

def geometric():
    tests=0
    for l in range(1,101):
        # local p^2-radial law truncated at the exact valuation of l
        for p in set(factors(l)):
            a=factors(l).count(p);q=p**a
            out=Counter()
            for v in vectors(q):
                if gcd(q,*v)>1:continue
                for i in range(a+1):
                    weight=(p*p-1)*p**(2*(a-i-1)) if i<a else 1
                    out[mod(mul(p**i,v),q)]+=weight
            assert len(out)==q*q and set(out.values())=={q*q-(q//p)**2}
            tests+=1
    print("geometric",tests)

def fibres():
    stats=Counter()
    for l in range(1,17):
        V={(a,d,t,h) for a,d,t,h in product(range(l),repeat=4) if (t*h-a*a*d-1)%l==0}
        assert len(V)==l**3*prod(p*p-1 for p in set(factors(l)))//prod(p*p for p in set(factors(l)))
        if l>1 and len(factors(l))==1:
            for c,orient in product(range(l),(2,3)):
                hits=sum((c*v[0]*v[1]-v[orient])%l==0 for v in V)
                assert hits==(l-1)**2 if c else hits==l*(l-1)
                stats['sieve']+=1
        zs=[(1,0),(1,1),(2,3)]
        for z in zs:
            rows={}
            for x in vectors(l):
                for m in matrices(l):
                    u=mod(mv(m,x),l)
                    if (dot(u,z)-1)%l:continue
                    a=x[1]*z[0]-x[0]*z[1]
                    tup=mod((a,m[0]*m[2]-m[1]**2,dot(x,u),dot(z,mv(m,z))),l)
                    rows.setdefault(u,Counter())[tup]+=1
            assert len(rows)==l
            for row in rows.values():
                assert set(row)==V and max(row.values())==1
                stats["fibres"]+=1
                stats["points"]+=len(row)
    print("orbit",dict(stats))

if __name__=="__main__":
    phase()
    geometric()
    fibres()
