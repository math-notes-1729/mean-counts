"""Exact finite checks for E, including non-primitive outputs and lifting.
No asymptotic inequality is tested by the constants in these finite checks.
"""
from collections import Counter
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from functools import cache

@cache
def factors(n):
    a=[]
    for i in range(2,n+1):
        if n%i==0:
            while n%i==0:
                a.append(i);n//=i
    return a
@cache
def mu(n):
    a=factors(n)
    return 0 if len(a)!=len(set(a)) else (-1)**len(a)
@cache
def div(n):
    return tuple(k for k in range(1,n+1) if n%k==0)
def run_ramanujan():
    counts=Counter()
    for n in range(1,33):
        half=tuple((i,j) for i,j in product(range(n),repeat=2) if gcd(n,i,j)==1)
        for u,v in product(range(-5,6),repeat=2):
            c=Counter((a*u+b*v)%n for a,b in half)
            assert all(c[j]==c[gcd(n,j)%n] for j in range(n))
            by_roots=sum(c[(n//d)%n]*mu(d) for d in div(n))
            target=sum(h*h*mu(n//h) for h in div(gcd(n,u,v)))
            assert by_roots==target
            if gcd(u,v)==1:assert target==mu(n)
            counts["zero" if u==v==0 else "axis" if not u*v else "primitive" if gcd(u,v)==1 else "imprimitive"]+=1
    print("ramanujan",dict(counts))

def run_low():
    counts=Counter()
    for l in range(1,13):
        for n in range(1,13):
            for a,b in product(range(n),repeat=2):
                if gcd(a,b,n)!=1:continue
                modclasses=Counter()
                for i,j,k in product(range(n),repeat=3):
                    if (i*a+j*b)%n==0 and (j*a+k*b)%n==0:
                        g=gcd(n,l)
                        modclasses[(i%g,j%g,k%g)]+=1
                assert sum(modclasses.values())==n
                assert len(modclasses)==g and set(modclasses.values())=={n//g}
                if g>1:
                    for p in set(factors(g)):
                        for x,y in product(range(p),repeat=2):
                            if not x and not y:continue
                            assert any(z%p for z in (a*x,a*y+b*x,b*y))
                            counts["shared"]+=1
                else:
                    counts["coprime"]+=1
    print("low",dict(counts))

def tor(x):
    return min(x%1,(-x)%1)
def get_centers(B,K):
    # Support containing diagonal and non-diagonal matrices. Keep repetitions.
    out=Counter()
    for u in range(1,B//K+2):
        for v,w in product(range(-B,B+1),range(1,B*K+2)):
            d=u*w-v*v
            if not B*B//2<=d<=2*B*B:continue
            for x,y in product(range(d),repeat=2):
                if (u*x+v*y)%d or (v*x+w*y)%d:continue
                if d//gcd(d,x,y)>B/K:out[F(x,d),F(y,d)]+=1
    return out
def lifting():
    totals=Counter()
    for B in (2,3,4,5):
        for K in sorted({1,2,B}):
            points=get_centers(B,K)
            assert points
            totals["labelled"]+=sum(points.values())
            totals["repeated"]+=sum(x*(x-1) for x in points.values())
            for l in (2,3):
                r2=min(F(1,144*l*l*K),F(1,B**5*l*l))
                z2=l*l*r2
                # Search the shorter torus coordinate first. W widens a necessary bound
                # by rounding upward, then every decision uses rational arithmetic.
                W=F(1,1)
                while (2*W/3)**2*K>z2:W*=F(2,3)
                items=sorted((y+t,x,y,n) for (x,y),n in points.items() for t in (-1,0,1))
                keys=[a[0] for a in items]
                assert W<F(1,2) and W*W*K>=z2
                for (a,b),m in points.items():
                    for yp,x,y,n in items[bisect_left(keys,b-W):bisect_right(keys,b+W)]:
                        dx=tor(x-a);dy=abs(yp-b)
                        if dx*dx/K+K*dy*dy>z2:continue
                        totals["close"]+=m*n
                        if a!=x or b!=y:totals["distinct"]+=m*n
                        # Relative shifts only. Each difference has l^2 pairs of lifts.
                        k=0
                        for s,t in product(range(l),repeat=2):
                            u=tor((a-x+s)/l);v=tor((b-y+t)/l)
                            k+=u*u/K+K*v*v<=r2
                        assert k==1,(B,K,l,x,y,a,b,k)
    print("lift",dict(totals))
def grids():
    # LCM sum in Section 3 with sharp positive upper bound for centered boxes.
    count=0
    for U,V in ((1,10),(2,100),(5,50),(19,17),(23,24),(7,7)):
        for Y in (1,2,3,7,13,41):
            J=min(U,V)
            b=lambda i:min(F(1),F(i,Y))
            s=sum(sum(b(h) for h in div(gcd(i,j)))**2 for i in range(1,U+1) for j in range(1,V+1))
            t=sum(b(i)*b(j)*(U//lcm(i,j))*(V//lcm(i,j)) for i in range(1,J+1) for j in range(1,J+1))
            r=sum(b(i)*b(j)*U*V/lcm(i,j)**2 for i in range(1,J+1) for j in range(1,J+1))
            assert s==t<=r
            count+=1
    print("grid cases",count)
if __name__=="__main__":
    run_ramanujan()
    run_low()
    grids()
    lifting()
