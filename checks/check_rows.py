"""Regression test using exact Egyptian triples, and tests of divisor splits."""
from collections import Counter
from math import gcd,isqrt,prod
from itertools import product
from fractions import Fraction as F
from functools import cache

@cache
def fac(n):
    a=[];p=2
    while p*p<=n:
        while not n%p:a.append(p);n//=p
        p+=1
    if n>1:a.append(n)
    return tuple(a)
def div(n):
    a=[1]
    for p,m in Counter(fac(n)).items():
        a=[x*p**j for x in a for j in range(m+1)]
    return sorted(a)
def direct(m,p):
    # first denominator is p*x0, so the other two sum to (m*x0-1)/(p*x0)
    # Independent enumeration fixes y<=z. Since x>=p and z>=y, y<=2p/(m-1)
    # for m>=2. For m=1 positivity forces x>=2p and y<=4p.
    sols=set()
    for y in range(p//m+1,(2*p//(m-1) if m>1 else 4*p)+1):
        if y%p==0:continue
        a=m*y-p;b=p*y
        # (a x-b)(a z-b)=b^2. The first factor is a multiple of p.
        for h in div(b*b//p):
            r=p*h;s=b*b//r
            if (b+r)%a or (b+s)%a:continue
            x=(b+r)//a;z=(b+s)//a
            if x%p==0 and y<=z and z%p:sols.add((x,y,z))
    return sols

def rows():
    cnt=Counter()
    for p in range(2,132):
        if len(fac(p))!=1:continue
        sets={m:set() for m in range(1,13)}
        for a in range(1,4*p+1):
            for D in range(1,4*p//a+1):
                N=a*a*D+1
                for f in div(N):
                    if (p+f)%(a*D):continue
                    c=(p+f)//(a*D);e=N//f
                    if gcd(c,a*f)>1 or c*e<2*a:continue
                    t=min(e,f);h=N//t
                    # Input to the integral orbit.
                    assert t*D*h-(a*D)**2==D
                    assert t*h-a*D*a==1
                    b=c*e-a
                    assert p*e+1==a*b*D and f*b==p*a+c
                    for m in sets:
                        if D%m:continue
                        d=D//m
                        tup=(p*a*b*d,a*c*d,b*c*d)
                        assert tup not in sets[m]
                        sets[m].add(tup)
                        assert sum(F(1,n) for n in tup)==F(m,p)
                        cnt["e=f" if f==e else "f<e" if f<e else "f>e"]+=1
                        if b==a:cnt["tie"]+=1
        for m,known in sets.items():
            assert known==direct(m,p),(p,m)
            assert all(tuple(z*m for z in row) in sets[1] for row in known)
            cnt["cases"]+=1;cnt["rows"]+=len(known)
    print("Type I",dict(cnt))

def first_cross():
    cnt=Counter()
    for n in range(1,12001):
        ps=fac(n)
        for H in (2,4,10,16,31,64):
            if n<=H:continue
            B=1
            for i,p in enumerate(ps):
                B*=p
                if B>H:break
            if p>H:
                assert B//p<=H
                cnt["large"]+=1;continue
            assert H<B<=H*H
            sel=[b for b in div(B) if b*b>H]
            assert 2*len(sel)>=len(div(B))
            for b in sel:
                for r in div(n//B):
                    if r>H:break
                    assert n%(b*r)==0
                    cnt["br"]+=1
                    if gcd(b,r)>1:cnt["shared"]+=1
            cnt["cross"]+=1
    print("first crossing",dict(cnt))

if __name__=="__main__":
    rows()
    first_cross()
