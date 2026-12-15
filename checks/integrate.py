"""Exact rational polytopes. All bounds on transcendental numbers use Fractions.
No dependency outside the Python standard library. See Section 8 of the paper.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations,product
from math import comb,gcd,lcm,prod

def add(*xs):return tuple(map(sum,zip(*xs)))
def mul(k,x):return tuple(k*a for a in x)
def sub(x,y):return add(x,mul(-1,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def val(h,x):return dot(h[:3],x)+h[3]
def cross(a,b):
    x,y,z=a;u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)
def det(a,b,c):return dot(a,cross(b,c))
def normal(h):
    h=mul(lcm(*(v.denominator for v in h)),h)
    d=gcd(*map(int,h))
    return tuple(int(i)//d for i in h) if d else (0,)*4

@cache
def vertex(a,b,c):
    A,B,C=a[:3],b[:3],c[:3];d=det(A,B,C)
    if not d:return None
    top=add(mul(-a[3],cross(B,C)),mul(-b[3],cross(C,A)),mul(-c[3],cross(A,B)))
    return tuple(F(t,d) for t in top)

def convex(points,h):
    omit=next(i for i in range(3) if h[i])
    j,k=[i for i in range(3) if i!=omit]
    ps=sorted(points,key=lambda p:(p[j],p[k]))
    def half(seq):
        g=[]
        for p in seq:
            while len(g)>=2:
                a,b=g[-2:]
                if (b[j]-a[j])*(p[k]-a[k])>(b[k]-a[k])*(p[j]-a[j]):break
                g.pop()
            g.append(p)
        return g[:-1]
    return half(ps)+half(ps[::-1])

@cache
def tetra(hs):
    if any(mul(-1,h) in hs for h in hs):return ()
    pts=set()
    for triple in combinations(hs,3):
        x=vertex(*triple)
        if x is not None and x not in pts and all(val(h,x)>=0 for h in hs):pts.add(x)
    if len(pts)<4:return ()
    o=min(pts)
    out=[]
    for h in hs:
        if val(h,o)==0:continue
        face=[x for x in pts if not val(h,x)]
        if len(face)<3:continue
        ps=convex(face,h)
        for i in range(1,len(ps)-1):
            a,b,c=ps[0],ps[i],ps[i+1]
            J=abs(det(sub(a,o),sub(b,o),sub(c,o)))
            if J:out.append(((o,a,b,c),J))
    return tuple(out)
def cut(hs):
    ns=set(map(normal,hs))
    ns.discard((0,)*4)
    return tetra(tuple(sorted(ns)))

# A linear combination of 1 (key 0) and log(x) (key x>0).
def accum(c,k,t):
    for i,v in t.items():c[i]+=k*v
@cache
def dd(xs):
    # Hermite divided difference of x^2 log(x)/2.
    x=xs[0];n=len(xs)-1
    if x!=xs[-1]:
        c=Counter()
        accum(c,1/(xs[-1]-x),dd(xs[1:]))
        accum(c,-1/(xs[-1]-x),dd(xs[:-1]))
        return c
    if x==0:
        assert n<=1,"non-integrable facet"
        return {}
    if n==0:return {x:x*x/2}
    if n==1:return {0:x/2,x:x}
    if n==2:return {0:F(3,4),x:F(1,2)}
    return {0:1/(6*x)}

def logs(x,N=60):
    y=(x-1)/(x+1)
    assert 0<=y<=F(1,3)
    s=2*sum(y**(2*i+1)/(2*i+1) for i in range(N))
    return s,s+2*y**(2*N+1)/((2*N+1)*(1-y*y))
@cache
def ln(x):
    assert x>0
    r=F(x);k=0
    while r<1:r*=2;k-=1
    while r>=2:r/=2;k+=1
    a,b=logs(r);p,q=logs(F(2))
    return a+min(k*p,k*q),b+max(k*p,k*q)
def bounds(c):
    a=b=F(c[0])
    for x,k in c.items():
        if x==0 or not k:continue
        lo,hi=ln(x)
        a+=min(k*lo,k*hi);b+=max(k*lo,k*hi)
    return a,b
def zeta3():
    N=100
    s=sum(sum(F((-1)**k*comb(i,k),(k+1)**3) for k in range(i+1))/2**(i+1) for i in range(N))
    return s*4/3,(s+F(1,2**N))*4/3
def show(b,places=12):
    a,b=b
    assert a<=b and b-a<F(1,10**(places+3))
    def fmt(n):
        u,v=divmod(n,10**places)
        return f"{u}.{v:0{places}d}"
    return "["+fmt(a*10**places//1)+", "+fmt(-(-b*10**places//1))+"]"

A,D,T,I=[tuple(F(i==j) for j in range(4)) for i in range(4)]
G=sub(I,add(A,D));E=sub(add(mul(2,A),D),T)
dom=[A,D,T,G,E,sub(I,T)]
scores=[G,sub(D,T),sub(A,T),sub(T,mul(2,A))]
dom2=[A,D,T,sub(G,T),sub(I,add(mul(2,A),T))]
scores2=[D,T,sub(G,T)] # second coordinate is gamma, third is delta

def integrate(kind):
    main=Counter();vol=Counter();cells=Counter()
    def take(region,name,score=None):
        blocks=cut(region)
        if blocks:cells[name]+=1
        for pts,j in blocks:
            vol[name]+=j/6
            if score is None:main[0]+=j/6
            else:
                xs=tuple(sorted(val(score,p) for p in pts))
                assert xs[0]>=0 and xs[2]>0
                accum(main,2*j,dd(xs))
    II=kind=="II"
    base,s=(dom2,scores2) if II else (dom,scores)
    for k,w in enumerate(s):
        take(base+[sub(mul(2,w),I)],"BV"+str(k))
        rest=base+[sub(w,u) for u in s if w!=u]+[sub(I,mul(2,w))]
        if II:
            take(rest,"BT",w);continue
        for tau,other in [(T,E),(E,T)]:
            for da,dd0 in product([False,True],repeat=2):
                ha,hd=sub(A,tau),sub(D,tau)
                row=rest+[sub(other,tau),ha if da else mul(-1,ha),hd if dd0 else mul(-1,hd)]
                if not cut(row):continue
                v=sub(add(A,mul(F(1,2),D)),tau)
                if kind in ("basic","with_c") and (da or dd0):
                    take(row,"BT",w);continue
                if da:v=sub(v,ha)
                if dd0:v=sub(v,hd)
                matrix=mul(F(1,4),v if kind=="basic" else add(v,G))
                take(row+[sub(w,matrix)],"BT",w)
                take(row+[sub(matrix,w)],"extended" if da or dd0 else "matrix",matrix)
    assert sum(vol.values())==(F(1,8) if II else F(5,12)),vol
    assert [vol["BV"+str(i)] for i in range(len(s))]==([F(1,48),F(1,64),F(1,48)] if II else [F(1,16),F(1,48),F(1,48),F(1,64)])
    assert all(isinstance(x,(F,int)) for x in main.values())
    print(kind,"vol"," ".join(f"{k}={v}" for k,v in sorted(vol.items())))
    print(kind,"integral",show(bounds(main)),sum(cells.values()),"cells")
    return main
if __name__=="__main__":
    assert dd((F(2),)*4)=={0:F(1,12)}
    assert dd((F(0),F(0),F(1),F(1)))[0]==F(1,2)
    z1,z2=zeta3()
    print("zeta3",show((z1,z2)))
    two=integrate("II")
    totals=[]
    for kind in ("basic","with_c","full"):
        one=integrate(kind)
        part=one.copy();accum(part,F(1),two)
        lo,hi=bounds(part)
        totals.append((lo,hi))
        print(kind,"ordered m=4 all",show((9*lo/(7*z2),9*hi/(7*z1))))
        if kind=="full":
            for label,c in (("I",one),("II",two)):
                a,b=bounds(c)
                print(label,"fixed position m=4",show((3*a/(7*z2),3*b/(7*z1))))
                print(label,"rational + logs"," ".join(f"{k}:{v}" for k,v in sorted(c.items()) if v and k!=1))
    assert all(q[1]<p[0] for p,q in zip(totals,totals[1:]))
