"""Separate integration by the volume below a moving threshold.
The only common code with integrate.py is used for the final comparison.
"""
from fractions import Fraction as R
from itertools import combinations
from collections import defaultdict
from math import lcm,gcd
from functools import cache

# Affine functions in a,gamma,r, ordered as (const,a,gamma,r).
def plus(*ts):return tuple(map(sum,zip(*ts)))
def scale(k,t):return tuple(k*v for v in t)
def minus(s,t):return plus(s,scale(-1,t))
def prim(t):
    n=lcm(*(x.denominator for x in t));v=[int(n*x) for x in t]
    d=gcd(*v)
    return tuple(x//d for x in v) if d else (0,)*4

unit,a,g,r=[tuple(R(i==j) for j in range(4)) for i in range(4)]
o=scale(0,a)
d=minus(minus(unit,a),g)
w=minus(scale(4,r),g)
b=scale(R(1,2),d)
base=[a,g,d,minus(r,g)]
def pieces(j):
    if j==2:
        return base,[o,minus(d,r)],[r,d,minus(unit,scale(2,a))]
    lo=[o,minus(a,r),minus(d,r)]
    hi=[unit,plus(scale(2,a),d),plus(scale(2,a),r)]
    if j==0:return base,lo,hi
    top=base+[minus(b,w),minus(minus(a,b),w)]
    lo.append(plus(b,w));hi.append(minus(plus(scale(2,a),b),w))
    if j<0:hi.append(minus(plus(a,b),w))
    else:lo.append(plus(a,b,w))
    return top,lo,hi
def solve(rows):
    c=[list(map(R,t)) for t in rows]
    n=len(c)
    for i in range(n):
        k=next((k for k in range(i,n) if c[k][i]),None)
        if k is None:return None
        c[i],c[k]=c[k],c[i]
        s=c[i][i];c[i]=[x/s for x in c[i]]
        for k in range(n):
            if k!=i and c[k][i]:c[k]=[x-c[k][i]*y for x,y in zip(c[k],c[i])]
    return tuple(z[-1] for z in c)

def breaks(j):
    hs,lo,hi=pieces(j)
    # Coordinates (a,gamma,r,theta). A breakpoint must be a 4D vertex.
    rows=[tuple(t[1:])+(0,-t[0]) for t in hs]
    rows+=[tuple(-x for x in t[1:])+(1,t[0]) for t in lo]
    rows+=[tuple(t[1:])+(-1,-t[0]) for t in hi]
    out={R(0),R(1,2)}
    for sel in combinations(rows,4):
        sol=solve(sel)
        if sol is None or not 0<sol[2]<R(1,2):continue
        if all(sum(x*y for x,y in zip(sol,t))>=t[-1] for t in rows):out.add(sol[2])
    return sorted(out)
def value(t,p):return t[0]+t[1]*p[0]+t[2]*p[1]
def clip(poly,t):
    res=[]
    for u,v in zip(poly,poly[1:]+poly[:1]):
        x,y=value(t,u),value(t,v)
        if x>=0:res.append(u)
        if x*y<0:res.append(tuple((x*j-y*i)/(x-y) for i,j in zip(u,v)))
    return res
start=[(R(0),R(0)),(R(1),R(0)),(R(0),R(1))]
def volume(j,x):
    hs,lo,hi=pieces(j)
    sub=lambda t:(t[0]+t[3]*x,t[1],t[2])
    lo=list(dict.fromkeys(map(sub,lo)));hi=list(dict.fromkeys(map(sub,hi)))
    initial=start
    for h in hs:initial=clip(initial,sub(h))
    total=R(0)
    for l in lo:
        pg=initial
        for t in lo:
            if l!=t:pg=clip(pg,minus(l,t))
        if len(pg)<3:continue
        for u in hi:
            length=minus(u,l)
            q=clip(pg,length)
            for t in hi:
                if u!=t:q=clip(q,minus(t,u))
            if len(q)<3:continue
            # Signed area and both first moments by oriented edge integrals.
            for v,z in zip(q,q[1:]+q[:1]):
                delta=v[0]*z[1]-z[0]*v[1]
                total+=delta*(length[0]+value(length,v)+value(length,z))/6
    assert total>=0
    return total

@cache
def factor(k):
    p=2;q=[]
    while k>1:
        while k%p==0:k//=p;q.append(p)
        p+=1
    return q
def inc(c,x,y):
    if x==0:c[0]+=y;return
    for p in factor(x.numerator):c[p]+=y
    for p in factor(x.denominator):c[p]-=y
def finish(c):return {p:x for p,x in c.items() if x}
def layer(j,c,sg):
    cuts=breaks(j)
    old=R(0)
    for l,h in zip(cuts,cuts[1:]):
        pts=[(l*i+h*(5-i))/5 for i in range(1,5)]
        f0,f1,f2,f3=solve([(R(1),x,x*x,x**3,volume(j,x)) for x in pts])
        f=lambda x:f0+f1*x+f2*x*x+f3*x**3
        assert f(l)==old
        assert f((l+h)/2)==volume(j,(l+h)/2)
        old=f(h)
        if not l:
            c[-1]-=2*sg*f1 # coefficient of log(lower cutoff)
            inc(c,h,2*sg*f1)
        else:inc(c,h/l,2*sg*f1)
        c[0]+=sg*(4*f2*(h-l)+3*f3*(h*h-l*l))
    print("piece",j,"breaks"," ".join(str(x) for x in cuts),"mass",old)
    return sg*old

def run(II):
    c=defaultdict(R)
    exact=R(11 if II else 23,192)
    c[0]=exact
    rest=layer(2,c,1) if II else layer(0,c,1)+layer(-1,c,-1)+layer(1,c,-1)
    assert not c[-1]
    assert rest+exact==(R(1,8) if II else R(5,12))
    print("II" if II else "I","prime log coefficients"," ".join(f"{p}:{x}" for p,x in sorted(finish(c).items())))
    return finish(c)

if __name__=="__main__":
    expected={True:run(True),False:run(False)}
    import integrate
    for II,label in [(True,"II"),(False,"full")]:
        observed=defaultdict(R)
        for k,v in integrate.integrate(label).items():inc(observed,k,v)
        assert finish(observed)==expected[II]
    print("two methods match exactly (rationals and all prime logarithms)")
