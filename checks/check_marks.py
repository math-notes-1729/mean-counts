"""Exact finite author checks of the local algebra in the distribution section."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod

X = 1024
small = (2, 3, 5)
rad = prod(small)
def divisors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i

def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

def local(typ,p,u):
    if typ == 1:
        for a,d,e in product(range(p),repeat=3):
            b = u*e-a
            w = (4*a*a*d+1)%p
            fs = [w*pow(e,-1,p)%p] if e else ([] if w else range(p))
            for f in fs:
                yield a,b,u,d,e,f,4*a*d*u-f
    else:
        for a,c,d in product(range(p),repeat=3):
            b = c*u-a
            yield a,b,c,d,u,4*a*c*d-1,4*a*b*d-u

def test_local(typ,p):
    good = units = 0
    free = [i for i in range(7) if i != (2 if typ==1 else 4)]
    for u in range(p):
        cnt = 0
        ones = [0]*7
        pairs = [[0]*7 for _ in range(7)]
        for row in local(typ,p,u):
            cnt += 1
            a,b,c,d,e,f,n = row
            zero = [j for j,z in enumerate(row) if z%p==0]
            for j in zero:
                ones[j] += 1
            for i,j in combinations(zero,2):
                pairs[i][j] += 1
            ok = (gcd(c,a*f,p)==1 if typ==1 else
                  gcd(a,c,p)==gcd(e,a*d,p)==1)
            good += ok
            units += ok and n%p!=0
        assert cnt == (p**3-p if typ==1 else p**3)
        if u:
            assert ones[-1]==(p-1)**2
            assert max(abs(ones[i]*p-cnt) for i in free)<=2*p**2
            assert max(pairs[i][j] for i,j in combinations(free,2))<=p
        else:
            assert ones[-1]==(p*(p-1) if typ==1 else 2*p*p-p)
            assert max(ones[j]*p for j in free)<=2*cnt
    assert good == p*(p-1)**2*(p+2)
    assert units == (p-1)*(p**3-1)

def test_two():
    one = sum(1 for a,c,e,f in product(range(4),repeat=4)
              if e*f%4==1 and gcd(a,c,2)==1)
    two = sum(1 for a,c,d,e in product(range(2),repeat=4)
              if e and gcd(a,c,2)==1)
    assert F(one*4*2,4**4)==F(two*2,2**4)==F(3,4)

def ambient(typ):
    # n >= 4acd * 3/8 in I and n >= 4acde / 4 in II.
    for a in range(1,X+1):
        for d in range(1,X//a+1):
            for c in range(1,X//(a*d)+1):
                if typ==1:
                    es = divisors(4*a*a*d+1)
                else:
                    es = range(1,X//(a*d*c)+1)
                for e in es:
                    b = c*e-a
                    if b<a:
                        continue
                    f = (4*a*a*d+1)//e if typ==1 else 4*a*c*d-1
                    n = 4*a*c*d-f if typ==1 else 4*a*b*d-e
                    if X//2<n<=X and n%2:
                        yield a,b,c,d,e,f,n

def true(typ,row):
    a,b,c,d,e,f,n = row
    return gcd(c,a*f)==1 if typ==1 else gcd(a,c)==gcd(e,a*d)==1

def labels(i,row):
    a,b,c,d,e,f,n = row
    b0 = c*e-a
    assert b0==b
    if i==1:
        return (a,d,f),4*a*d,-f,a
    if i==2 and gcd(a,c)==gcd(a*c*4,f)==1:
        # n=-f+4ac d and an=-c (mod f).
        d0 = (-c*pow(4*a*a*c,-1,f))%f
        return (a,c,f),4*a*c*f,-f+4*a*c*d0,1
    if i==3 and gcd(4*c*d,f)==1:
        t = a%f
        assert (4*d*t*t+1)%f==0
        return (c,d,f,t),4*c*d*f,-f+4*c*d*t,c
    if i==4 and gcd(a,c*e)==gcd(4,e)==1:
        return (a,c,e),4*a*b,-pow(e,-1,4*a*b),1
    if i==5 and gcd(4*a*d,e)==1:
        return (a,d,e),4*a*d*e,-4*a*a*d-e,a
    if i==6 and gcd(a,c)==1:
        return (a,c,d),4*a*c*d-1,-4*a*a*d,1
    if i==7 and gcd(a,c*e)==gcd(4,e)==1:
        return (a,c,e),4*a*b,-e,1

def recover(i,label,n):
    if i==1:
        a,d,f = label
        e,c = F(4*a*a*d+1,f),F(n+f,4*a*d)
    if i==2:
        a,c,f = label
        d = F(n+f,4*a*c)
        e = (4*a*a*d+1)/f
    if i==3:
        c,d,f,t = label
        a = F(n+f,4*c*d)
        e = (4*a*a*d+1)/f
    if i in (4,7):
        a,c,e = label
        b = c*e-a
        d = F(n*e+1 if i==4 else n+e,4*a*b)
        f = 4*a*c*d-(n if i==4 else 1)
    if i==5:
        a,d,e = label
        c = F(n+4*a*a*d+e,4*a*d*e)
        f = 4*a*c*d-1
    if i==6:
        a,c,d = label
        f = 4*a*c*d-1
        e = F(n+4*a*a*d,f)
    return a,c*e-a,c,d,e,f,n

def variable(i,row):
    return int(row[0] if i==3 else row[2])

def first_root(i,label,M,n0,G):
    # Test the integer polynomial coefficients, including quadratic terms.
    rows = [recover(i,label,n0+M*r) for r in range(4)]
    at_zero = recover(i,label,0)
    for j,vals in enumerate(zip(*rows)):
        x,y,z,w = vals
        a = F(z-2*y+x,2)
        b = y-x-a
        assert all(F(v).denominator==1 for v in (a,b,x))
        assert w==x+3*b+9*a
        assert M*M*at_zero[j]==M*M*x-M*b*n0+a*n0*n0
        if j<6:
            assert at_zero[j]>0
    intercept = variable(i,rows[0])
    step = variable(i,rows[1])-intercept
    assert M%G==0 and gcd(step,G)==1 and gcd(M,n0)==1
    return intercept,step

def test_lifts(M,n0,G,v0,slope):
    # Exact local class weights on primes 2,3,5.  In model B use Y=3.
    def unit_weight(m):
        return prod(F(p,p-1) for p in small if m%p==0)
    def mob(h):
        return (-1)**sum(h%p==0 for p in small)
    ga = gcd(G,rad)
    assertions = overlaps = 0
    for mode in ('A','B'):
        sieve = rad if mode=='A' else 6
        weight = unit_weight(sieve)
        ok = [r for r in range(rad)
              if gcd(n0+M*r,sieve)==gcd(v0+slope*r,ga)==1]
        predicted = unit_weight(gcd(M,sieve))/unit_weight(ga)
        assert F(len(ok),rad)*weight==predicted
        for point_d in divisors(rad):
            for point in range(point_d):
                expected = F(sum(r%point_d==point for r in ok),rad)*weight
                value = F(0)
                for h in divisors(ga):
                    k = lcm(point_d,h,1 if mode=='A' else sieve)
                    if gcd(point_d,h)>1:
                        overlaps += 1
                    for r in range(point,k,point_d):
                        if (v0+slope*r)%h:
                            continue
                        if mode=='A':
                            if gcd(n0+M*r,k)==1:
                                value += mob(h)*unit_weight(M*k)/k
                        elif gcd(n0+M*r,sieve)==1:
                            value += mob(h)*weight/k
                assert value==expected
                assertions += 1
    return assertions,overlaps

def test_line(i,rows):
    typ = 1 if i<=4 else 2
    genuine = {row for row in rows if true(typ,row)}
    labs = {x for row in rows if (x:=labels(i,row)) is not None}
    found = set()
    states = {}
    for label,M,n0,G in sorted(labs):
        n0 %= M
        v0,step = first_root(i,label,M,n0,G)
        states.setdefault((gcd(M,rad),gcd(G,rad)),(M,n0,G,v0,step))
        for n in range(X//2+1+(n0-X//2-1)%M,X+1,M):
            if n%2==0:
                continue
            row = recover(i,label,n)
            if min(row)<=0 or row[1]<row[0] or gcd(variable(i,row),G)>1:
                continue
            assert all(F(v).denominator==1 for v in row)
            row = tuple(map(int,row))
            assert row not in found and row in rows
            found.add(row)
    assert genuine<=found
    assert {row for row in found if prime(row[-1])}=={row for row in genuine if prime(row[-1])}
    extras = found-genuine
    assert not extras or i in (1,4,6,7)
    for a,b,c,d,e,f,n in extras:
        bad = gcd(c,f) if typ==1 else gcd(e,a*d)
        assert bad>1 and n%bad==0
    checks = [test_lifts(*x) for x in states.values()]
    print(i,len(labs),len(genuine),sum(prime(row[-1]) for row in genuine),
          len(extras),sum(x for x,y in checks),sum(y for x,y in checks))

if __name__=='__main__':
    assert __debug__
    test_two()
    for typ in (1,2):
        for p in (3,5,7,11,13,17,19):
            test_local(typ,p)
    print('local checks passed, types I and II at 2,3,5,7,11,13,17,19')
    print('line labels genuine prime extra point_tests overlapping_terms')
    for typ,lines in ((1,range(1,5)),(2,range(5,8))):
        rows = set(ambient(typ))
        for i in lines:
            test_line(i,rows)
