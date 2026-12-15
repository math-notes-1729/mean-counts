"""Independent finite check of the statement, without using the paper's coordinates."""
from itertools import permutations
from math import gcd
from pathlib import Path

def check(ok, info):
    if not ok:
        raise ValueError(info)

def triples(m, n):
    # r <= s <= t. The two nonzero residuals successively determine
    # a bound for s and then the unique possible t.
    result = set()
    for r in range(n // m + 1, 3 * n // m + 1):
        u, v = m*r - n, n*r
        for s in range(max(r, v // u + 1), 2 * v // u + 1):
            t, rem = divmod(v*s, u*s - v)
            if rem or t < s:
                continue
            check(m*r*s*t == n*(r*s+r*t+s*t), (m,n,r,s,t))
            result.update(permutations((r,s,t)))
    return result

def trial(p):
    return p >= 2 and all(p % d for d in range(2,p))

def compare(data, second=False):
    rows, sums = {}, {}
    for line in data.splitlines():
        op, *nums = line.split()
        vals = tuple(map(int,nums))
        if op in ('I','II'):
            check(op == ('II' if second else 'I'), line)
            m,n,c = vals
            check((m,n) not in rows, line)
            rows[m,n] = c, []
        elif op == 't':
            rows[m,n][1].append(vals)
        elif op == 's':
            m,X,total,R = vals
            check((m,X) not in sums, line)
            sums[m,X] = total,R
        else:
            raise ValueError(line)
    check(set(rows) == {(m,n) for m in range(1,9) for n in range(1,19)}, 'input set')
    total_rows = 0
    for (m,n),(c,values) in rows.items():
        all3 = triples(m,n)
        if second:
            want = {(x,y,z) for x,y,z in all3 if y%n==z%n==0 and gcd(n,x)==1}
        else:
            want = {(x,y,z) for x,y,z in all3 if x%n==0 and gcd(n,y*z)==1}
        check(c == len(want) == len(values) and want == set(values), (m,n,want,values))
        total_rows += c
    if not second:
        check(set(sums) == {(m,X) for m in range(1,9) for X in (0,1,2,5,12,18)}, 'summation set')
        for (m,X),(s,R) in sums.items():
            actual = sum(rows[m,p][0] for p in range(1,X+1) if trial(p))
            check(s == actual and s <= 2*R+4*X and 2*R <= s+2*X, (m,X,s,R,actual))
    return f'PASS Type {"II" if second else "I"}: {len(rows)} inputs, {total_rows} ordered triples, {len(sums)} prime sums.'

def semantics_source():
    return """import TwoTypes
import EulerRows
import Volumes
open Egyptian
#eval show IO Unit from do
  for p in [2,3,5,7,11,13,17] do
    let ts := Split.allRows p
    for t in ts do IO.println s!"triple {p} {t.x} {t.y} {t.z}"
  for n in [1:17] do
    IO.println s!"grid {n} {Volumes.first n} {Volumes.second n}"
  for pair in [(1,1),(2,2),(4,2),(6,3),(8,2),(12,3),(18,3)] do
    let (n,Y) := pair
    for m in [1:n+1] do
      if n % m == 0 then
        for q in [1:n+1] do
          if n % q == 0 then
            for r in [0:q] do
              let d := Density.density m q r Y
              IO.println s!"mod {n} {m} {q} {r} {d.num} {d.den}"
"""

def semantics(data):
    from fractions import Fraction
    from itertools import product
    from collections import Counter,defaultdict
    from functools import cache
    @cache
    def tables(N,m):
        # Count both families by their equations on full residue rings.
        # Keep the original D in I. Use f for the e-coordinate of II.
        first,second=Counter(),Counter()
        for a,c,f,d in product(range(N),repeat=4):
            if d%m==0 and gcd(c,a*f,N)==1:
                n=(a*d*c-f)%N
                for e in range(N):
                    if (e*f-1-a*a*d)%N==0:
                        first[n]+=1
            if gcd(a,c,N)==1 and gcd(f,a*d,N)==1:
                n=((m*a*c*d-1)*f-m*a*a*d)%N
                if gcd(m,n,N)==1:
                    second[n]+=1
        check(all(m*first[i]==second[i] for i in range(N)),(N,m))
        return second
    seen=set()
    sums=defaultdict(list)
    grids=set()
    for line in data.splitlines():
        code,*fields=line.split()
        args=list(map(int,fields))
        if code=='triple':
            p,x,y,z=args
            sums[p].append((x,y,z))
        elif code=='mod':
            N,m,q,r,b,c=args
            s=N,m,q,r
            check(s not in seen,s)
            seen.add(s)
            E=sum(v for n,v in tables(N,m).items() if n%q==r)
            check(Fraction(q*E,N**4)==Fraction(b,c),(s,E,b,c))
        elif code=='grid':
            n,a,b=args
            H=2*n
            I=II=0
            for x,d,t in product(range(H),repeat=3):
                I+=x+d<H and t<2*x+d
                II+=2*x+d<H and x+t+d<H
            check((a,b)==(I,II) and n not in grids,(n,a,b))
            grids.add(n)
        else:
            raise ValueError(line)
    check(seen=={(N,m,q,r) for N in (1,2,4,6,8,12,18) for m in range(1,N+1) if N%m==0
                 for q in range(1,N+1) if N%q==0 for r in range(q)},'residue coverage')
    check(grids==set(range(1,17)),'grid coverage')
    check(set(sums)=={2,3,5,7,11,13,17},'prime coverage')
    for p,ts in sums.items():
        check(len(ts)==len(set(ts)) and set(ts)==triples(4,p),p)
    return (f'PASS full prime count: {sum(map(len,sums.values()))} ordered triples, including p=2. '
            f'PASS {len(seen)} modular comparisons, {len(grids)} volume grids.')

def integral_source():
    return """import IntegralMean
import MiddleRows
import FirstDensity
open Egyptian
#eval show IO Unit from do
  for j in [0:5] do
    for X in [1:14] do
      let u := IntegralLog.left X j
      let v := IntegralLog.right X j
      IO.println s!"L {X} {j} {u.num} {u.den} {v.num} {v.den}"
  for m in [1,2,4,6] do
    for q in [1,2,4,6] do
      for r in [0:q] do
        let p := Band.reduced m q r
        let c := IntegralLog.coefficient m m q r 7
        let g := IntegralLog.coefficient m 1 1 0 7
        IO.println s!"C {m} {q} {r} {c.num} {c.den} {g.num} {g.den}"
        for X in [1,6,13] do
          let a := Band.count p (Second.F m) X
          let b := Band.count (fun _ => true) (Second.F m) X
          let d := Second.labelSum m X (Band.hi p X)
          let e := Boxes.labelSum m X (Band.hi p X)
          IO.println s!"S {m} {q} {r} {X} {a} {b} {d} {e}"
  for k in [1,2,4,6,9,12] do
    for t in [1:31] do
      let v := FirstDensity.W k t
      let w := FirstDensity.Q k t
      let n := (FirstLift.bases k 1 t 0 (k*t)).length
      IO.println s!"D {k} {t} {v} {w} {n}"
  for i in [0:5] do
    for j in [0:5] do
      for t in [0:7] do
        let n := (OuterDivisor.middle i j t).length
        IO.println s!"M {i} {j} {t} {n}"
"""

def integral_checks(text):
    from fractions import Fraction as Q
    from functools import cache
    from itertools import product
    @cache
    def local(m,q,r,p):
        # Count the four residue coordinates directly, including zero entries.
        good=0
        for a,c,d,e in product(range(p),repeat=4):
            n=((m*a*c*d-1)*e-m*a*a*d)%p
            if gcd(a,c,p)==gcd(e,a*d,p)==gcd(n,m,p)==1 and (q%p or n==r%p):
                good+=1
        return Q(good,p**(3 if q%p==0 else 4))
    def coeff(m,b,q,r):
        v=Q(1,4*m*q)
        for p in (2,3,5,7):
            v*=local(b,q,r,p)
        return v
    @cache
    def sizes(m,n):
        l=triples(m,n)
        return (sum(x%n==0 and gcd(n,y*z)==1 for x,y,z in l),
                sum(y%n==z%n==0 and gcd(n,x)==1 for x,y,z in l))
    seen=set()
    for line in text.splitlines():
        op,*args=line.split()
        v=list(map(int,args))
        if op=='L':
            X,j,a,b,c,d=v
            R=2**(j+1)
            left=sum((Q(1,i) for i in range(R,R*X)),Q(0))
            check(Q(a,b)==left and Q(c,d)==left-Q(1,R)+Q(1,R*X),line)
            key=(op,X,j)
        elif op=='C':
            m,q,r,a,b,c,d=v
            check(Q(a,b)==coeff(m,m,q,r) and Q(c,d)==coeff(m,1,1,0),line)
            key=(op,m,q,r)
        elif op=='S':
            m,q,r,X,a,b,d,e=v
            l=range(1,X+1)
            reduced=[n for n in l if n%q==r and gcd(m,n)==1]
            band=[n for n in reduced if 2*n>X]
            check([a,b,d,e]==[sum(sizes(m,n)[t] for n in xs)
                for t,xs in ((1,reduced),(1,l),(1,band),(0,band))],line)
            key=(op,m,q,r,X)
        elif op=='D':
            k,t,a,b,n=v
            direct=sum(1 for x in range(1,k*t+1) if x%k==1%k and gcd(x,t)==1)
            check(n==direct and Q(a,b)==Q(direct,k*t),line)
            key=(op,k,t)
        elif op=='M':
            i,j,t,n=v
            def block(k): return range(2**k,2**(k+1))
            check(n==sum((a*a*D+1)%f==0 for a,D,f in product(block(i),block(j),block(t))),line)
            key=(op,i,j,t)
        else:
            raise ValueError(line)
        check(key not in seen,key)
        seen.add(key)
    samples={(m,q,r) for m in (1,2,4,6) for q in (1,2,4,6) for r in range(q)}
    expect={('L',x,j) for x in range(1,14) for j in range(5)}
    expect|={('C',*s) for s in samples}
    expect|={('S',*s,x) for s in samples for x in (1,6,13)}
    expect|={('D',k,t) for k in (1,2,4,6,9,12) for t in range(1,31)}
    expect|={('M',i,j,t) for i,j,t in product(range(5),range(5),range(7))}
    check(seen==expect,'new endpoint sample coverage')
    return 'PASS 65 integral brackets, 52 coefficient pairs, 156 actual sum comparisons, 175 divisor boxes, 180 coprime densities.'

if __name__ == '__main__':
    import sys
    print(compare(Path(sys.argv[1]).read_text(encoding='utf8'), '--second' in sys.argv))
