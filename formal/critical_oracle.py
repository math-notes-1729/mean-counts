"""Exact independent checks for the primitive completion and coefficient energy."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

def source():
    return """import CriticalCauchy
import CriticalPhase
open Egyptian.Critical
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

def pairFun (x y : Nat) : Rat := (↑(2*x+y) - 3)/5
def tab1 (i : Nat) : Rat := (↑(i%3)-1)/2
def tab2 (i : Nat) : Rat := if i%2=0 then 1 else -1
def emitRat (key : String) (a : Rat) : IO Unit :=
  IO.println s!"{key} {a.num} {a.den}"

#eval show IO Unit from do
  for l in [1,2,3,4,5,6,8,9,10,12] do
    for k in [1,2,3,6,11,17] do
      emitRat s!"P {l} {k}" (primitiveSum l k pairFun)
      emitRat s!"G {l} {k}" (gap l k (k+5) (fun _ _ => 1))
    for n in [1,2,3,6] do
      let f := phases l tab2 n 2 3 4 5 7
      let a := 2%l
      let b := 4%l
      emitRat s!"R {l} {n}" (discrepancy l 13 17 n f a b)
  for (l,d) in [(1,0),(1,4),(2,1),(2,3),(3,2)] do
    emitRat s!"E {l} {d}" (paired l d 5 tab1 tab2)
"""

def points(l):
    return list(product(range(l),repeat=2))

def weights(l,t):
    visible=[(x,y) for x,y in points(l) if gcd(x,y,l)==1]
    w=Counter()
    for k in range(1,t+1):
        for x,y in visible:
            w[k*x%l,k*y%l]+=Q(1,k*k)
    return w

def zeta(l,t):
    return sum(Q(1,k*k) for k in range(1,t+1) if gcd(k,l)==1)

def delta(l,d,N,n,alpha,beta,A,B,C,phase):
    w=weights(l,d//n)
    Z=zeta(l,N)
    out=Counter()
    for x,y in points(l):
        z=(alpha*(A*x+B*y)+beta*(B*x+C*y))%l
        out[n*x%l,n*y%l]+=phase(z)*(1-w[x,y]/Z)/l**5/n**2
    return out

def check(out):
    expected=Counter()
    def line(key,x):
        expected[f'{key} {x.numerator} {x.denominator}']+=1
    phases=(lambda z:Q(z%3-1,2), lambda z:Q((-1)**z))
    for l in (1,2,3,4,5,6,8,9,10,12):
        for k in (1,2,3,6,11,17):
            w=weights(l,k)
            line(f'P {l} {k}',sum(q*Q(2*x+y-3,5) for (x,y),q in w.items()))
            Z=zeta(l,k+5)
            gaps=[Z-w[x,y] for x,y in points(l)]
            if min(gaps)<0 or sum(gaps)>Q(2*l*l,k):
                raise ValueError('deficit sign or size')
            line(f'G {l} {k}',sum(gaps))
        for n in (1,2,3,6):
            a=delta(l,13,17,n,2,3,4,5,7,phases[1])
            line(f'R {l} {n}',a[2%l,4%l])
    for l,d in [(1,0),(1,4),(2,1),(2,3),(3,2)]:
        E=Q()
        for n in range(1,d+1):
            for a,b in points(l*n):
                if gcd(a,b,n)!=1:
                    continue
                for A,B,C in product(range(l),repeat=3):
                    for phase in phases:
                        v=delta(l,d,5,n,a,b,A,B,C,phase)
                        E+=sum(x*x for x in v.values())
        if l*d*E>32:
            raise ValueError('normalized energy')
        line(f'E {l} {d}',E)
    got=Counter(out.splitlines())
    if expected!=got:
        raise ValueError(f'coefficient mismatch: {list((expected-got).keys())[:2]}, {list((got-expected).keys())[:2]}')
    return 'PASS primitive completion: 60 signed sums, 60 deficits, 40 fibres, 5 exact all-label energies'
