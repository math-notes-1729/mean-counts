"""Check the dyadic logarithmic integral and genuine prime residue data."""
from fractions import Fraction as R
from functools import lru_cache
from math import gcd, isqrt


def cases():
    for a in (16, 19, 20, 22, 25, 32, 35, 47, 52):
        for j in (0, 1, 2, 3):
            for q in (1, 2, 3, 4):
                yield a, j, q


def source():
    return """import PrimeRows
open Egyptian.LiPoint Egyptian.PrimeContinuity Egyptian.PrimeMesh
open Egyptian.PrimeTransfer Egyptian.PrimeWeighted
set_option maxRecDepth 4096
-- A changed endpoint, quantifier order or hypothesis must break this test.
example (bv : Egyptian.PrimeSaving.PrefixDistribution) (s : Nat) (ps : 0 < s)
    (A D : Nat) (C : Rat) (hc : 1 ≤ C) :
    ∃ N₀ : Nat, ∃ K : Rat, 0 < K ∧ ∀ (x : Point) (Q : Nat) (T : Egyptian.PrimeRows.Table),
      N₀ ≤ floor x → Q^(2*s)*floor x ≤ (floor x)^s →
      moment Q (Egyptian.PrimeRows.cost T) ≤ C*↑((Egyptian.Dyadic.L (floor x))^D) →
      Egyptian.PrimeLimit.Below (fun j =>
        ((↑((Egyptian.Dyadic.L (floor x))^A) : Rat)*Egyptian.PrimeRows.discrepancy x Q T j).abs)
        (fun _ => K*↑(floor x)) :=
  Egyptian.PrimeRows.transfer bv ps A D C hc

def showQ (v : Rat) := s!"{v.num}/{v.den}"
def probe (a j q : Nat) : IO Unit := do
  let x := midpoint (midpoint (integer a))
  let n := floor x
  let b := fun r : Nat => if r%2 = 0 then (-1 : Rat) else (2 : Rat)
  let s := sum x q b j
  let t := volume x q (offset j) j
  let u := (units q).map (fun r => interval q r n)
  let rows : Egyptian.PrimeRows.Table := fun k =>
    [(0,3),(1,2),(k+1,-1),(k*2+1,-1/2),(2,-3)]
  let values := [li x j,cap x j,li (midpoint x) j,offset j,actual x j q,
    delta x j q,budget x (offset j) j q,s,t,loss q,moment q b,
    Egyptian.PrimeRows.discrepancy x q rows j, moment q (Egyptian.PrimeRows.cost rows)]
  IO.println (String.intercalate " " (([a,j,q,n,phi q] ++ u).map toString ++ values.map showQ))
def cases : List (Nat × Nat × Nat) := [""" + ','.join(f'({a},{j},{q})' for a,j,q in cases()) + """]
#eval do
  for (a,j,q) in cases do
    probe a j q
"""


@lru_cache(None)
def grid(j):
    r = 2**j
    # Independent cumulative harmonic table, indexed by the right mesh point.
    H = [R(0)]
    for t in range(1, 14*r+2):
        H.append(H[-1] + R(1,t))
    lower, upper = [R(0)], [R(0)]
    for i in range(2*r, 14*r):
        lower.append(lower[-1] + R(1,r)/(H[i]-H[r-1]))
        upper.append(upper[-1] + R(1,r)/(H[i]-H[r]))
    return lower, upper, 2/(H[2*r]-H[r])


def expected(a,j,q):
    r = 2**j
    n = a//4
    lo, hi, offset = grid(j)
    at = lambda t: lo[max(0,t-2*r)]
    x, y = at(a*r//4), at(a*r//8)
    cap = hi[a*r//4-2*r+1]
    if not x <= cap <= x + R(4*(n+1)+2,r):
        raise ValueError('enclosure')
    primes = [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]
    s = t = loss = moment = rows = row_cost = R(0)
    for k in range(1,q+1):
        units = [v for v in range(k) if gcd(v,k)==1]
        size = len(units)
        counts = [sum(8*p > a and p%k == v for p in primes) for v in units]
        target = (x-y)/size
        err = max(abs(c-target) for c in counts)
        budget = max(abs(sum(p<=u and p%k==v for p in primes) -
                         (offset+at(u*r))/size) for u in range(2,n+1) for v in units)
        if k*err > 6*n or err > 2*budget + R(2,size):
            raise ValueError('pointwise error')
        b = 2 if k%2 else -1
        s += b*err
        t += budget
        loss += R(1,size)
        moment += R(b*b,k)
        entries = [(0,3), (1,2), (k+1,-1), (2*k+1,R(-1,2)), (2,-3)]
        for v,c in entries:
            real = sum(8*p > a and (p-v)%k == 0 for p in primes)
            if gcd(v,k) != 1 and k <= n//2 and real:
                raise ValueError('nonunit count')
            rows += c*(real - (target if gcd(v,k)==1 else 0))
        row_cost += R(sum(abs(c) for _,c in entries)**2,k)
    if s*s > 12*n*moment*(t+loss):
        raise ValueError('weighted error')
    return [a,j,q,n,size,*counts,x,cap,y,offset,target,err,budget,s,t,loss,moment,rows,row_cost]


def check(output):
    lines = output.splitlines()
    for args,line in zip(cases(), lines, strict=True):
        row = [R(v) for v in line.split()]
        if row != expected(*args):
            raise ValueError(f'prime interval data disagree at {args}')
    return f'PASS {len(lines)} prime mesh cases, odd and fractional endpoints, repeated and nonunit residues, signed weights and transfer signature.'
