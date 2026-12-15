"""Check the finite window bound in expanded notation and by direct enumeration."""
from fractions import Fraction as Q
from math import isqrt

HEADER = """import BandMean
import BandRough
import BandPairCheck
open Egyptian Egyptian.FirstBases Egyptian.Finite Egyptian.BandPair
open Egyptian.BandCharge Egyptian.BalancedPacket Egyptian.BlockDivisors
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

example (N : Nat) (bs : List BandPair.Band) :
    BandPair.count N bs = (bs.filter fun b => (dvs N).any fun p =>
      prime p && decide (b.1 < p ∧ p ≤ b.2)).length := rfl
example (W : Nat) (b : BandPair.Band) (bs : List BandPair.Band) :
    Sparse W (b::bs) ↔ W ≤ b.1 ∧ b.1 ≤ b.2 ∧ Sparse (W*b.2) bs := Iff.rfl
example (H z N : Nat) :
    Small H z N ↔ ∃ a b, a*b=N ∧ a ≤ H ∧
      (∀ p, p ∣ a → prime p = true → p ≤ z) ∧
      (∀ p, p ∣ b → prime p = true → z < p) := Iff.rfl
example (H z N : Nat) (h : 1 ≤ H) (posN : 0 < N) :
    ¬Small H z N ↔ ∃ d ∈ ((smooth (H*z) z).filter fun d => decide (H < d)), d ∣ N :=
  exceptional h posN

-- The quantifier over the selection f precedes the bound. Each pair
-- gets its own divisor subset. The estimator accepts every sparse list.
example {i j w H z : Nat} {bs : List BandPair.Band} {f : Nat → Nat → Nat → Bool}
    (large : 20 ≤ i+j) (sep : Sparse (2^w) bs) (positive : 1 ≤ H)
    (size : H ≤ 2^j) (hz : H*z ≤ 2^j) (room : H*2^((i+j)/4) ≤ max (2^i) (2^j))
    (hw : ∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j →
      ∀ d ∈ (dvs (a*a*D+1)).filter (f a D), ∀ e ∈ (dvs (a*a*D+1)).filter (f a D),
        d ≤ 2^w * e) :
    ∃ err : Nat,
      (↑(((List.range' (2^i) (2^i)).map fun a =>
        ((List.range' (2^j) (2^j)).map fun D =>
          ((dvs (a*a*D+1)).filter (f a D)).length).sum).sum):Rat)
      ≤ ↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) *
        ((rough (2^((i+j)/4)) z).map fun r => (↑(tau r ^ 63):Rat) * (↑r:Rat)⁻¹).sum *
        ((smooth H z).map fun b => (2/3:Rat)^BandPair.count b bs * (↑b:Rat)⁻¹).sum) + ↑err ∧
      (↑err:Rat)^2 ≤
        (↑(2*2^i*2^j:Nat) * ((tail H z).map fun d : Nat => (↑d:Rat)⁻¹).sum) *
        (↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) * (↑((i+j)/4+1):Rat)^(2^63))) :=
  window_estimate (bs:=bs) (f:=f) (z:=z) large sep positive size hz room hw

example {n d t c : Nat} (p : 0 < d) (h : d ≤ n) (size : t ≤ c*n) (j : Nat) :
    ((rough (2^t) (2^(n/d))).map fun r => (↑(tau r ^ j):Rat) * (↑r:Rat)⁻¹).sum ≤
      (↑(4*(c+2)*d:Nat):Rat) ^ (2^j) :=
  RoughMean.parameter p h size j

def bands : List BandPair.Band := [(2,3),(6,7),(42,47)]
def pick (a D d : Nat) := decide (1+(a+2*D)%7 ≤ d ∧ d ≤ 2*(1+(a+2*D)%7))
def showRows : IO Unit := do
  for n in List.range' 1 180 do
    let c := BandPair.count n bands
    let y := discountWeight bands n
    IO.println s!"B {n} {c} {y.num} {y.den} {tau n}"
  for h in [1,2,3,5,9,15] do
    for z in [0,1,2,3,5,7] do
      let p := Selberg.S (smooth h z) (factor bands)
      let q := Selberg.S (tail h z) fun d => (↑d:Rat)⁻¹
      let r := Selberg.S (rough h z) (weight 63)
      IO.println s!"W {h} {z} {p.num} {p.den} {q.num} {q.den} {r.num} {r.den}"
      let xs := RoughMean.products (pos z) (rough h z)
      let y := Selberg.S xs RoughMean.inv
      IO.println s!"P {h} {z} {xs.length} {y.num} {y.den}"
  for i in List.range 4 do
    for j in List.range 4 do
      IO.println s!"M {i} {j} {BalancedPacket.mass pick i j}"
#eval showRows
"""

def source():
    return HEADER

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def factors(n):
    return [p for p in divisors(n) if prime(p)]

def occupied(n):
    return sum(any(lo<p<=hi for p in factors(n)) for lo,hi in ((2,3),(6,7),(42,47)))

def discount(n):
    return Q(2,3)**occupied(n)

def rows():
    for n in range(1,181):
        y=discount(n)
        yield f"B {n} {occupied(n)} {y.numerator} {y.denominator} {len(divisors(n))}"
    for h in [1,2,3,5,9,15]:
        for z in [0,1,2,3,5,7]:
            p=sum((discount(b)/b for b in range(1,h+1) if all(t<=z for t in factors(b))),Q())
            q=sum((Q(1,d) for d in range(h+1,h*z+1) if all(t<=z for t in factors(d))),Q())
            r=sum((Q(len(divisors(d))**63,d) for d in range(1,h+1) if all(t>z for t in factors(d))),Q())
            yield f"W {h} {z} {p.numerator} {p.denominator} {q.numerator} {q.denominator} {r.numerator} {r.denominator}"
            products=[b*r for b in range(1,z+1) for r in range(1,h+1) if all(t>z for t in factors(r))]
            if len(set(products))!=len(products):raise ValueError("collision")
            y=sum((Q(1,v) for v in products),Q())
            yield f"P {h} {z} {len(products)} {y.numerator} {y.denominator}"
    for i in range(4):
        for j in range(4):
            s=0
            for a in range(2**i,2**(i+1)):
                for d in range(2**j,2**(j+1)):
                    k=1+(a+2*d)%7
                    s+=sum(k<=x<=2*k for x in divisors(a*a*d+1))
            yield f"M {i} {j} {s}"

def check(output):
    actual=output.strip().splitlines()
    expected=list(rows())
    if len(actual)!=len(expected):raise ValueError(("band output count",len(actual)))
    for a,b in zip(actual,expected):
        if a!=b:raise ValueError(("band semantics",a,b))
    return "PASS expanded window estimate, 180 occupancies, 36 weighted triples, 36 product tests and 16 moving selections."
