"""Compare the short-window statement with expanded syntax and independent finite examples."""
from fractions import Fraction as Q
from math import ceil, isqrt

def source():
    return """import PaperWindow
import PublicPrefix
open Egyptian Egyptian.Finite Egyptian.FirstBases Egyptian.IntegralLog
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1100

example (h : PrefixAdapter.StandardMesh) : PrimeSaving.PrefixDistribution :=
  PrefixAdapter.to_project h
example (h : PublicPrefix.Envelope) : PrimeSaving.PrefixDistribution :=
  PrefixAdapter.to_project (PublicPrefix.source h)
example (X A B : Nat) (a : 2 ≤ A) (b : 2 ≤ B)
    (h : ∃ (m n : Nat) (p : Params), n ≤ X ∧ A ≤ p.a ∧ B ≤ m*p.d ∧ Good m n p ∧ p.a ≤ p.b) :
    A*B ≤ 4*X := PaperWindow.area a b h

example (Y A B u v W : Nat) (f : Nat → Nat → Nat → Bool) :
    (∀ a D, A ≤ a → a < A+u → B ≤ D → D < B+v → ∀ r, ∃ l h : Rat,
      l ≤ h ∧ (h-l)^3 ≤ ↑W * left Y r ∧
        ∀ d ∈ (dvs (a*a*D+1)).filter (f a D), l ≤ left d r ∧ right d r ≤ h) ↔
      LogEnvelope.Chosen Y A B u v W f := PaperWindow.equivalent

example (C : Nat) : ∃ M, ∀ N ≥ M, ∀ i j w : Nat, ∀ f : Nat → Nat → Nat → Bool,
    i+j ≤ C*N → N ≤ min i j * N.log2^11 → 16*w^2 ≤ N →
    (∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j →
      ∀ d ∈ (dvs (a*a*D+1)).filter (f a D), ∀ e ∈ (dvs (a*a*D+1)).filter (f a D),
      d ≤ 2^w*e) →
    (BalancedPacket.mass f i j)^1000 ≤ (2*(2^i*2^j))^1000*N^999 :=
  WindowScale.short_windows C

example (W : Nat) : ∃ M, ∀ X ≥ M, ∀ Y, X ≤ Y → Y ≤ 2*X →
    ∀ A B u v : Nat, ∀ f : Nat → Nat → Nat → Bool,
    2 ≤ A → 2 ≤ B → u ≤ A+1 → v ≤ B+1 → A*B ≤ 4*Y →
    (∀ r, right X r ≤ left (min A B) r *
      (Harmonic.hsum (size r) ((left Y r * ↑(size r)).ceil.toNat - size r))^10) →
    (∀ a D, A ≤ a → a < A+u → B ≤ D → D < B+v →
      ∀ d ∈ (dvs (a*a*D+1)).filter (f a D), ∀ e ∈ (dvs (a*a*D+1)).filter (f a D),
      ∀ r, right d r ≤ left e r ∨ (right d r - left e r)^3 ≤ ↑W * left Y r) →
    ∀ r, (↑(((List.range' A u).map fun a =>
          ((List.range' B v).map fun D =>
            ((dvs (a*a*D+1)).filter (f a D)).length).sum).sum):Rat)^1000 ≤
      (↑(256*(A*B):Nat):Rat)^1000 * (right X r)^999 :=
  LogEnvelope.balanced W

def chooseDiv (a D d : Nat) := decide ((a+3*D+d)%5 ≤ 1)
def showSaving : IO Unit := do
  for x in [0,1,2,9,17,31] do
    for q in List.range' 1 8 do
      for r in List.range (q+1) do
        IO.println s!"A {x} {q} {r} {PublicPrefix.ap x q r}"
  for s in [1,2,3,4] do
    for n in List.range' 1 60 do
      let t := SmoothMean.tilt s n
      IO.println s!"T {s} {n} {SmoothMean.cost (2^s) n} {t.num} {t.den}"
  for r in List.range 3 do
    for X in List.range' 1 18 do
      let y := LogReadings.upperLogLog X r
      IO.println s!"J {r} {X} {LogReadings.gridEnd X r} {y.num} {y.den}"
  for a in [2,3,5,7,8] do
    for b in [2,4,7] do
      for u in [0,1,a,a+1] do
        let v := b+1
        IO.println s!"R {a} {b} {u} {v} {RectCover.rect chooseDiv a b u v}"
#eval showSaving
"""

def rows():
    for x in (0,1,2,9,17,31):
        for q in range(1,9):
            for r in range(q+1):
                v=sum((p-r)%q==0 and all(p%d for d in range(2,isqrt(p)+1)) for p in range(2,x+1))
                yield f"A {x} {q} {r} {v}"
    for s in range(1,5):
        for n in range(1,61):
            m=n
            charge=0
            for d in range(2,2**s+1):
                while m%d==0:
                    m//=d
                    charge+=(d-1).bit_length()
            t=Q(32*s+1,32*s)**charge/n
            yield f"T {s} {n} {charge} {t.numerator} {t.denominator}"
    for r in range(3):
        size=2**(r+1)
        def integral(end):
            return sum((Q(1,k) for k in range(size,end)),Q())
        for x in range(1,19):
            g=ceil(size*integral(x*size))
            y=integral(g)
            yield f"J {r} {x} {g} {y.numerator} {y.denominator}"
    for a in (2,3,5,7,8):
        for b in (2,4,7):
            for u in (0,1,a,a+1):
                v=b+1
                ans=0
                for x in range(a,a+u):
                    for y in range(b,b+v):
                        m=x*x*y+1
                        ds={k for d in range(1,isqrt(m)+1) if m%d==0 for k in (d,m//d)}
                        ans+=sum((x+3*y+d)%5<=1 for d in ds)
                yield f"R {a} {b} {u} {v} {ans}"

def check(output):
    actual=output.strip().splitlines()
    expected=list(rows())
    if len(actual)!=len(expected):raise ValueError(("saving output count",len(actual)))
    for a,b in zip(actual,expected):
        if a!=b:raise ValueError(("saving semantics",a,b))
    return "PASS expanded short-window saving, row and interval checks, prefix implication, 264 prime counts, 240 charges and tilts, 54 log meshes and 60 partial boxes."
