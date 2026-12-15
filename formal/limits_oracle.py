"""Independent finite checks for physical Riemann sums and endpoint conventions."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt


# m intervals per side, tag fraction, support radius, B, T, rho, u1, u2
def cases():
    return [(3,F(1,2),F(3,2),1,1,1,1,0), (6,F(0),F(3,2),2,1,2,1,0),
            (6,F(1),F(3,2),2,2,2,2,0), (8,F(1,2),F(3,2),3,1,3,1,0),
            (9,F(1,2),F(3,2),2,1,1,2,0), (8,F(0),F(2),4,2,2,4,1),
            (8,F(1),F(2),4,2,2,4,-1), (7,F(1,3),F(7,4),1,1,1,1,0),
            (5,F(1,2),F(5,2),1,1,1,-1,0), (6,F(1,2),F(9,4),1,1,1,0,0),
            (6,F(0),F(3,2),1,1,1,8,1), (10,F(1,4),F(5,3),5,2,2,5,1)]


def source():
    body = """import CubeWitness
import CubeBoundary
import CubeConclusion
import BalancedMoment
open Egyptian Egyptian.CubeExample Egyptian.CubePhysicalLimit
open Egyptian.CubeRadical Egyptian.CubeFloor Egyptian.CubeCompletion
open Egyptian.CubeApprox Egyptian.CubeConclusion
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Pin the meanings of named predicates as well as the outer theorem type.
example (w : Data) (x : CubeReal.Scales) (l D : Nat) [NeZero l] (g : Nat → Rat) :
    Full w x l D g ↔
      ∀ I : Orbit.Vec Int → Nat → Rat, (∀ u, Riemann w x u (I u)) →
        ∃ A, ∀ M, A ≤ M → Low.SameLimit g
          (fun n => Low.paperCost l D n (CubeOutputs.all M) (fun u => I u n)) := Iff.rfl

example (w : Data) (x : CubeReal.Scales) (u : Orbit.Vec Int) (I : Nat → Rat) :
    Riemann w x u I ↔ Enclosures.CauchyQ I ∧
      ∀ d : Nat, ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n m : Nat, N ≤ n → N ≤ m →
        ∀ Q : CubePull.Division (CubeJacobian.box w.R (x.rho n) (x.B n)), CubePull.Mesh Q δ →
          ∃ k, ∀ i, k ≤ i → ClassError.Near
            (↑d*CubeJacobian.sumPhys Q.cells (fun Y => w.phi Y i) (fun v => w.psi v i)
              (x.B n) (x.T n) (x.rho n) u) (↑d*I m) 1 := Iff.rfl

example (w : CubeWeights.Weights) (x : CubeReal.Scales) (l D : Nat) (K : Nat → Rat) (n : Nat) :
    limitBound w x l D K n =
      512*(1+(2*w.R*w.S)^2)*((2*w.R)^3*(w.D*w.H*w.H))^2*K n*(x.B n)^3*(x.T n)^2*
        (Harmonic.recp (l^2)*Harmonic.recp (max 1 D)) := rfl

example (f g : Nat → Rat) :
    Le f g ↔ ∀ d : Nat, ∃ j, ∀ n, j ≤ n → (↑d:Rat)*(f n-g n) ≤ 1 := Iff.rfl

example (x : Parameters) (l D : Nat) :
    Floor (ratio l x.B x.K) D ↔
      (∀ d : Nat, (∃ c : Rat, 0 < c ∧ ∃ N, ∀ n, N ≤ n →
        c ≤ (↑d+1) - x.B n/(x.K n*↑l)) ↔ D ≤ d) := by
  constructor
  · exact fun h _ => CubeFloor.below_iff h
  · intro h;exact ⟨(h D).mpr (Nat.le_refl _),fun d => (h d).mp⟩

example (w : Data) (x : Parameters) (l : Nat) [NeZero l] :
    (∀ u, ∃ f : Nat → Rat, Riemann w (scales x) u f ∧
      ∀ g, Riemann w (scales x) u g → Low.SameLimit f g) ∧
    ∃ D, Floor (ratio l x.B x.K) D ∧
      Enclosures.CauchyQ (limitBound (weights w) (scales x) l D x.K) ∧
      (∃ g, Full w (scales x) l D g) ∧
      ∀ g, Full w (scales x) l D g → Enclosures.CauchyQ g ∧
        Le g (limitBound (weights w) (scales x) l D x.K) :=
  CubeConclusion.low_order w x l

example : Floor CubeBoundary.approach 2 := CubeBoundary.exact
example (n : Nat) : Low.cutoff (CubeBoundary.approach (2*n+1)) = 1 ∧
    Low.cutoff (CubeBoundary.approach (2*n+2)) = 2 := CubeBoundary.finite n

example (A B b r : Nat) (pb : 0 < b) (pr : 0 < r) (co : Nat.Coprime b r)
    (s : b ≤ B) (t : b*r ≤ max A B) :
    b*r*(BalancedBox.hits A B (b*r)).length ≤ 6*A*B*BlockDivisors.tau r :=
  BalancedCount.box pb pr co s t

example (i j : Nat) (h : 20 ≤ i+j) :
    BalancedSum.total (BalancedSum.grid (2^i) (2^j))
      (fun x => (↑(BlockDivisors.tau (x.1*x.1*x.2+1)^2):Rat)) ≤
      ↑(2^60:Nat) * (↑(6*2^i*2^j:Nat) * (↑((i+j)/4+1):Rat)^(2^63)) :=
  BalancedMoment.second_moment i j h

def fmt (q : Rat) : String := s!"{q.num}/{q.den}"
def test (m : Nat) (t R B T ρ : Rat) (i j : Int) : IO Unit := do
  let ps := CubeMesh.grid (-R) (2*R/↑m) t m
  let qs := ps.map (CubeStretch.tile (B/(ρ*ρ)) B (B*(ρ*ρ)))
  let r := CubeJacobian.sumPhys qs (sample.phi 0) (sample.psi 0) B T ρ ⟨i,j⟩
  let g := CubeWeights.kernel sample (CubeIntegral.output ρ (B*T) ⟨i,j⟩) 0
  let y := B * (ps.map fun p => CubePartition.size p.cell * g p.tag).sum
  IO.println s!"P {fmt r} {fmt y} {qs.length}"

#eval do
  for n in [0:13] do
    let y := CubeSqrt.root (7/3) n
    let d := Low.cutoff (CubeBoundary.approach n)
    IO.println s!"R {fmt y} {d} {(CubeOutputs.all n).length}"
  for l in [1:6] do
    for d in [0:8] do
      IO.println s!"F {fmt (CubeRound.factor l d)}"
  for a in [1:6] do
    for d in [1:8] do
      let v := BalancedPacket.selected (fun i k t => decide (i+k ≤ t ∧ t ≤ 4*(i+k))) a d
      IO.println s!"D {v.length} {v.sum}"
  for (a,b) in [(32,16),(16,32),(17,19),(1,1)] do
    for m in [1,2,3,4,6,8,12,15,16,17,18,19,24,25,31,32] do
      let h := BalancedBox.hits a b m
      let keys := h.map (fun (t : Nat × Nat) => t.1*1000+t.2)
      IO.println s!"H {h.length} {keys.sum}"
  for r in [1:33] do
    for d in [1,2,7,23] do
      let roots := (List.range r).filter (fun x => decide (r ∣ x*x*d+1))
      IO.println s!"Z {roots.length} {roots.sum}"
"""
    for case in cases():
        body += "  test " + " ".join(f"({x})" for x in case) + "\n"
    return body


def physical(m,t,R,b,tau,r,i,j):
    # Build an independent grid directly in physical matrix coordinates.
    extents = R*b/(r*r), R*b, R*b*r*r
    steps = [2*e/m for e in extents]
    axes = [[-e+(k+t)*s for k in range(m)] for e,s in zip(extents,steps)]
    value = F(0)
    for A,H,C in product(*axes):
        det = A*C-H*H
        phi = max(0,1-4*max(abs(r*r*A/b-1),abs(H/b),abs(C/(r*r*b)-1)))
        if not phi:
            continue
        if det <= 0:
            raise ValueError("unexpected singular support")
        x,y = (C*i-H*j)/det, (A*j-H*i)/det
        psi = max(0,1-4*max(abs(x/(r*tau)-1),abs(r*y/tau)))
        value += phi*psi/det
    return value*steps[0]*steps[1]*steps[2]


def check(out):
    rows = out.splitlines()
    values = [physical(*case) for case in cases()]
    expected = []
    for n in range(13):
        root = F(isqrt((7*4**n)//3),2**n)
        cut = 3 if n == 0 else 2 if n % 2 == 0 else 1
        count = sum(gcd(i,j)==1 for i,j in product(range(-n,n+1),repeat=2))
        expected.append(("R",root,cut,count))
    for l,d in product(range(1,6),range(8)):
        expected.append(("F",F(1,l*l*max(1,d))))
    for a,d in product(range(1,6),range(1,8)):
        ds = [v for v in range(a+d,4*(a+d)+1) if (a*a*d+1)%v == 0]
        expected.append(("D",len(ds),sum(ds)))
    for a,b in [(32,16),(16,32),(17,19),(1,1)]:
        for m in [1,2,3,4,6,8,12,15,16,17,18,19,24,25,31,32]:
            matches = [x*1000+y for x in range(a,2*a) for y in range(b,2*b) if (x*x*y+1)%m==0]
            expected.append(("H",len(matches),sum(matches)))
    for r,d in product(range(1,33),[1,2,7,23]):
        roots = [x for x in range(r) if (d*x*x+1)%r==0]
        expected.append(("Z",len(roots),sum(roots)))
    for case,v in zip(cases(),values):
        expected.append(("P",v,v,case[0]**3))
    if len(rows)!=len(expected) or not 0<sum(bool(v) for v in values)<len(values):
        raise ValueError((len(rows),len(expected),values))
    for row,ref in zip(rows,expected):
        key,*fields = row.split()
        got = (key,*(F(q) for q in fields))
        if got != ref:
            raise ValueError((got,ref))
    return (f"PASS {len(values)} physical partitions, {sum(bool(v) for v in values)} nonzero; "
            "13 root, floor and primitive boxes; 40 completion factors; 35 divisor windows; "
            "64 modular boxes and 128 quadratic root sets.")
