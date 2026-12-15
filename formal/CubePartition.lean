import CubeInterval
import CubeMatrix

namespace Egyptian.CubePartition
open Egyptian.CubeMean Egyptian.CubeMatrix
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval

structure Region where
  x : Span
  y : Span
  z : Span

structure Tile where
  cell : Region
  tag : Mat

def indicator (P : Region) (u : Mat) :=
  flag P.x u.A * flag P.y u.B * flag P.z u.C

def overlap (P Q : Region) := meet P.x Q.x * meet P.y Q.y * meet P.z Q.z
def size (Q : Region) := width Q.x * width Q.y * width Q.z
def Covers (ps : List Tile) (P : Region) :=
  ∀ u, sum ps (fun p => indicator p.cell u) = indicator P u

theorem exchange (ps : List Tile) (P : Region) (s : Covers ps P) (Q : Region) :
    sum ps (fun p => overlap p.cell Q) = overlap P Q := by
  have z (a b : Rat) :
      sum ps (fun p => flag p.cell.x a * flag p.cell.y b * meet p.cell.z Q.z) =
        flag P.x a * flag P.y b * meet P.z Q.z :=
    lift ps (fun p => p.cell.z) (fun p => flag p.cell.x a * flag p.cell.y b)
      P.z (flag P.x a * flag P.y b) (fun t => s ⟨a,b,t⟩) Q.z
  have y (a : Rat) :
      sum ps (fun p => flag p.cell.x a * meet p.cell.z Q.z * meet p.cell.y Q.y) =
        flag P.x a * meet P.z Q.z * meet P.y Q.y := by
    refine lift ps (fun p => p.cell.y) (fun p => flag p.cell.x a * meet p.cell.z Q.z)
      P.y _ ?_ Q.y
    intro b
    refine Eq.trans (congr ?_) (Eq.trans (z a b) ?_)
    · intro p _;grind
    · grind
  have x (a : Rat) :
      sum ps (fun p => meet p.cell.y Q.y * meet p.cell.z Q.z * flag p.cell.x a) =
        meet P.y Q.y * meet P.z Q.z * flag P.x a := by
    refine Eq.trans (congr ?_) (Eq.trans (y a) ?_)
    · intro p _;grind
    · grind
  have m := lift ps (fun p => p.cell.x) (fun p => meet p.cell.y Q.y * meet p.cell.z Q.z)
    P.x _ x Q.x
  unfold overlap
  refine Eq.trans (congr ?_) (Eq.trans m ?_)
  · intro p _;grind
  · grind

def band (x r : Rat) : Span := ⟨x-r,x+r⟩
def cube (M : Mat) (r : Rat) : Region := ⟨band M.A r,band M.B r,band M.C r⟩
def origin : Mat := ⟨0,0,0⟩
def anchor (P Q : Region) : Mat :=
  ⟨lower P.x Q.x,lower P.y Q.y,lower P.z Q.z⟩
def Includes (P : Region) (Y : Mat) :=
  (P.x.lo ≤ Y.A ∧ Y.A < P.x.hi) ∧ (P.y.lo ≤ Y.B ∧ Y.B < P.y.hi) ∧ (P.z.lo ≤ Y.C ∧ Y.C < P.z.hi)

theorem contact {P Q : Region} (h : overlap P Q ≠ 0) :
    Includes P (anchor P Q) ∧ Includes Q (anchor P Q) := by
  have a := witness (I:=P.x) (J:=Q.x) (by intro e;apply h;unfold overlap;rw [e];grind)
  have b := witness (I:=P.y) (J:=Q.y) (by intro e;apply h;unfold overlap;rw [e];grind)
  have c := witness (I:=P.z) (J:=Q.z) (by intro e;apply h;unfold overlap;rw [e];grind)
  exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩

theorem in_box {M Y : Mat} {r : Rat} (s : Includes (cube M r) Y) :
    Box (sub Y M) r := by
  simp only [Includes,cube,band,Box,Near,sub] at s ⊢
  grind

theorem band_width {r : Rat} (p : 0 ≤ r) (x : Rat) : width (band x r) = 2*r := by
  simp only [width,band];grind

theorem full {r R : Rat} {M : Mat} (p : 0 ≤ r) (h : Box M (R-r)) :
    overlap (cube origin R) (cube M r) = (2*r)^3 := by
  have b {x : Rat} (t : Near x 0 (R-r)) : meet (band 0 R) (band x r) = 2*r := by
    rw [contained,band_width p] <;> simp only [band,Near] at * <;> grind
  simp only [overlap,cube,origin,b h.1,b h.2.1,b h.2.2]
  grind

theorem mass (ps : List Tile) {R r : Rat} {M : Mat} (s : Covers ps (cube origin R))
    (p : 0 ≤ r) (h : Box M (R-r)) :
    sum ps (fun x => overlap x.cell (cube M r)) = (2*r)^3 :=
  (exchange _ _ s _).trans (full p h)

#print axioms exchange
#print axioms contact
#print axioms mass
end Egyptian.CubePartition
