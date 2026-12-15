import CubeLattice
import CubePieces
import CubePoint

namespace Egyptian.CubeTagged
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeInterval (sum meet Span width)
open Egyptian.CubePartition (Tile Region cube origin band overlap Includes Covers)
open Egyptian.CubePieces (piece)
open Egyptian.CubePoint (quad)
open Egyptian.CubeIntegral (volume)

def Tagged (I : Span) (x R : Rat) := -R ≤ I.lo ∧ I.lo ≤ x ∧ x ≤ I.hi ∧ I.hi ≤ R

structure Partition (R : Rat) where
  tiles : List Tile
  covers : Covers tiles (cube origin R)
  valid : ∀ p ∈ tiles, Tagged p.cell.x p.tag.A R ∧ Tagged p.cell.y p.tag.B R ∧
    Tagged p.cell.z p.tag.C R

variable {R : Rat}

def Fine (P : Partition R) (e : Rat) :=
  ∀ p ∈ P.tiles, width p.cell.x ≤ e ∧ width p.cell.y ≤ e ∧ width p.cell.z ≤ e

def total (P : Partition R) (f : Mat → Rat) :=
  sum P.tiles (fun x => CubePartition.size x.cell*f x.tag)

theorem on_domain {I : Span} {x : Rat} (v : Tagged I x R) :
    meet I (band 0 R) = width I := by
  unfold Tagged at v
  simp only [meet,CubeInterval.lower,CubeInterval.upper,width,band];grind

theorem unclip (P : Partition R) (f : Mat → Rat) : piece P.tiles f origin R = total P f := by
  apply CubeInterval.congr
  intro t ht
  obtain ⟨a,b,c⟩ := P.valid t ht
  simp only [overlap,cube,origin,CubePartition.size,on_domain a,on_domain b,on_domain c]

theorem close {P : Partition R} {e : Rat} (p : Fine P e) {t : Tile} (h : t ∈ P.tiles)
    {Y : Mat} (a : Includes t.cell Y) : Box (sub Y t.tag) e := by
  have v := P.valid t h
  have w := p t h
  simp only [Tagged,width,Includes,Box,Near,sub] at v w a ⊢
  grind

def rad (R : Rat) (n : Nat) := R*recp (den n)
def err (w : Weights) (n : Nat) := 4*budget w*recp (den n)
def loss (w : Weights) := volume w * (4*budget w)

theorem rad_pos (w : Weights) (n : Nat) : 0 ≤ rad w.R n :=
  Rat.mul_nonneg (Rat.le_of_lt w.r) (Rat.le_of_lt (positive _ (pos n)))

theorem half (R : Rat) (n : Nat) : rad R n = 2*rad R (n+1) := by
  have h := congrArg (fun t => R*t) (IntegralLog.half (den n) (pos n))
  unfold rad;rw [twice];grind

theorem tag_bound (w : Weights) (z : Col) (P : Partition w.R) {n k : Nat}
    (g : Fine P (rad w.R n)) (le : n ≤ k) {t : Tile} (h : t ∈ P.tiles) {M : Mat}
    (v : overlap t.cell (cube M (rad w.R n)) ≠ 0) :
    Near (kernel w z k t.tag) (kernel w z n M) (err w n) := by
  obtain ⟨a,b⟩ := CubePartition.contact v
  have x := jump w z n _ _ (close g h a)
  have y := jump w z n _ _ (CubePartition.in_box b)
  have u := CubeRate.rest (budget_nn w) (CubePoint.fixed w z t.tag) le
  unfold err
  unfold Near at u x y ⊢
  grind

theorem dyadic (w : Weights) (z : Col) (P : Partition w.R) {N k : Nat}
    (g : Fine P (rad w.R N)) (le : N ≤ k) (d n : Nat) (M : Mat)
    (e : n+d=N) (b : Box M (w.R-rad w.R n)) :
    Near (piece P.tiles (kernel w z k) M (rad w.R n))
      ((2*rad w.R n)^3*run w.R (kernel w z) d n M) ((2*rad w.R n)^3*err w N) := by
  induction d generalizing n M with
  | zero =>
    rw [Nat.add_zero] at e;subst n
    exact CubePieces.local_bound _ P.covers (rad_pos w _) b _ _ _
      (fun t ht v => tag_bound w z P g le ht v)
  | succ d ih =>
    rw [half] at b
    have p := rad_pos w (n+1)
    rw [half,CubePieces.divide _ _ _ p,run,
      show (2*(2*rad w.R (n+1)))^3=8*(2*rad w.R (n+1))^3 by grind]
    unfold step
    exact CubeLattice.eight (fun i j k' =>
      ih (n+1) _ (by omega) (CubePieces.child p b i j k'))

theorem estimate (w : Weights) (z : Col) (P : Partition w.R) {n k : Nat}
    (g : Fine P (rad w.R n)) (le : n ≤ k) :
    Near (total P (kernel w z k)) (quad w z n) (loss w*recp (den n)) := by
  have p : rad w.R 0 = w.R := by unfold rad;rw [show recp (den 0)=1 from ClassError.invOne,Rat.mul_one]
  have a := dyadic w z P g le n 0 origin (Nat.zero_add _)
    (by rw [p];unfold Box Near origin;grind)
  rw [p,unclip] at a
  unfold loss;rw [Rat.mul_assoc (volume w)]
  exact a

#print axioms unclip
#print axioms tag_bound
#print axioms dyadic
#print axioms estimate
end Egyptian.CubeTagged
