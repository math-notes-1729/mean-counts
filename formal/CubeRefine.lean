import CubeLattice
import CubePoint

namespace Egyptian.CubeRefine
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeLattice Egyptian.CubePoint
open Egyptian.CubeIntegral (volume)

def field (w : Weights) (z : Col) (N : Nat) (h U : Rat) : Field3 :=
  fun i j k => kernel w z (N+1) (sample h U i j k)

theorem leaf (w : Weights) (z : Col) (n a b c m : Nat) {h : Rat} (ph : 0 ≤ h)
    (U : Rat) (r : w.R*recp (den n) = ↑m*h) :
    Near (block a b c (2*m) (field w z n h U))
      ((↑(2*m):Rat)^3*kernel w z n (matrix h U a b c m))
      ((↑(2*m):Rat)^3*(budget w*recp (den n))) := by
  apply flat
  intro i j k ia ai jb bj kc ck
  apply jump
  rw [r]
  have x := coord_dist ph U ia ai
  have y := coord_dist ph U jb bj
  have t := coord_dist ph U kc ck
  simp only [Box,Near,sub,sample,matrix] at *
  grind

theorem halve {w : Weights} {n m : Nat} {h : Rat}
    (p : w.R*recp (den n)=↑(2*m)*h) :
    w.R*recp (den (n+1))=↑m*h := by
  rw [Rat.natCast_mul] at p
  have a := congrArg (fun t => w.R*t) (IntegralLog.half (den n) (pos n))
  rw [twice]
  grind

theorem refine_grid (w : Weights) (z : Col) (N p d n : Nat) (a b c : Nat) {h : Rat}
    (ph : 0 ≤ h) (U : Rat) (nd : n+d = N)
    (r : w.R*recp (den n) = ↑(p*den d)*h) :
    Near (block a b c (2*(p*den d)) (field w z N h U))
      ((↑(2*(p*den d)):Rat)^3*run w.R (kernel w z) d n (matrix h U a b c (p*den d)))
      ((↑(2*(p*den d)):Rat)^3*(budget w*recp (den N))) := by
  induction d generalizing n a b c with
  | zero =>
    rw [Nat.add_zero] at nd;subst N
    exact leaf w z n a b c _ ph U r
  | succ d ih =>
    have eq : p*den (d+1)=2*(p*den d) := by rw [twice];grind
    rw [eq] at r ⊢
    have v := halve r
    have scale : (↑(2*(2*(p*den d))):Rat)^3=8*(↑(2*(p*den d)):Rat)^3 := by
      rw [Rat.natCast_mul];grind
    rw [split8,scale,run]
    unfold step
    apply eight
    intro i j k
    have a' := ih (n+1) (side a (2*(p*den d)) i) (side b (2*(p*den d)) j)
      (side c (2*(p*den d)) k) (by omega) v
    rw [move_grid] at a'
    unfold node;rw [v]
    exact a'

def total (w : Weights) (z : Col) (N a m : Nat) (h U : Rat) :=
  h^3 * block a a a (2*m) (field w z N h U)

theorem estimate (w : Weights) (z : Col) (N p a : Nat) {h : Rat} (ph : 0 ≤ h)
    (U : Rat) (r : w.R = ↑(p*den N)*h) (c : ↑a*h+w.R = U) :
    Near (total w z N a (p*den N) h U) (quad w z N)
      ((volume w*budget w)*recp (den N)) := by
  have f : recp (den 0)=1 := ClassError.invOne
  have k := refine_grid w z N p N 0 a a a ph U (Nat.zero_add _)
    (by rw [f,Rat.mul_one];exact r)
  have e : matrix h U a a a (p*den N)=⟨0,0,0⟩ := by
    unfold matrix center
    rw [Rat.add_mul,← r,c,Rat.sub_self]
  rw [e] at k
  have t := ClassError.scale (Rat.pow_nonneg (n:=3) ph) k
  have b : h^3*(↑(2*(p*den N)):Rat)^3 = volume w := by
    unfold volume
    rw [r,Rat.natCast_mul]
    grind
  rw [← Rat.mul_assoc (h^3) _ (run _ _ _ _ _),← Rat.mul_assoc (h^3) _ (budget w*_),b] at t
  unfold total quad result
  unfold Near at t ⊢
  grind

#print axioms leaf
#print axioms refine_grid
#print axioms estimate
end Egyptian.CubeRefine
