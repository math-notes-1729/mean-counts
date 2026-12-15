import CubeFloor
import CubeReal

namespace Egyptian.CubeBoundary
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeFloor (Below Floor)
open Egyptian.CubeScale (Seq)

/-- A positive aspect ratio represented by alternating approximations. -/
def approach (n : Nat) : Rat :=
  if n%2 = 0 then 2+recp (den n) else 2-recp (den n)

theorem bound (n : Nat) : Near (approach n) 2 (1*recp (den n)) := by
  have := positive _ (pos n)
  unfold Near approach;split <;> grind

theorem limit : SameLimit approach (fun _ => 2) := by
  have a : CubeRate.Geo approach 2 := by
    intro n
    have t := bound n
    have u := bound (n+1)
    have e := Harmonic.decreasing (pos n)
      (show den n ≤ den (n+1) by rw [twice];omega)
    unfold Near at t u ⊢;grind
  exact CubeRate.diagonal (CubeReal.geo_limit (by decide) a) (cauchy_constant _) bound

theorem exact : Floor approach 2 := by
  obtain ⟨d,p⟩ := CubeFloor.exists_floor limit.1
  have a := CubeFloor.floor_same limit p (CubeFloor.rational 2)
  have h : Low.cutoff 2=2 := by decide +kernel
  rw [a,h] at p
  exact p

theorem finite (n : Nat) :
    Low.cutoff (approach (2*n+1))=1 ∧ Low.cutoff (approach (2*n+2))=2 := by
  have x : approach (2*n+1) = 2-recp (den (2*n+1)) := ite_eq_right (by omega)
  have y : approach (2*n+2) = 2+recp (den (2*n+2)) := ite_eq_left (by omega)
  have a := ClassError.atMostOne (pos (2*n+1))
  have b := positive _ (pos (2*n+1))
  have c := positive _ (pos (2*n+2))
  have u := IntegralLog.half (den (2*n+1)) (pos _)
  rw [← twice] at u
  have z := Low.cutoff_spec (R:=approach (2*n+1)) (n:=1) (by decide)
  have t := Low.cutoff_spec (R:=approach (2*n+1)) (n:=2) (by decide)
  have v := Low.cutoff_spec (R:=approach (2*n+2)) (n:=2) (by decide)
  have w := Low.cutoff_spec (R:=approach (2*n+2)) (n:=3) (by decide)
  grind

#print axioms limit
#print axioms exact
#print axioms finite
end Egyptian.CubeBoundary
