import CubeCommon

namespace Egyptian.CubeUnique
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubePoint Egyptian.CubeCommon
open Egyptian.CubeIntegral (volume output integral)
open Egyptian.Orbit (Vec)
variable {w v : Weights}

theorem independent (s : Agree w v) (z : Col) : SameLimit (quad w z) (quad v z) := by
  let U := w.R + v.R
  have p : w.R ≤ U := by have := v.r;unfold U;grind
  have q : v.R ≤ U := by have := w.r;unfold U;grind
  exact Low.same_trans (enlarge w z p) (Low.same_trans
    (same_box (w:=wide w U p) (v:=wide v U q) s rfl z) (reverse (enlarge v z q)))

theorem unique (s : Agree w v) (B T ρ : Rat) (u : Vec Int) :
    SameLimit (integral w B T ρ u) (integral v B T ρ u) := by
  have a := same_mul (same_self (cauchy_constant B)) (independent s (output ρ (B*T) u))
  unfold integral
  simpa only [quad,← Rat.mul_assoc] using a

theorem cost_unique (s : Agree w v) (B T ρ : Rat) (l D : Nat) [NeZero l] (xs : List (Vec Int)) :
    SameLimit (fun n => Low.paperCost l D n xs (fun u => integral w B T ρ u n))
      (fun n => Low.paperCost l D n xs (fun u => integral v B T ρ u n)) :=
  costs l D xs (fun u _ => unique s B T ρ u)

#print axioms independent
#print axioms unique
#print axioms cost_unique
end Egyptian.CubeUnique
