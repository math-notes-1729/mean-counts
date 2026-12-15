import CubeFloor
import CubeReal
import CubeSqrt

namespace Egyptian.CubeRadical
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeSqrt Egyptian.CubePoint Egyptian.CubeScale Egyptian.CubeFloor
open Egyptian.CubeReal Egyptian.CubeContinuity

theorem unsquare {x y : Rat} (q : 0 ≤ y) (h : x^2 ≤ y^2+1) : x ≤ y+1 := by
  by_cases w : y+1 < x
  · have a := Rat.mul_lt_mul_of_pos_right w (show 0 < x by grind)
    have b := Rat.mul_lt_mul_of_pos_left w (show 0 < y+1 by grind)
    grind
  · grind

theorem sqrt_cross {f g : Seq} (u : ∀ n, 0 ≤ f n) (v : ∀ n, 0 ≤ g n)
    (h : SameLimit (sq f) (sq g)) : Cross f g := by
  intro d
  obtain ⟨r,s⟩ := h.2.2 (d^2)
  refine ⟨r,fun m n a b => ?_⟩
  have z := s m n a b
  rw [Rat.natCast_pow] at z
  have p := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d)) (u m)
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d)) (v n)
  unfold Near sq at z
  exact ⟨unsquare q (by grind),unsquare p (by grind)⟩

theorem unique {f g : Seq} (u : ∀ n, 0 ≤ f n) (v : ∀ n, 0 ≤ g n)
    (h : SameLimit (sq f) (sq g)) : SameLimit f g :=
  cross_same (sqrt_cross u u (same_self h.1)) (sqrt_cross v v (same_self h.2.1)) (sqrt_cross u v h)

theorem positive_root {f : Seq} (p : Away f) (s : CauchyQ f) : Away (sqrt f) := by
  obtain ⟨c,h,j,a⟩ := away_same (reverse (square_limit p s)) p
  let b := if c ≤ 1 then c else 1
  have p' : 0 < b := by unfold b;split <;> grind
  refine ⟨b,p',j,fun n hn => ?_⟩
  have x : c ≤ (sqrt f n)^2 := a n hn
  have y : 0 ≤ sqrt f n := root_nn _ _
  by_cases e : sqrt f n ≤ 1
  · have := Rat.mul_le_mul_of_nonneg_left e y
    unfold b;split <;> grind
  · unfold b;split <;> grind

theorem sqrt_same {f g : Seq} (p : Away f) (q : Away g) (h : SameLimit f g) :
    SameLimit (sqrt f) (sqrt g) :=
  unique (fun _ => root_nn _ _) (fun _ => root_nn _ _)
    (Low.same_trans (square_limit p h.1)
      (Low.same_trans h (reverse (square_limit q h.2.1))))

structure Parameters where
  B : Seq
  T : Seq
  K : Seq
  b : CauchyQ B
  t : CauchyQ T
  k : CauchyQ K
  unit : ∃ j, ∀ n, j ≤ n → 1 ≤ B n*T n
  pb : Away B
  pk : Away K

def scales (x : Parameters) : Scales where
  B := x.B
  T := x.T
  rho := sqrt x.K
  b := x.b
  t := x.t
  r := (sqrt_same x.pk x.pk (same_self x.k)).1
  unit := x.unit
  pos := positive_root x.pk x.k

def Same (x y : Parameters) := SameLimit x.B y.B ∧ SameLimit x.T y.T ∧ SameLimit x.K y.K

theorem same {x y : Parameters} (h : Same x y) : Equal (scales x) (scales y) :=
  ⟨h.1,h.2.1,sqrt_same x.pk y.pk h.2.2⟩

theorem root_spec (x : Parameters) : SameLimit (sq (scales x).rho) x.K :=
  square_limit x.pk x.k

#print axioms unique
#print axioms positive_root
#print axioms sqrt_same
#print axioms same
#print axioms root_spec
end Egyptian.CubeRadical
