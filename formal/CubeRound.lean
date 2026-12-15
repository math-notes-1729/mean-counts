import CubeIntegral

namespace Egyptian.CubeRound
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeIntegral (volume integral inside)
open Egyptian.Orbit (Vec)
open Egyptian.Low (sq_nonneg)

def factor (l D : Nat) := recp (l^2)*recp (max 1 D)
def upper (w : Weights) (l D : Nat) (B T K : Rat) :=
  512*(1+(2*w.R*w.S)^2)*(CubeIntegral.cost w)^2*K*B^3*T^2*factor l D

theorem saving (l D : Nat) [NeZero l] :
    0 < factor l D ∧ factor l D ≤ 1 := by
  have p : 0 < l^2 := Nat.pow_pos (Nat.pos_of_neZero _)
  have q : 0 < max 1 D := by omega
  have a := Rat.mul_le_mul_of_nonneg_right (ClassError.atMostOne p) (Rat.le_of_lt (positive _ q))
  have b := ClassError.atMostOne q
  unfold factor
  exact ⟨Harmonic.posmul (positive _ p) (positive _ q),by grind⟩

theorem cancel_l (l : Nat) [NeZero l] :
    (↑l:Rat) * recp (l^3) = recp (l^2) := by
  have p : 0 < l^2 := Nat.pow_pos (Nat.pos_of_neZero _)
  have q : 0 < l^3 := Nat.pow_pos (Nat.pos_of_neZero _)
  have x := inverse _ q
  have y := inverse _ p
  have z : (↑(l^2):Rat) * ↑l = ↑(l^3) := by rw [← Rat.natCast_mul,Nat.pow_succ l 2]
  calc
    _ = ((↑l:Rat)*recp (l^3))*(recp (l^2)*↑(l^2)) := by rw [y,Rat.mul_one]
    _ = recp (l^2)*(recp (l^3)*(↑(l^2)*↑l)) := by grind
    _ = _ := by rw [z,x,Rat.mul_one]

theorem rounding {l D : Nat} [NeZero l] {B K : Rat} (p : 0 ≤ K)
    (h : B ≤ (↑D+1)*(K*↑l)) :
    B*recp (l^3)*(recp (max 1 D))^2 ≤ 2*K*factor l D := by
  let m := max 1 D
  have pm : 0 < m := by unfold m;omega
  have c := Rat.natCast_le_natCast.mpr (show D+1 ≤ 2*m by unfold m;omega)
  rw [Rat.natCast_add,Rat.natCast_mul] at c
  have d := Rat.mul_le_mul_of_nonneg_right c (Rat.mul_nonneg p (Rat.natCast_nonneg (a:=l)))
  have b : B ≤ 2*↑m*(K*↑l) := by grind
  have a := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (positive (l^3)
    (Nat.pow_pos (Nat.pos_of_neZero _))))
  have r := Rat.mul_le_mul_of_nonneg_right a (sq_nonneg (recp m))
  refine Rat.le_trans r ?_
  unfold factor
  rw [show 2*↑m*(K*↑l)*recp (l^3)*(recp m)^2 =
    2*K*((↑l*recp (l^3))*recp m)*(recp m*↑m) by grind,cancel_l,inverse _ pm,Rat.mul_one]
  exact Rat.le_refl

theorem sharpen (w : Weights) {l D : Nat} [NeZero l] {B T K : Rat}
    (b : 0 ≤ B) (p : 0 ≤ K) (h : B ≤ (↑D+1)*(K*↑l)) :
    256*(1+(2*w.R*w.S)^2)*(CubeIntegral.cost w)^2*B^4*T^2*recp (l^3)*(recp (max 1 D))^2 ≤
    upper w l D B T K := by
  have c := sq_nonneg (2*w.R*w.S)
  have a := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (show 0 ≤ 256*(1+(2*w.R*w.S)^2) by grind) (sq_nonneg (CubeIntegral.cost w)))
    (Rat.pow_nonneg (n:=3) b)) (sq_nonneg T)
  have e := Rat.mul_le_mul_of_nonneg_left (rounding p h) a
  unfold upper;grind

#print axioms saving
#print axioms rounding
#print axioms sharpen
end Egyptian.CubeRound
