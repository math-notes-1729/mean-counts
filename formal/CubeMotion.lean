import CubePoint

namespace Egyptian.CubeMotion
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeRate Egyptian.CubePoint
open Egyptian.CubeIntegral (volume)
open Egyptian.Orbit (Sym Vec)

theorem solve_close {Y : Mat} {u v : Col} {D e : Rat}
    (b : Box (inv Y) D) (s : Close u v e) :
    Close (solve Y u) (solve Y v) (2*D*e) := by
  have p : Small (diff u v) e := by simp only [Small,diff,Near,Close] at *;grind
  have h := mv b p
  simp only [Small,Close,Near,diff,solve,Sym.mv] at h ⊢
  grind

def lip (w : Weights) := w.D*w.H * (w.L * (2+2*(w.D*w.R)))

theorem lip_nn (w : Weights) : 0 ≤ lip w :=
  Rat.mul_nonneg (Rat.mul_nonneg w.d w.h) (Rat.mul_nonneg w.l
    (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide)
      (Rat.mul_nonneg w.d (Rat.le_of_lt w.r)))))

theorem change_z (w : Weights) {u v : Col} {N : Nat} (s : Close u v (recp (den N)))
    (Y : Mat) (n : Nat) :
    Near (kernel w u n Y) (kernel w v n Y)
      (w.D*w.H*(w.L*(2*recp (den n)+2*(w.D*w.R)*recp (den N)))) := by
  have t := Rat.mul_nonneg w.d (Rat.le_of_lt w.r)
  have p := Rat.le_of_lt (positive _ (pos n))
  have q := Rat.le_of_lt (positive _ (pos N))
  by_cases h : w.phi n Y = 0
  · have := Rat.mul_nonneg (Rat.mul_nonneg w.d w.h) (Rat.mul_nonneg w.l
      (Rat.add_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) p)
        (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) t) q)))
    unfold Near kernel density;rw [h];grind
  obtain ⟨b,d,c⟩ := w.support _ _ h
  have z := solve_close (inv_box b d c) s
  have a := w.reg_v n (solve Y u) (solve Y v) _ z
  have r := w.reg_v n (solve Y u) (solve Y u) 0 (by unfold Close Near;grind)
  have x := mul (size w n Y) a
  have y := mul (size w n Y) r
  unfold kernel
  unfold Near at x y ⊢;grind

theorem at_level (w : Weights) {u v : Col} {n : Nat} (s : Close u v (recp (den n))) :
    Near (result w.R (kernel w u) n) (result w.R (kernel w v) n) (lip w*recp (den n)) := by
  have h := compare (R:=w.R) n _ (fun k Y => change_z w s Y k)
  unfold lip;unfold Near at h ⊢;grind

def modulus (w : Weights) := volume w*(4*budget w+lip w)

theorem joint (w : Weights) {u v : Col} {n j k : Nat} (hj : n ≤ j) (hk : n ≤ k)
    (s : Close u v (recp (den n))) :
    Near (quad w u j) (quad w v k) (modulus w*recp (den n)) := by
  have a := rest (budget_nn w) (f:=result w.R (kernel w u)) (increment (stable w u)) hj
  have b := rest (budget_nn w) (f:=result w.R (kernel w v)) (increment (stable w v)) hk
  have t := at_level w s
  have z : Near (result w.R (kernel w u) j) (result w.R (kernel w v) k)
      ((4*budget w+lip w)*recp (den n)) := by unfold Near at *;grind
  unfold quad modulus
  rw [Rat.mul_assoc (volume w)]
  exact ClassError.scale (CubeIntegral.volume_nn w) z

#print axioms change_z
#print axioms at_level
#print axioms joint
end Egyptian.CubeMotion
