import CubeContinuity
import CubeUnique

namespace Egyptian.CubeScale
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights Egyptian.CubeKernel
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.LiPoint (den pos twice)
open Egyptian.Low (SameLimit same_self cauchy_constant same_mul)
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Egyptian.CubeRate Egyptian.CubePoint Egyptian.CubeContinuity
open Egyptian.CubeIntegral (volume integral output)
open Egyptian.Orbit (Vec)
open Egyptian.Harmonic (posmul)

theorem geo_quad (w : Weights) (z : Col) : Geo (quad w z) (volume w*budget w) := by
  intro n
  rw [Rat.mul_assoc]
  exact ClassError.scale (CubeIntegral.volume_nn w) (increment (stable w z) n)

theorem uniform {w v : Weights} (h : Agree w v) (z : Col) (n : Nat) :
    Near (quad w z n) (quad v z n)
      (2*(volume w*budget w+volume v*budget v)*recp (den n)) :=
  point (Rat.mul_nonneg (CubeIntegral.volume_nn w) (budget_nn w))
    (Rat.mul_nonneg (CubeIntegral.volume_nn v) (budget_nn v))
    (geo_quad w z) (geo_quad v z) (CubeUnique.independent h z) n

theorem moving_unique {w v : Weights} {x y : Nat → Col} (h : Agree w v) (s : Related x y) :
    SameLimit (moving w x) (moving v y) := by
  have a := moving_same w s
  have b := moving_same v s
  exact Low.same_trans a (diagonal a.2.1 b.2.1 (fun n => uniform h (y n) n))

abbrev Seq := Nat → Rat
def Away (f : Seq) := ∃ c : Rat, 0 < c ∧ ∃ N : Nat, ∀ n, N ≤ n → c ≤ f n

theorem product {f g : Seq} (p : Away f) (q : Away g) : Away (fun n => f n*g n) := by
  obtain ⟨a,pa,j,x⟩ := p
  obtain ⟨b,pb,k,y⟩ := q
  refine ⟨a*b,posmul pa pb,j+k,fun n hn => ?_⟩
  have u := x n (by omega)
  have v := y n (by omega)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt pb))
    (Rat.mul_le_mul_of_nonneg_left v (Rat.le_trans (Rat.le_of_lt pa) u))

theorem inv_bd {x c : Rat} (p : 0 < c) (a : c ≤ x) : Near (1/x) 0 (1/c) := by
  have q : 0 < x := by grind
  have h : 0 < 1/x := by rw [Rat.div_def,Rat.one_mul];exact Rat.inv_pos.mpr q
  have u := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt h)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q)] at u
  have t : 1/x ≤ 1/c := by
    apply Rat.le_of_mul_le_mul_right _ p
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  unfold Near;grind

theorem inv_move {x y a b e : Rat} (pa : 0 < a) (pb : 0 < b) (u : a ≤ x) (v : b ≤ y)
    (h : Near x y e) : Near (1/x) (1/y) ((1/a*(1/b))*e) := by
  have z := mul (inv_bd pa u) (mul (inv_bd pb v) h)
  have p : (1/x)*x=1 := Rat.div_mul_cancel (by grind)
  have q : (1/y)*y=1 := Rat.div_mul_cancel (by grind)
  rw [q,Rat.mul_one,Rat.mul_comm (1/y),← Rat.mul_assoc,p,Rat.one_mul] at z
  rw [Rat.mul_assoc]
  exact ⟨z.2,z.1⟩

theorem inv_cross {f g : Seq} (p : Away f) (q : Away g) (s : SameLimit f g) :
    Cross (fun n => 1/f n) (fun n => 1/g n) := by
  obtain ⟨a,pa,j,x⟩ := p
  obtain ⟨b,pb,k,y⟩ := q
  intro d
  let t := ((↑d:Rat)*(1/a*(1/b))).ceil.toNat
  obtain ⟨r,h⟩ := dyadic s t
  refine ⟨r+j+k,fun m n u v => ?_⟩
  exact times (inv_move pa pb (x m (by omega)) (y n (by omega))
    (h m n (by omega) (by omega))) (Nat.le_refl t)

theorem divide {f g x y : Seq} (p : Away x) (q : Away y)
    (s : SameLimit f g) (h : SameLimit x y) :
    SameLimit (fun n => f n/x n) (fun n => g n/y n) := by
  have w := cross_same (inv_cross p p (same_self h.1)) (inv_cross q q (same_self h.2.1))
    (inv_cross p q h)
  simpa only [Rat.div_def,Rat.one_mul] using same_mul s w

#print axioms uniform
#print axioms moving_unique
#print axioms divide
end Egyptian.CubeScale
