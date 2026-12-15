import IntegerMean
import LogScale

namespace Egyptian.IntegralLog
open Egyptian.Enclosures Egyptian.Harmonic Egyptian.Dyadic Egyptian.Fourth
open Egyptian.IntegerMean
set_option maxHeartbeats 1800000

theorem factor_bound {x y n : Rat} (px : 0 ≤ x) (py : 0 ≤ y)
    (a : x ≤ 3*n) (b : y ≤ 3*n) :
    0 ≤ x*x+x*y+y*y ∧ x*x+x*y+y*y ≤ 27*n*n := by
  have i := Rat.mul_nonneg px px
  have j := Rat.mul_nonneg px py
  have k := Rat.mul_nonneg py py
  have t := Rat.le_trans px a
  have r := Rat.mul_le_mul_of_nonneg_left a px
  have s := Rat.mul_le_mul_of_nonneg_left b py
  have u := Rat.mul_le_mul_of_nonneg_left b px
  have v := Rat.mul_le_mul_of_nonneg_left a t
  have w := Rat.mul_le_mul_of_nonneg_left b t
  grind

theorem cube_error {x y n s : Rat} (hs : 1 ≤ s) (pn : 0 ≤ n)
    (px : 0 ≤ x) (p : n ≤ 2*y) (q : y ≤ 2*n) (h : Err s x y n) :
    Err s (x^3) (y^3) (216*y^3) := by
  have bd : x ≤ 3*n := by
    have v := h.up
    by_cases e : x ≤ y
    · grind
    have e' := Rat.mul_le_mul_of_nonneg_right hs (show 0 ≤ x-y by grind)
    grind
  obtain ⟨a,b⟩ := factor_bound px (show 0 ≤ y by grind) bd (by grind)
  have l := Rat.mul_le_mul_of_nonneg_right h.up a
  have u := Rat.mul_le_mul_of_nonneg_right h.down a
  have g := Rat.mul_le_mul_of_nonneg_left b pn
  have z := power_mono pn p 3
  clear h bd a b
  constructor <;> grind

theorem actual_cube {j Y X s : Nat} (ps : 2 ≤ s) (pj : 2*s ≤ j)
    (py : 2*s ≤ Y) (px : 2^(2*s) ≤ X) :
    let z := (↑(L X):Rat)*logApprox 2 Y
    Err ↑s ((left X j)^3) (z^3) (216*z^3) := by
  have e := scale_error ps pj py px
  have f := nonneg_bounds ps py
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans f.2.2.1 f.2.2.2)
    (Rat.natCast_nonneg (a := L X))
  have l : 1/2 ≤ logApprox 2 Y := by
    obtain ⟨i,r⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ Y)
    have t := nest (1/3) (by decide +kernel) (by decide +kernel) 0 1 i
    have g : (1:Rat)/2 ≤ horner (1/3) 0 0 1 := by decide +kernel
    rw [logApprox,show ((2:Rat)-1)/(2+1)=1/3 by decide +kernel,r,Nat.add_comm 1 i]
    exact Rat.le_trans g t.1
  have u := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a := L X))
  have v := size_pos j
  have lp : 0 ≤ left X j := sum_nonneg (fun i h _ =>
    Rat.le_of_lt (positive i (Nat.lt_of_lt_of_le v h)))
  have sp := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ s)
  rw [Rat.natCast_ofNat] at sp
  exact cube_error sp Rat.natCast_nonneg lp (by grind) (by grind) e

theorem change_base {x y z : Rat} {k : Nat} (p : 0 ≤ y)
    (h : closeTo (4*k+4) x y) (e : Err (↑(216*(4*k+4):Nat)) z y (216*y)) :
    closeTo k x z := by
  obtain ⟨a,b⟩ := e
  simp only [closeTo,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at h a b ⊢
  have v := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) p
  have u : 0 ≤ z := by
    by_cases g : z ≤ y
    · have w := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ y-z by grind)
      grind
    grind
  have d : y ≤ 2*z := by
    by_cases g : z ≤ y
    · have w := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ y-z by grind)
      grind
    grind
  have w := Rat.mul_le_mul_of_nonneg_left d (Rat.natCast_nonneg (a := k))
  have s : (↑k:Rat)*(x-y) ≤ y/4 := by
    by_cases g : x ≤ y
    · have t := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ y-x by grind)
      grind
    grind
  have t : (↑k:Rat)*(y-x) ≤ y/4 := by
    by_cases g : y ≤ x
    · have t := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ x-y by grind)
      grind
    grind
  by_cases g : y ≤ z
  · have r := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ z-y by grind)
    grind
  have r := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (show 0 ≤ y-z by grind)
  grind

#print axioms cube_error
#print axioms actual_cube
#print axioms change_base
end Egyptian.IntegralLog
