import CubeWeights

namespace Egyptian.CubeExample
open Egyptian.CubeMean Egyptian.CubeWeights Egyptian.CubeMatrix
open Egyptian.Harmonic (recp positive)
open Egyptian.LiPoint (den pos)
open Egyptian.ClassError (Near)
set_option autoImplicit false
set_option maxHeartbeats 1600000

def tent (r : Rat) := max 0 (1-4*r)
def md (Y : Mat) := max (Y.A-1).abs (max Y.B.abs (Y.C-1).abs)
def vd (v : Col) := max (v.i-1).abs v.j.abs

theorem mx {a b c d e : Rat} (h : Near a b e) (g : Near c d e) :
    Near (max a c) (max b d) e := by
  unfold Near at *
  simp only [Rat.max_def]
  split <;> split <;> grind

theorem vals (a b : Rat) : a ≤ max a b ∧ b ≤ max a b := by
  rw [Rat.max_def];split <;> grind

theorem shift_abs {a b e : Rat} (h : Near a b e) (c : Rat) :
    Near (a-c).abs (b-c).abs e := by
  unfold Near at *
  by_cases x : 0 ≤ a-c <;> by_cases y : 0 ≤ b-c
    <;> (first | rw [Rat.abs_of_nonneg x] | rw [Rat.abs_of_nonpos (by grind : a-c ≤ 0)])
    <;> (first | rw [Rat.abs_of_nonneg y] | rw [Rat.abs_of_nonpos (by grind : b-c ≤ 0)])
    <;> grind

theorem move_abs {a b e : Rat} (h : Near a b e) : Near a.abs b.abs e := by
  have v := shift_abs h 0
  rwa [show a-0=a by grind,show b-0=b by grind] at v

theorem tent_change {x y e : Rat} (h : Near x y e) (n : Nat) :
    Near (tent x) (tent y) (4*(recp (den n)+e)) := by
  have a := positive _ (pos n)
  unfold tent
  apply mx <;> unfold Near at * <;> grind

theorem tent_size {x : Rat} (p : 0 ≤ x) : Near (tent x) 0 1 := by
  unfold tent Near;rw [Rat.max_def];split <;> grind

theorem tent_support {x : Rat} (h : tent x ≠ 0) : x < 1/4 := by
  unfold tent at h;rw [Rat.max_def] at h;split at h <;> grind

theorem narrow (a : Rat) (h : a.abs < 1/4) : -1/4 < a ∧ a < 1/4 := by
  by_cases e : 0 ≤ a
  · rw [Rat.abs_of_nonneg e] at h;grind
  · rw [Rat.abs_of_nonpos (by grind : a ≤ 0)] at h;grind

theorem matrix_support (Y : Mat) (h : tent (md Y) ≠ 0) :
    Box Y (3/2) ∧ 0 < Y.det ∧ 1/Y.det ≤ 2 := by
  have o := tent_support h
  unfold md at o
  have a := vals (Y.A-1).abs (max Y.B.abs (Y.C-1).abs)
  have b := vals Y.B.abs (Y.C-1).abs
  have c := narrow (Y.A-1) (by grind)
  have d := narrow Y.B (by grind)
  have e := narrow (Y.C-1) (by grind)
  have x := Rat.mul_nonneg (show 0 ≤ 4*Y.A-3 by grind) (show 0 ≤ 4*Y.C-3 by grind)
  have y := Rat.mul_nonneg (show 0 ≤ 1-4*Y.B by grind) (show 0 ≤ 1+4*Y.B by grind)
  have t : 1 ≤ 2*Y.det := by unfold Orbit.Sym.det;grind
  have p : 0 < Y.det := by grind
  refine ⟨by unfold Box Near;grind,p,?_⟩
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  exact t

def sample : Weights where
  R := 3/2
  S := 2
  D := 2
  H := 1
  L := 4
  r := by decide +kernel
  s := by decide
  d := by decide
  h := by decide
  l := by decide
  phi _ Y := tent (md Y)
  psi _ x := tent (vd x)
  matrix _ Y := tent_size (Rat.le_trans Rat.abs_nonneg (vals _ _).1)
  column _ x := tent_size (Rat.le_trans Rat.abs_nonneg (vals _ _).1)
  support _ := matrix_support
  range_col _ v h := by
    have x := tent_support h
    unfold vd at x
    have := vals (v.i-1).abs v.j.abs
    have a := narrow (v.i-1) (by grind)
    have b := narrow v.j (by grind)
    unfold Small Near;grind
  reg_m n Y Z e h := by
    simp only [Box,sub,Near] at h
    apply tent_change
    exact mx (shift_abs (by unfold Near;grind) 1)
      (mx (move_abs (by unfold Near;grind)) (shift_abs (by unfold Near;grind) 1))
  reg_v n v w e h := tent_change (mx (shift_abs h.1 1) (move_abs h.2)) n

theorem nontrivial :
    kernel sample ⟨1,0⟩ 0 ⟨1,0,1⟩ = 1 ∧
    kernel sample ⟨1,0⟩ 3 ⟨15/16,3/16,15/16⟩ > 0 := by decide +kernel

#print axioms matrix_support
#print axioms nontrivial
end Egyptian.CubeExample
