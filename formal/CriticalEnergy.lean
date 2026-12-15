import CriticalPlane

/-! A finite square-sum bound from a positive majorant. -/
namespace Egyptian.Critical
open Egyptian.Harmonic
set_option maxHeartbeats 1500000
variable {L i j : Nat} {f g : Test} {a b e : Rat}

theorem axis_single (hi : i < L) (a : Rat) :
    axis L (fun x => if i=x then a else 0) = a :=
  Selberg.diagonal (List.nodup_range' 1) i
    (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩) a

theorem grid_single (hi : i < L) (hj : j < L) (a : Rat) :
    grid L (fun x y => if i=x ∧ j=y then a else 0) = a := by
  refine Eq.trans (axis_congr ?_) (axis_single hi a)
  intro x _
  by_cases u : i=x
  · simp only [u,true_and,ite_true]
    exact axis_single hj a
  · simp [u,axis_const]

theorem grid_mono (u : ∀ i j, i < L → j < L → f i j ≤ g i j) :
    grid L f ≤ grid L g := by
  apply mass_mono
  intro i _ hi
  apply mass_mono
  exact fun j _ hj => u i j (by omega) (by omega)

theorem bounded (h : ∀ i j, 0 ≤ f i j) (hi : i < L) (hj : j < L) :
    f i j ≤ grid L f := by
  rw [← grid_single hi hj (f i j)]
  apply grid_mono
  intro x y _ _
  split
  next t => rw [t.1,t.2]; exact Rat.le_refl
  next => exact h x y

theorem sq_bound (h : -b ≤ a ∧ a ≤ b) (u : b ≤ e) : a*a ≤ e*b := by
  have v : 0 ≤ b := by grind
  have t := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  have w := Rat.mul_le_mul_of_nonneg_right u v
  grind

theorem grid_scale (L : Nat) (e : Rat) (f : Test) :
    grid L (fun i j => e*f i j) = e*grid L f := by simp only [grid,axis_scale]

theorem grid_square (h : ∀ i j, -g i j ≤ f i j ∧ f i j ≤ g i j) (u : grid L g ≤ e) :
    grid L (fun i j => f i j * f i j) ≤ e*e := by
  have b (i j) : 0 ≤ g i j := by have := h i j; grind
  have t := Rat.mul_le_mul_of_nonneg_left u (Rat.le_trans (grid_nn b) u)
  rw [← grid_scale] at t
  exact Rat.le_trans (grid_mono (fun i j hi hj =>
    sq_bound (h i j) (Rat.le_trans (bounded b hi hj) u))) t

#print axioms grid_single
#print axioms grid_square
end Egyptian.Critical
