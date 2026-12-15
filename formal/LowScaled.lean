import LowOutputs
import LowSquares

/-! Scaled support and the squared cost of completing the main factor.
The two analytic inputs are the support and size bounds for the integral.
Constants are displayed explicitly. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.Orbit (Vec)
open Egyptian.Critical (magnitude)
open Egyptian.Harmonic (recp positive)
set_option maxHeartbeats 2200000
variable {l D N : Nat} [NeZero l] {U ρ B T A C : Rat}

theorem sq_nonneg (a : Rat) : 0 ≤ a^2 := by
  by_cases h : 0 ≤ a
  · have := Rat.mul_nonneg h h;grind
  · have b : 0 ≤ -a := by grind
    have := Rat.mul_nonneg b b
    grind

/-- Coordinates in the rectangle obtained by applying diag(rho,1/rho). -/
def Rect (ρ U : Rat) (u : Vec Int) :=
  ρ*↑u.i.natAbs ≤ U ∧ (↑u.j.natAbs:Rat) ≤ U*ρ

theorem rect_pair (pr : 0 < ρ) {u v : Vec Int} (a : Rect ρ U u) (b : Rect ρ U v) :
    (↑u.i.natAbs:Rat) * ↑v.j.natAbs ≤ U^2 := by
  have p := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt pr) Rat.natCast_nonneg) a.1
  have e := Rat.mul_le_mul_of_nonneg_right a.1 (Rat.natCast_nonneg (a:=v.j.natAbs))
  have f := Rat.mul_le_mul_of_nonneg_left b.2 p
  apply Rat.le_of_mul_le_mul_left _ pr
  grind

theorem rect_count (s : List (Vec Int)) (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    (pr : 0 < ρ) (box : ∀ u ∈ s, Rect ρ U u) :
    (↑s.length:Rat) ≤ 4+4*U^2 :=
  output_count s nd p (sq_nonneg _) (fun u hu v hv => rect_pair pr (box u hu) (box v hv))

theorem rectangle_cost (ln : l ≤ N) (dn : D ≤ N)
    (s : List (Vec Int)) (I : Vec Int → Rat) (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    (pr : 0 < ρ) (box : ∀ u ∈ s, Rect ρ U u) (hI : ∀ u ∈ s, magnitude (I u) ≤ A) :
    totalCost l D N s I ≤ 256 * (1 + U^2) * A^2 * recp (l^3) * (recp (max 1 D))^2 := by
  have g : 0 ≤ 64 * A^2 * recp (l^3) * (recp (max 1 D))^2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (sq_nonneg _))
      (Rat.le_of_lt (positive _ (Nat.pow_pos (Nat.pos_of_neZero _))))) (sq_nonneg _)
  refine Rat.le_trans (total_bound ln dn s I p hI) ?_
  have e := Rat.mul_le_mul_of_nonneg_right (rect_count s nd p pr box) g
  grind

/-- Lines 555-557, with separate constants A and C in the hypotheses
|I| <= A B and |P u|_infinity <= C B T. No loss in rho. -/
theorem scaled_cost (ln : l ≤ N) (dn : D ≤ N)
    (s : List (Vec Int)) (I : Vec Int → Rat) (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    (pr : 0 < ρ) (unit : 1 ≤ B*T)
    (box : ∀ u ∈ s, Rect ρ (C*(B*T)) u) (hI : ∀ u ∈ s, magnitude (I u) ≤ A*B) :
    totalCost l D N s I ≤
      256*(1+C^2)*A^2 * B^4*T^2 * recp (l^3) * (recp (max 1 D))^2 := by
  have e := rectangle_cost ln dn s I nd p pr box hI
  have h : 1 ≤ (B*T)^2 := by
    have v := Rat.mul_le_mul_of_nonneg_left unit (show 0 ≤ B*T by grind)
    grind
  have g : 0 ≤ 256*(A*B)^2 * recp (l^3) * (recp (max 1 D))^2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (sq_nonneg _))
      (Rat.le_of_lt (positive _ (Nat.pow_pos (Nat.pos_of_neZero _))))) (sq_nonneg _)
  have t := Rat.mul_le_mul_of_nonneg_right h g
  grind

#print axioms sq_nonneg
#print axioms rect_pair
#print axioms rect_count
#print axioms rectangle_cost
#print axioms scaled_cost
end Egyptian.Low
