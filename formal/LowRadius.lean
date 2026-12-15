import LowTerminal

/-! Rounding the physical radius. A radius below one is allowed:
there are then no positive orders, but the target still contributes. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.Harmonic (recp positive inverse)
open Egyptian.Orbit (Vec)
open Egyptian.Critical (magnitude)
open Egyptian.Enclosures (CauchyQ)
set_option maxHeartbeats 2300000
variable {l n : Nat} [NeZero l] {A B C T ρ K R : Rat}

def cutoff (R : Rat) := R.floor.toNat
def radius (l : Nat) (B K : Rat) := B / (K * ↑l)

theorem cutoff_spec (pn : 0 < n) : n ≤ cutoff R ↔ (↑n:Rat) ≤ R := by
  rw [← Rat.intCast_natCast,← Rat.le_floor_iff]
  unfold cutoff
  omega

theorem cutoff_empty (h : R < 1) : cutoff R = 0 := by
  have t := cutoff_spec (R:=R) Nat.one_pos
  have q : ¬ 1 ≤ cutoff R := by intro e;have := t.mp e;grind
  omega

theorem radius_round (R : Rat) :
    R * recp (max 1 (cutoff R)) ≤ 2 := by
  let w := max 1 (cutoff R)
  have u := Rat.intCast_le_intCast.mpr (show R.floor+1 ≤ (↑(2*w):Int) by
    unfold w cutoff;omega)
  rw [Rat.intCast_natCast,Rat.natCast_mul] at u
  have p : 0 < w := by unfold w;omega
  have h := Rat.mul_le_mul_of_nonneg_right
    (Rat.le_trans (Rat.le_of_lt (Rat.lt_floor_add_one R)) u) (Rat.le_of_lt (positive w p))
  have a := inverse w p
  change R*recp w ≤ 2
  grind

theorem class_radius {I : Rat} {N : Nat} (ln : l ≤ N) (dn : cutoff R ≤ N)
    (pos : 0 < R) (bound : magnitude I ≤ B) (u : Vec Int) (z : Row l) :
    ClassError.Near (cut (cutoff R) u I z) (target N u I z)
      (16*B*recp (l^3)/R) := by
  have h := all_cuts ln dn bound u z
  have p := Rat.mul_nonneg (Rat.le_trans (Critical.mag I).1 bound)
    (Rat.le_of_lt (positive (l^3) (Nat.pow_pos (Nat.pos_of_neZero _))))
  have t := Rat.mul_le_mul_of_nonneg_left (radius_round R) p
  have w := Rat.div_mul_cancel (a:=16*B*recp (l^3)) (Rat.ne_of_gt pos)
  have e : 8*B*recp (l^3)*recp (max 1 (cutoff R)) ≤ 16*B*recp (l^3)/R := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [w];grind
  unfold ClassError.Near at *
  grind

/-- The bound at a positive unrounded radius, in cleared form. -/
theorem raw_radius (l : Nat) [NeZero l] (pos : 0 < R) (A B C T : Rat) :
    (256*(1+C^2)*A^2 * B^4*T^2 * recp (l^3) * (recp (max 1 (cutoff R)))^2) *
      (↑(l^3)*R^2) ≤ 1024*(1+C^2)*A^2 * B^4*T^2 := by
  have t := radius_round R
  have h := Rat.mul_nonneg (Rat.le_of_lt pos)
    (Rat.le_of_lt (positive (max 1 (cutoff R)) (by omega)))
  have r := Critical.sq_bound (a:=R * recp (max 1 (cutoff R))) (b:=2) (by grind) Rat.le_refl
  have c := sq_nonneg C
  have p := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (show 0 ≤ 256*(1+C^2) by grind) (sq_nonneg A)) (sq_nonneg (B^2))) (sq_nonneg T)
  have z := Rat.mul_le_mul_of_nonneg_left r p
  have e := inverse (l^3) (Nat.pow_pos (Nat.pos_of_neZero _))
  rw [show (256*(1+C^2)*A^2 * B^4*T^2 * recp (l^3) * (recp (max 1 (cutoff R)))^2) *
      (↑(l^3)*R^2) =
      (recp (l^3)*↑(l^3)) * (256*(1+C^2)*A^2 * B^4*T^2 *
        ((R * recp (max 1 (cutoff R))) * (R * recp (max 1 (cutoff R))))) by grind,e]
  grind

theorem radius_square (l : Nat) [NeZero l] (pk : 0 < K) (kb : K ≤ B) :
    recp (l^3) * (B * recp (max 1 (cutoff (radius l B K))))^2 ≤ 4*K*B := by
  let D := max 1 (cutoff (radius l B K))
  have pc : 0 < (↑l:Rat) := Rat.natCast_pos.mpr (Nat.pos_of_neZero l)
  have t := Rat.mul_pos pk pc
  have f : radius l B K * (K*↑l) = B := Rat.div_mul_cancel (Rat.ne_of_gt t)
  have a := Rat.mul_le_mul_of_nonneg_right (radius_round (radius l B K)) (Rat.le_of_lt t)
  have h : B * recp D ≤ 2 * (K*↑l) := by
    change radius l B K * recp D * (K*↑l) ≤ _ at a
    conv => lhs;rw [← f]
    grind
  have p : 0 < D := by unfold D;omega
  have e := Rat.mul_nonneg (Rat.le_trans (Rat.le_of_lt pk) kb) (Rat.le_of_lt (positive D p))
  have s := Critical.sq_bound (a:=B*recp D) (b:=2*(K*↑l)) (by grind) Rat.le_refl
  have r := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt
    (positive (l^3) (Nat.pow_pos (Nat.pos_of_neZero _))))
  have y := inverse (l^3) (Nat.pow_pos (Nat.pos_of_neZero _))
  rw [Rat.natCast_pow] at y
  have w : recp (l^3) * (B * recp D)^2 ≤ 4*K*K*recp l := by
    have q := inverse l (Nat.pos_of_neZero _)
    apply Rat.le_of_mul_le_mul_right _ pc
    have b := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt pc)
    rw [show recp (l^3) * (2*(K*↑l)*(2*(K*↑l)))*↑l =
        (recp (l^3)*(↑l)^3)*(4*K*K) by grind,y] at b
    grind
  have j := Rat.mul_le_mul_of_nonneg_left (ClassError.atMostOne (Nat.pos_of_neZero l))
    (sq_nonneg K)
  have b := Rat.mul_le_mul_of_nonneg_left kb (Rat.le_of_lt pk)
  refine Rat.le_trans w ?_
  grind

theorem radius_bound (l : Nat) [NeZero l] (pk : 0 < K) (kb : K ≤ B) (A C T : Rat) :
    256*(1+C^2)*A^2 * B^4*T^2 * recp (l^3) * (recp (max 1 (cutoff (radius l B K))))^2 ≤
      1024*(1+C^2)*A^2 * K*B^3*T^2 := by
  have c := sq_nonneg C
  have p := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (show 0 ≤ 256*(1+C^2) by grind) (sq_nonneg A)) (sq_nonneg B)) (sq_nonneg T)
  have e := Rat.mul_le_mul_of_nonneg_left (radius_square l pk kb) p
  grind

/-- Completion alone at D_* = B/(K l), including the empty cutoff.
No claim on the other contributions to the mean square is implicit. -/
theorem at_radius {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {χ : Family l F} (hχ : ValidThrough χ (cutoff (radius l B K)))
    (s : List (Vec Int)) (I : Vec Int → Nat → Rat)
    (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    (pk : 0 < K) (kb : K ≤ B) (pr : 0 < ρ) (unit : 1 ≤ B*T)
    (box : ∀ u ∈ s, Rect ρ (C*(B*T)) u) (hI : ∀ u ∈ s, CauchyQ (I u))
    {J : Nat} (bd : ∀ n, J ≤ n → ∀ u ∈ s, magnitude (I u n) ≤ A*B) :
    let D := cutoff (radius l B K)
    (∀ n, fieldCost χ D n s (fun u => I u n) =
      evalQ F (paperCost l D n s (fun u => I u n))) ∧
    CauchyQ (fun n => paperCost l D n s (fun u => I u n)) ∧
    ∀ d : Nat, ∃ R, ∀ n, R ≤ n →
      (↑d:Rat) * (paperCost l D n s (fun u => I u n) -
        1024*(1+C^2)*A^2 * K*B^3*T^2) ≤ 1 := by
  have h := terminal hχ s I nd p pr unit box hI bd
  refine ⟨h.1,h.2.1,fun d => ?_⟩
  obtain ⟨R,t⟩ := h.2.2 d
  refine ⟨R,fun n hn => ?_⟩
  have e := t n hn
  have a := Rat.mul_le_mul_of_nonneg_left (radius_bound l pk kb A C T) (Rat.natCast_nonneg (a:=d))
  grind

#print axioms cutoff_spec
#print axioms cutoff_empty
#print axioms radius_round
#print axioms class_radius
#print axioms raw_radius
#print axioms radius_square
#print axioms radius_bound
#print axioms at_radius
end Egyptian.Low
