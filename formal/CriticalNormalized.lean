import CriticalScale

/-! The normalized coefficient tail for one symmetric matrix, with
all l² column labels included. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.Enclosures
set_option maxHeartbeats 1600000
variable {L n D N : Nat} {f g : Test} {a b c e : Rat}

theorem square_mono (h : 0 ≤ a) (u : a ≤ b) : a*a ≤ b*b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left u h)
    (Rat.mul_le_mul_of_nonneg_right u (Rat.le_trans h u))

theorem energy_scale (L : Nat) (c : Rat) (f : Test) :
    energy L (fun i j => f i j*c) = (c*c)*energy L f := by
  unfold energy
  rw [← grid_scale]
  apply congrArg (grid L)
  funext i j
  grind

theorem cancel_bound (pc : 0 < c) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (u : (c*c)*e ≤ b*b) (v : b*a ≤ 4*c) : (a*a)*e ≤ 16 := by
  have k := square_mono (Rat.mul_nonneg pb pa) v
  have t := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg pa pa)
  exact Rat.le_of_mul_le_mul_left (by grind) (Rat.mul_pos pc pc)

theorem fixed_matrix (pl : 0 < L) (pn : 0 < n) (h : n ≤ D) (le : D ≤ N) (v : Boxed L f) :
    (↑(base L n * D) * ↑(base L n * D)) * energy L (discrepancy L D N n f) ≤ 16 := by
  have pN : 0 < N := by omega
  have pt := (tail_index pn h).1
  have e := energy_bound pl pt (Nat.le_trans (Nat.div_le_self D n) le) v n
  have t : losses L (D/n) N n f = (fun i j =>
      discrepancy L D N n f i j * (↑(denom L n) * zL L N)) :=
    funext (fun i => funext (fun j => (identity pl pn pN D f i j).symm))
  rw [t,energy_scale] at e
  apply cancel_bound (denominator pl pn pN) Rat.natCast_nonneg _ e (tail_factor pl pn h pN)
  have l := natpos pl
  have a := Rat.mul_pos (show (0:Rat) < 2 by decide) l
  exact Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos a l) (positive _ pt))

#print axioms fixed_matrix
end Egyptian.Critical
