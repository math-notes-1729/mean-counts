import MobiusEuler
import MobiusTruncation
import RealSequences

/-! Completion of the low-order scalar at a primitive output. -/
namespace Egyptian.Ramanujan
open Egyptian.Critical Egyptian.ClassError Egyptian.Harmonic
open Egyptian.Enclosures
set_option maxHeartbeats 1900000
variable {L D N : Nat}

theorem zL_le (L : Nat) (pn : 0 < N) : zL L N ≤ 2 := by
  refine Rat.le_trans ?_ (ZetaSieve.zeta_bounds pn).2
  apply mass_mono
  intro j hj _
  have u := Rat.le_of_lt (positive j hj)
  unfold ZetaSieve.weight
  split
  · exact Rat.le_refl
  · exact Rat.mul_nonneg u u

theorem scalar_approx (pl : 0 < L) (pd : 0 < D) (ln : L ≤ N) (dn : D ≤ N) :
    Near (partialSum L D * zL L N) 1 (8*recp D) := by
  have pn := Nat.lt_of_lt_of_le pd dn
  have e := product_bound pl ln
  have t := truncated L pd dn
  have a := decreasing pd dn
  have b := positive_zeta pl pn
  change 1 ≤ zL L N at b
  have r := Rat.mul_le_mul_of_nonneg_right (zL_le L pn) (Rat.le_of_lt (positive D pd))
  have c := ClassError.scale (show 0 ≤ zL L N by grind) t
  unfold Near at *
  grind

theorem reciprocal (pl : 0 < L) (pd : 0 < D) (ln : L ≤ N) (dn : D ≤ N) :
    Near (partialSum L D) (1 / zL L N) (8*recp D) := by
  have e := scalar_approx pl pd ln dn
  have a : 1 ≤ zL L N := positive_zeta pl (Nat.lt_of_lt_of_le pd dn)
  have p : 0 < zL L N := by grind
  have r := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (positive D pd))
  have b := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt p)
  unfold Near at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind

theorem any_cut (pl : 0 < L) (pd : 0 < D) (pn : 0 < N) :
    Near (partialSum L D) (1 / zL L N) (8*recp D + recp N) := by
  let R := D+L+N
  have rd : D ≤ R := by omega
  have rl : L ≤ R := by omega
  have rn : N ≤ R := by omega
  have a := reciprocal pl pd rl rd
  have t := ZetaSieve.tail (FirstDensity.factors 1 L) pn rn
  change zL L N ≤ zL L R ∧ zL L R ≤ zL L N + recp N at t
  have b : 1 ≤ zL L N := positive_zeta pl pn
  have p : 0 < zL L N := by grind
  have q : 0 < zL L R := by grind
  have v := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt p)
  have w := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt q)
  have z := Rat.le_of_lt (positive N pn)
  have k := Rat.mul_le_mul_of_nonneg_right b z
  have j := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans b t.1)
    (Rat.mul_nonneg z (Rat.le_of_lt p))
  have c : 1 / zL L N * (zL L N * zL L R) = zL L R := by
    rw [← Rat.mul_assoc,v,Rat.one_mul]
  have d : 1 / zL L R * (zL L N * zL L R) = zL L N := by
    rw [Rat.mul_comm (zL L N),← Rat.mul_assoc,w,Rat.one_mul]
  have r : Near (1 / zL L R) (1 / zL L N) (recp N) := by
    constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos p q) <;>
      rw [Rat.add_mul,c,d] <;> grind
  unfold Near at *
  grind

theorem inverse_limit (pl : 0 < L) :
    CauchyQ (partialSum L) ∧ CauchyQ (fun N => 1 / zL L N) ∧
    ∀ d : Nat, ∃ B, ∀ D N : Nat, B ≤ D → B ≤ N →
      Near (↑d * partialSum L D) (↑d * (1 / zL L N)) 1 := by
  have h (d : Nat) : ∃ B, ∀ D N : Nat, B ≤ D → B ≤ N →
      Near (↑d * partialSum L D) (↑d * (1 / zL L N)) 1 := by
    let B := 9*d+1
    have p : 0 < B := Nat.succ_pos _
    refine ⟨B,fun D N bd bn => ?_⟩
    have e := ClassError.scale (Rat.natCast_nonneg (a:=d))
      (any_cut pl (Nat.lt_of_lt_of_le p bd) (Nat.lt_of_lt_of_le p bn))
    have a := PrimeCut.small p (show 9*d ≤ B from Nat.le_succ _) (decreasing p bd)
    have b := PrimeCut.small p (show 9*d ≤ B from Nat.le_succ _) (decreasing p bn)
    rw [Rat.natCast_mul] at a b
    unfold Near at *
    grind
  have t := both_cauchy (a:=partialSum L) (b:=fun N => 1 / zL L N) h
  exact ⟨t.1,t.2,h⟩

#print axioms scalar_approx
#print axioms any_cut
#print axioms inverse_limit
end Egyptian.Ramanujan
