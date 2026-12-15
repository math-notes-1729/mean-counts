import Correction
import RelativeGrid

/-! Theorem 1.2, Type II, as a relative limit with rational representatives.
There are no box-distribution assumptions in the statements below. -/
namespace Egyptian.IntegerMean
open Egyptian.Fourth Egyptian.Harmonic Egyptian.Density Egyptian.Band
set_option maxHeartbeats 1800000

variable {m q r Y : Nat}

theorem scale_coeff (pm : 0 < m) (pq : 0 < q) (hy : q ≤ Y) :
    amp m q*coeff m q r 3 Y = target m q r Y := by
  have p := posmul (posmul (by decide +kernel : (0:Rat) < 24) (natpos pm)) (natpos pq)
  unfold amp coeff target
  rw [row_eq pq hy]
  have c : (8:Rat)*(↑q*↑m) * 3 = 24*↑m*↑q := by grind
  have d := Rat.div_mul_cancel
    (a := (↑(3:Nat):Rat)*density m q r Y*Enclosures.logApprox 2 Y ^ 3)
    (Rat.ne_of_gt p)
  rw [← c] at d
  simp only [Rat.natCast_ofNat] at d ⊢
  rw [← c]
  grind

theorem scale_raw (pm : 0 < m) (hy : 1 ≤ Y) :
    amp m 1*allII m Y = target 1 1 0 Y := by
  unfold amp allII target
  rw [row_eq (by decide) hy]
  have d := Rat.div_mul_cancel
    (a := 3*density 1 1 0 Y*Enclosures.logApprox 2 Y ^ 3)
    (Rat.ne_of_gt (posmul (by decide +kernel : (0:Rat) < 24) (natpos pm)))
  simp only [Rat.natCast_ofNat]
  grind

theorem reduced_II_boxes (pm : 0 < m) (pq : 0 < q)
    (cop : Nat.gcd (Nat.gcd m q) r = 1) :
    Approx (fun X => Second.labelSum m X (hi (Band.reduced m q r) X))
      (coeff m q r 3) :=
  asymptotic pm pm pq cop (fun X _ a c =>
    PeriodII.matches_reduced (divides_factorial pm a) (divides_factorial pq c) r X)
    (fun _ hy => scale_coeff pm pq hy)

theorem raw_II_boxes (pm : 0 < m) :
    Approx (fun X => Second.labelSum m X (hi (fun _ => true) X)) (allII m) :=
  asymptotic (b := 1) (q := 1) (r := 0) pm (by decide) (by decide) (by decide)
    (fun X Y _ _ => PeriodII.matches_raw m X Y) (fun _ hy => scale_raw pm hy)

theorem cumulative_II {P : Nat → Bool} {A : Nat → Rat}
    (h : Approx (fun X => Second.labelSum m X (hi P X)) A) :
    Joint (Band.count P (Second.F m)) (fun Y => 2*A Y) := by
  apply uniform
  apply sum_limit
  have eq : inc P (Second.F m) =
      fun X => Second.labelSum m X (hi P X) := funext fun _ => Second.sum_formula _ _ _
  rwa [eq]

/-- All positive m,q, any compatible r, and the genuine ordered solution count. -/
theorem reduced_II (pm : 0 < m) (pq : 0 < q) (cop : Nat.gcd (Nat.gcd m q) r = 1) :
    Joint (Band.count (Band.reduced m q r) (Second.F m)) (fun Y => 2*coeff m q r 3 Y) :=
  cumulative_II (reduced_II_boxes pm pq cop)

/-- Without the coprimality restriction, use the generic product at every prime. -/
theorem raw_II (pm : 0 < m) :
    Joint (Band.count (fun _ => true) (Second.F m)) (fun Y => 2*allII m Y) :=
  cumulative_II (raw_II_boxes pm)

#print axioms scale_coeff
#print axioms scale_raw
#print axioms reduced_II_boxes
#print axioms raw_II_boxes
#print axioms cumulative_II
#print axioms reduced_II
#print axioms raw_II
end Egyptian.IntegerMean
