import FirstMass
import TypeIIMean

/-! A reduction for the remaining integer estimate. The two fields of LocalInput
are analytic obligations. Neither of them is asserted unconditionally. -/
namespace Egyptian.FirstWalls
open Egyptian.Fourth Egyptian.FirstGrid Egyptian.IntegerMean Egyptian.Dyadic
open Egyptian.Harmonic Egyptian.Density
set_option maxHeartbeats 2200000

def rowValue (m q r X : Nat) := value m X (Band.reduced m q r)

structure LocalInput (m q r : Nat) : Prop where
  crude : ∃ C A : Nat, ∀ X : Nat, A ≤ X → ∀ z ∈ grid (outer X),
    q*(m*rowValue m q r X z) ≤ C*X
  onCompact : ∀ s : Nat, 2 ≤ s → ∃ B, ∀ Y : Nat, B ≤ Y → ∃ A,
    ∀ X : Nat, A ≤ X → ∀ z ∈ grid (outer X), walls X s z = false →
      Err ↑s (↑q*(↑m*↑(rowValue m q r X z))) (↑X*target m q r Y) ↑X

variable {m q r X Y : Nat}

theorem scale (pm : 0 < m) (pq : 0 < q) (hy : q ≤ Y) :
    (12:Rat)*(↑q*↑m)*coeff m q r 10 Y = 5*target m q r Y := by
  have p := posmul (posmul (by decide +kernel : (0:Rat) < 24) (natpos pm)) (natpos pq)
  unfold coeff target
  rw [row_eq pq hy]
  have d := Rat.div_mul_cancel
    (a := (↑(10:Nat):Rat)*density m q r Y*Enclosures.logApprox 2 Y ^ 3)
    (Rat.ne_of_gt p)
  simp only [Rat.natCast_ofNat] at d ⊢
  grind

theorem first_boxes (pm : 0 < m) (pq : 0 < q)
    (cop : Nat.gcd (Nat.gcd m q) r = 1) (h : LocalInput m q r) :
    Approx (fun X => Boxes.labelSum m X (Band.hi (Band.reduced m q r) X))
      (coeff m q r 10) := by
  intro j
  obtain ⟨C,A,c⟩ := h.crude
  obtain ⟨d,pd,n,fl⟩ := target_floor pm pq cop
  obtain ⟨s,ps,u⟩ := choose_scale (↑j*cost C) (5*d) (posmul (by decide +kernel) pd)
  obtain ⟨B,b⟩ := h.onCompact s ps
  refine ⟨B+n+q+2*s,fun Y hy => ?_⟩
  have t := fl Y (by omega)
  have pa := posmul (by decide +kernel : (0:Rat) < 12) (posmul (natpos pq) (natpos pm))
  have e := scale (r := r) (Y := Y) pm pq (by omega)
  have le := Rat.mul_le_mul_of_nonneg_left t (by decide +kernel : (0:Rat) ≤ 5)
  constructor
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pa)
    rw [Rat.mul_zero,e]
    grind
  obtain ⟨M,z⟩ := b Y (by omega)
  refine ⟨M+A+2^(s+12),fun X hx => ?_⟩
  have zp := Nat.pow_pos (n := s+12) (by decide : 0 < 2)
  have px : 2^(s+12) ≤ X := by omega
  have i := (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le zp px))).mpr px
  have p : 12 ≤ L X := by unfold L;omega
  have v : s ≤ L X := by unfold L;omega
  obtain ⟨pt,ut⟩ := target_bounds (Y := Y) cop ps (by omega)
  have r0 := sum_first p v pt ut (c X (by omega)) (z X (by omega))
  have goal := Rat.le_trans u (Rat.mul_le_mul_of_nonneg_left le (Rat.natCast_nonneg (a := s)))
  apply relative (by omega : 0 < s) Rat.natCast_nonneg pa e goal
  simp only [Rat.mul_assoc] at r0 ⊢
  exact r0

theorem raw_same (m X : Nat) :
    Boxes.labelSum m X (Band.hi (fun _ => true) X) =
    Boxes.labelSum m X (Band.hi (Band.reduced m 1 0) X) := by
  have e (k : Boxes.Key) : (decide (Boxes.valid m k ∧ Boxes.num k ≤ X) &&
      Band.hi (fun _ => true) X (Boxes.num k)) =
      (decide (Boxes.valid m k ∧ Boxes.num k ≤ X) &&
      Band.hi (Band.reduced m 1 0) X (Boxes.num k)) := by
    by_cases h : Boxes.valid m k
    · have g := ((labels_iff _ _ _).mpr ⟨_,_,h.2⟩).1
      have z := (Egyptian.reduced (realize_valid _ _ _ g)).symm
      have b : Band.reduced m 1 0 (Boxes.num k) = true :=
        decide_eq_true ⟨by rw [Nat.mod_one,Nat.mod_one],z⟩
      simp [Band.hi,b]
    simp [h]
  unfold Boxes.labelSum Boxes.keys
  rw [funext e]

theorem boxes (pm : 0 < m) (pq : 0 < q)
    (cop : Nat.gcd (Nat.gcd m q) r = 1) (h : LocalInput m q r) :
    BoxInput m q r := ⟨first_boxes pm pq cop h,reduced_II_boxes pm pq cop⟩

theorem raw (pm : 0 < m) (h : LocalInput m 1 0) : RawInput m := by
  refine ⟨?_,raw_II_boxes pm⟩
  simp only [raw_same]
  exact first_boxes pm (by decide) (by simp) h

theorem reduced_ratio (pm : 0 < m) (pq : 0 < q)
    (cop : Nat.gcd (Nat.gcd m q) r = 1) (h : LocalInput m q r) :
    Volumes.Tends (Band.count (Band.reduced m q r) (Boxes.F m))
      (Band.count (Band.reduced m q r) (Second.F m)) 10 3 :=
  reduced_from_box (boxes pm pq cop h)

theorem unrestricted_ratio (pm : 0 < m) (h : LocalInput m 1 0) :
    Volumes.Tends (Band.count (fun _ => true) (Boxes.F m))
      (Band.count (fun _ => true) (Second.F m)) (10*corr m 1 m) (3*corr m 2 m) :=
  IntegerMean.unrestricted pm (raw pm h)

#print axioms scale
#print axioms first_boxes
#print axioms raw_same
#print axioms boxes
#print axioms raw
#print axioms reduced_ratio
#print axioms unrestricted_ratio
end Egyptian.FirstWalls
