import CriticalResidues
import CriticalScale

/-! Two independent cutoffs for the primitive completion identity.
No positivity, periodicity or a priori size condition on f. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.ClassError Egyptian.Enclosures
set_option maxHeartbeats 1800000
variable {L T N B M : Nat} {f : Test}

theorem diagonal_estimate (pl : 0 < L) (pt : 0 < T)
    (w : ∀ i j, -(↑M:Rat) ≤ reduce L f i j ∧ reduce L f i j ≤ ↑M) :
    Near (primitiveSum L T f) (zL L T * grid L f) (2*↑M*↑L*↑L*recp T) := by
  have a : Good L (fun i j => ↑M + reduce L f i j) :=
    ⟨fun i j => by have := w i j; grind,
      fun i j => by simp [reduce],fun i j => by simp [reduce]⟩
  have b : Good L (fun i j => ↑M - reduce L f i j) :=
    ⟨fun i j => by have := w i j; grind,
      fun i j => by simp [reduce],fun i j => by simp [reduce]⟩
  have e := trap (g:=fun _ _ => ↑M) pl pt (Nat.le_refl T) a b
  rw [const_gap] at e
  have h := Rat.mul_le_mul_of_nonneg_left (deficit pl pt (Nat.le_refl T)).2
    (Rat.natCast_nonneg (a:=M))
  rw [modular pl]
  unfold gap main at e
  rw [grid_reduce] at e
  unfold gap main at h
  unfold Near zL
  grind

theorem factors_cauchy (L : Nat) (pb : 0 < B) (bt : B ≤ T) (bn : B ≤ N) :
    Near (zL L T) (zL L N) (recp B) := by
  have e := ZetaSieve.tail (FirstDensity.factors 1 L) pb bt
  have g := ZetaSieve.tail (FirstDensity.factors 1 L) pb bn
  unfold Near zL
  grind

theorem uniform (pl : 0 < L) (pb : 0 < B) (bt : B ≤ T) (bn : B ≤ N)
    (w : ∀ i j, -(↑M:Rat) ≤ reduce L f i j ∧ reduce L f i j ≤ ↑M) :
    Near (primitiveSum L T f) (zL L N * grid L f)
      ((2*↑M*↑L*↑L + magnitude (grid L f))*recp B) := by
  have a := diagonal_estimate pl (Nat.lt_of_lt_of_le pb bt) w
  have t := scale_signed (factors_cauchy L pb bt bn) (grid L f)
  have g := Rat.mul_le_mul_of_nonneg_left (decreasing pb bt)
    (Rat.natCast_nonneg (a:=2*M*L*L))
  simp only [Rat.natCast_mul] at g
  unfold Near at *
  grind

theorem completion (pl : 0 < L) (f : Test) :
    ∀ d : Nat, ∃ B, ∀ T N : Nat, B ≤ T → B ≤ N →
      Near (↑d * primitiveSum L T f) (↑d * (zL L N * grid L f)) 1 := by
  intro d
  obtain ⟨M,w⟩ := bound_exists pl f
  let e : Rat := ↑d*(2*↑M*↑L*↑L + magnitude (grid L f))
  let B := e.ceil.toNat + 1
  have pb : 0 < B := Nat.succ_pos _
  have u := Rat.intCast_le_intCast.mpr (show e.ceil ≤ (↑B : Int) by unfold B;omega)
  rw [Rat.intCast_natCast] at u
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans Rat.le_ceil u)
    (Rat.le_of_lt (positive _ pb))
  have a := inverse _ pb
  refine ⟨B,fun T N bt bn => ?_⟩
  have g := ClassError.scale (Rat.natCast_nonneg (a:=d)) (uniform pl pb bt bn w)
  unfold e at r
  unfold Near at *
  grind

#print axioms diagonal_estimate
#print axioms uniform
#print axioms completion
end Egyptian.Critical
