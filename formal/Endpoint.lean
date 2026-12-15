import Enclosures

/-! Uniform strict slack, established with rational arithmetic for all
sufficiently long partial sums. No assertion about the prime counts
or the equality of real integrals with the logarithmic expressions. -/
namespace Egyptian.Enclosures
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem zeta_floor (n : Nat) (hn : 2048 ≤ n) :
    12020567/10000000 ≤ cubic n := by
  have inc : ∀ k, floors 2048 ≤ floors (2048+k) := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.add_succ, floors.eq_2 (2048+k)]
      exact Nat.le_trans ih (Nat.le_add_right (floors (2048+k)) _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  have le := Rat.natCast_le_natCast.mpr (Nat.le_trans floor_cut (inc d))
  have e := Rat.le_trans le (floors_lower _)
  apply Rat.le_of_mul_le_mul_left _ (show (0 : Rat) < (↑scale : Rat) by decide +kernel)
  exact Rat.le_trans (by decide +kernel) e

def H (z : Rat) (k : Nat) := horner z 0 0 (k+128)

private theorem upper (z b : Rat) (k : Nat) (hz : 0 ≤ z) (hu : z ≤ 9/10)
    (ub : horner z 10 0 128 ≤ b) : H z k ≤ b :=
  Rat.le_trans (nest z hz hu 0 128 k).2 ub

private theorem lower (z b : Rat) (k : Nat) (hz : 0 ≤ z) (hu : z ≤ 9/10)
    (lb : b ≤ horner z 0 0 128) : b ≤ H z k :=
  Rat.le_trans lb (nest z hz hu 0 128 k).1

def areaI (l₂ l₃ l₅ l₇ l₁₃ l₁₇ l₁₉ : Rat) :=
  713/192 + (4211/108)*l₂ - (13/4)*l₃ + (10/9)*l₅ + (70/9)*l₇ -
    (208/27)*l₁₃ - (221/36)*l₁₇ - (133/108)*l₁₉

def areaII (l₂ l₃ l₅ : Rat) := 341/192 + (9/4)*l₂ - (9/2)*l₃ + (5/4)*l₅

def areas (b c d e f g h : Rat) := areaI b c d e f g h + areaII b c d

theorem combine (b c d e f g h : Rat) :
    areas b c d e f g h =
      527/96 + (2227/54)*b - (31/4)*c + (85/36)*d + (70/9)*e -
      (208/27)*f - (221/36)*g - (133/108)*h := by
  unfold areas areaI areaII
  grind

theorem uniform_area (i j k l m n t : Nat) :
    areas (H (1/3) i) (H (1/2) j) (H (2/3) k) (H (3/4) l) (H (6/7) m)
      (H (8/9) n) (H (9/10) t) ≤ 13383885091609/3600000000000 := by
  have a := upper (1/3) (69314718056/100000000000) i (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := lower (1/2) (109861228866/100000000000) j (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := upper (2/3) (160943791244/100000000000) k (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := upper (3/4) (194591014906/100000000000) l (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := lower (6/7) (256494935746/100000000000) m (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f := lower (8/9) (283321334405/100000000000) n (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g := lower (9/10) (294443897916/100000000000) t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [combine]
  grind

/-- The weak bound survives passage to a limit. The gap to the paper's
decimal is 1/10^7, on top of the rounding loss already accounted for. -/
theorem uniform_endpoint (i j k l m n t u : Nat) (hu : 2048 ≤ u) :
    9 * areas (H (1/3) i) (H (1/2) j) (H (2/3) k) (H (3/4) l) (H (6/7) m)
      (H (8/9) n) (H (9/10) t) ≤ (39764839/10000000) * (7*cubic u) ∧
    (39764839/10000000 : Rat) < 3976484/1000000 := by
  refine ⟨?_,by decide +kernel⟩
  have x := uniform_area i j k l m n t
  have y := zeta_floor u hu
  grind

#print axioms zeta_floor
#print axioms combine
#print axioms uniform_area
#print axioms uniform_endpoint
end Egyptian.Enclosures
