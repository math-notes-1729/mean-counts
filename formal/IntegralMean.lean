import CubicScale
import TypeIIMean

/-! The paper's normalization X (log X)^3. The three indices tend to
infinity independently: sample cutoff, Euler cutoff and integral mesh. -/
namespace Egyptian.IntegralLog
open Egyptian.Enclosures Egyptian.Harmonic Egyptian.Dyadic Egyptian.Fourth
open Egyptian.IntegerMean Egyptian.Density
set_option maxHeartbeats 2000000

def coefficient (m b q r Y : Nat) := density b q r Y / (4 * ↑m * ↑q)

def Mean (f : Nat → Nat) (m b q r : Nat) :=
  ∀ k : Nat, ∃ B, ∀ X Y j : Nat, B ≤ X → B ≤ Y → B ≤ j →
    let z := coefficient m b q r Y * ↑X * (left X j)^3
    0 < z ∧ closeTo k ↑(f X) z

variable {m b q r X Y : Nat}

theorem coefficient_eq {A : Rat} (pm : 0 < m) (pq : 0 < q)
    (h : amp m q*A = target b q r Y) :
    2*A*↑(IntegerMean.W X) =
      (coefficient m b q r Y * ↑X) * ((↑(L X):Rat)*logApprox 2 Y)^3 := by
  have p := posmul (posmul (by decide +kernel : (0:Rat) < 4) (natpos pm)) (natpos pq)
  have e : coefficient m b q r Y * (4*↑m*↑q) = density b q r Y :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  unfold amp target at h
  rw [← e] at h
  have c : 2*A = coefficient m b q r Y*(logApprox 2 Y)^3 := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ p <;> grind
  rw [c]
  simp only [IntegerMean.W,Rat.natCast_mul]
  grind

theorem close_pos {a z : Rat} {k : Nat} (p : 0 < a) (hk : 2 ≤ k)
    (h : closeTo k a z) : 0 < z := by
  have v := Rat.natCast_le_natCast.mpr hk
  rw [Rat.natCast_ofNat] at v
  by_cases u : 0 < z
  · exact u
  have b := Rat.mul_le_mul_of_nonneg_right v (show 0 ≤ a-z by grind)
  unfold closeTo at h
  grind

theorem transfer {A : Nat → Rat} {f : Nat → Nat}
    (pm : 0 < m) (pq : 0 < q) (cop : Nat.gcd (Nat.gcd b q) r = 1)
    (eq : ∀ Y, q ≤ Y → amp m q*A Y = target b q r Y)
    (h : Joint f (fun Y => 2*A Y)) : Mean f m b q r := by
  intro k
  let u := k+2
  obtain ⟨s,es⟩ : ∃ s : Nat, s = 216*(4*u+4) := ⟨_,rfl⟩
  obtain ⟨B,old⟩ := h (4*u+4)
  refine ⟨B+q+2*s+2^(2*s),fun X Y j hx hy hj => ?_⟩
  have zp : 0 ≤ (2:Nat)^(2*s) := Nat.zero_le _
  obtain ⟨pa,ea⟩ := old X Y (by omega) (by omega)
  have ny : 2*s ≤ Y := by omega
  have ps : 2 ≤ s := by omega
  have px : 2^(2*s) ≤ X := by omega
  have ex := actual_cube (j := j) ps (by omega) ny px
  have bd : 0 < density b q r Y ∧ density b q r Y ≤ 1 := bounded _ (regular cop) Y
  have pc : 0 < coefficient m b q r Y := by
    rw [coefficient,Rat.div_def]
    exact posmul bd.1 (Rat.inv_pos.mpr (posmul
      (posmul (by decide +kernel) (natpos pm)) (natpos pq)))
  have xp := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) px
  have rr := ex.scale (Rat.le_of_lt (posmul pc (natpos xp)))
  rw [show coefficient m b q r Y*↑X*(216*((↑(L X):Rat)*logApprox 2 Y)^3) =
      216*(coefficient m b q r Y*↑X*((↑(L X):Rat)*logApprox 2 Y)^3) by grind,
      ← coefficient_eq pm pq (eq Y (by omega))] at rr
  have pw : 0 < IntegerMean.W X := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos xp (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
  have p := posmul pa (natpos pw)
  rw [es] at rr
  have c := change_base (Rat.le_of_lt p) ea rr
  have y : 0 < (↑(f X):Rat) := by
    have g := Rat.natCast_le_natCast.mpr (by omega : 2 ≤ 4*u+4)
    rw [Rat.natCast_ofNat] at g
    by_cases y : 0 < (↑(f X):Rat)
    · exact y
    have l := Rat.mul_le_mul_of_nonneg_right g (show 0 ≤ 2*A Y*↑(IntegerMean.W X)-↑(f X) by grind)
    unfold closeTo at ea
    grind
  have z := close_pos y (show 2 ≤ u by unfold u;omega) c
  refine ⟨z,?_⟩
  unfold u closeTo at c
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at c
  unfold closeTo
  by_cases g : (↑(f X):Rat) ≤ coefficient m b q r Y * ↑X * (left X j)^3
  · have v := Rat.mul_le_mul_of_nonneg_left g (Rat.natCast_nonneg (a := k))
    grind
  have v := Rat.mul_le_mul_of_nonneg_left
    (show coefficient m b q r Y * ↑X * (left X j)^3 ≤ (↑(f X):Rat) by grind)
    (Rat.natCast_nonneg (a := k))
  grind

/-- Theorem 1.2 for Type II with v=1/8. All three cutoffs are independent. -/
theorem reduced (pm : 0 < m) (pq : 0 < q) (cop : Nat.gcd (Nat.gcd m q) r = 1) :
    Mean (Band.count (Band.reduced m q r) (Second.F m)) m m q r :=
  transfer pm pq cop (fun _ hy => scale_coeff pm pq hy) (reduced_II pm pq cop)

/-- In the unrestricted count m still occurs in the denominator.
The local product uses b=1, so primes dividing m are generic. -/
theorem unrestricted (pm : 0 < m) :
    Mean (Band.count (fun _ => true) (Second.F m)) m 1 1 0 :=
  transfer pm (by decide) (by decide) (fun _ hy => scale_raw pm hy) (raw_II pm)

/-- The product in either formula represents a strictly positive limit. -/
theorem product_limit (pb : 0 < b) (pq : 0 < q) (cop : Nat.gcd (Nat.gcd b q) r = 1) :
    CauchyQ (density b q r) ∧ StrictBelow (fun _ => 0) (density b q r) :=
  euler_limit pb pq cop

#print axioms reduced
#print axioms unrestricted
#print axioms product_limit
#print axioms coefficient_eq
#print axioms transfer
end Egyptian.IntegralLog
