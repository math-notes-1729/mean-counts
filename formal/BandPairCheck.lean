import BandPairBands

/-! Small checks on actual divisor lists, including two invalid weakenings. -/
namespace Egyptian.BandPairCheck
open Egyptian.BandPair Egyptian.BalancedPacket Egyptian.BlockDivisors
set_option autoImplicit false

private def pick (_ D x : Nat) : Bool :=
  if D = 62 then decide (7 ≤ x ∧ x ≤ 9)
  else if D = 14 then decide (3 ≤ x ∧ x ≤ 5)
  else true

private def bs : List Band := [(2,3),(6,7),(42,43)]

theorem sample :
    selected pick 1 62 = [7,9] ∧ tau 63 = 6 ∧
    bucket (selected pick 1 62) 3 7 0 = [7] ∧
    bucket (selected pick 1 62) 3 7 1 = [1] ∧ count 63 bs = 2 ∧
    count 45 [(2,5)] = 1 ∧ count 1 bs = 0 := by
  decide +kernel

/-- N = 3^2 * 7, two occupied bands, one empty band, a final singleton. -/
theorem from_sample :
    3^2 * (selected pick 1 62).length ≤ 2^2 * tau 63 := by
  have win : narrow 1 (selected pick 1 62) := by
    rw [sample.1]
    simp [narrow]
  have gap : Sparse (2^1) bs := by
    simp [Sparse,bs]
  have h := actual_bands win gap
  change 3^count 63 bs * (selected pick 1 62).length ≤ 2^count 63 bs * tau 63 at h
  rw [sample.2.2.2.2.1] at h
  exact h

/-- Allowing the first prime to equal the width loses the estimate. -/
theorem equal_width :
    narrow 1 (selected pick 1 1) ∧ Occupied 2 [2] ∧
    3^1 * (selected pick 1 1).length > 2^1 * tau 2 := by
  have h : selected pick 1 1 = [1,2] := by decide +kernel
  rw [h]
  refine ⟨by simp [narrow],?_,by decide +kernel⟩
  intro p hp
  simp at hp
  subst p
  decide +kernel

/-- Both primes exceed 2 separately, but the second fails 2*3 < 5. -/
theorem no_product :
    narrow 1 (selected pick 1 14) ∧ Occupied 15 [3,5] ∧
    (∀ p ∈ [3,5], 2 < p) ∧
    3^2 * (selected pick 1 14).length > 2^2 * tau 15 := by
  have h : selected pick 1 14 = [3,5] := by decide +kernel
  rw [h]
  refine ⟨by simp [narrow],?_,by simp,by decide +kernel⟩
  intro p hp
  simp at hp
  rcases hp with rfl|rfl <;> decide +kernel

#print axioms sample
#print axioms from_sample
#print axioms equal_width
#print axioms no_product
end Egyptian.BandPairCheck
