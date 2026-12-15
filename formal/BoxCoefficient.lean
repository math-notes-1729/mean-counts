import LocalProduct

/-! The normalization by the number of all classes. -/
namespace Egyptian.BoxCoefficient
open MeanDensity MeanDensity.Composite Egyptian.Harmonic
set_option maxHeartbeats 1700000
variable {k c b : Nat}

theorem cube (z : Factors k) : boxWeight z ≤ k^3 := by
  induction z with
  | one => decide
  | power p N w =>
    rw [boxWeight,show N^3=N*N^2 by grind]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | join _ _ _ a d =>
    rw [boxWeight,Nat.mul_pow]
    exact Nat.mul_le_mul a d

theorem cancel (pk : 0 < k) {x : Rat} :
    recp k*(recp k*(recp k*((↑(k^3):Rat)*x))) = x := by
  have h := inverse k pk
  rw [show k^3=k*k*k by grind,Rat.natCast_mul,Rat.natCast_mul]
  grind

theorem product (z : Factors k) (cut : k ≤ b) :
    (↑(boxWeight z):Rat)*PrimeCut.value k b = PrimeCut.product 1 b := by
  have h := LocalProduct.cardinal z cut 1 (by simp)
  rw [Nat.one_mul] at h
  rw [← cancel z.pos (x:=PrimeCut.product 1 b),← h]
  unfold PrimeCut.value
  grind

variable [NeZero k]

theorem size (hc : Full (Box k) c) : 0 < c ∧ c ≤ k^3 := by
  obtain ⟨z⟩ := factorable k (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [Count.unique hc (boxProduct z)]
  exact ⟨boxPositive z,cube z⟩

theorem normalize (hc : Full (Box k) c) (cut : k ≤ b) :
    PrimeCut.value k b = recp c * PrimeCut.product 1 b := by
  obtain ⟨z⟩ := factorable k (Nat.pos_of_ne_zero (NeZero.ne k))
  rw [Count.unique hc (boxProduct z),← product z cut,← Rat.mul_assoc,
    inverse _ (boxPositive z),Rat.one_mul]

theorem support (hc : Full (Box k) c) {s : List (Box k)} (nd : s.Nodup) :
    s.length ≤ c ∧ c ≤ k^3 := by
  have t := (size hc).2
  obtain ⟨l,_,e,rfl⟩ := hc
  exact ⟨nd.length_le_of_subset (fun x _ => (e x).mpr trivial),t⟩

#print axioms cube
#print axioms product
#print axioms size
#print axioms normalize
#print axioms support
end Egyptian.BoxCoefficient
