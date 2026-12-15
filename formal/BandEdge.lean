import BandRough

/-! Boundary examples for BandStep. Only the shipped definitions are needed. -/
namespace Egyptian.BandBoundary
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BandPair Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The cap holds in this band. The shorter harmonic range still fails. -/
theorem enlargement_needed :
    S (smooth 4 1) inv * 2 ≤ S (pos 4) inv ∧
    S (pos 1) (factor [(1,4)]) > (5/6:Rat) * S (pos 1) inv ∧
    S (pos 1) (factor [(1,4)]) ≤ (5/6:Rat) * S (pos (1*4)) inv := by
  decide +kernel

/-- A sparse list can contain an empty band. Sparsity alone gives no saving. -/
theorem sparsity_alone_fails :
    Sparse 1 [(1,1)] ∧ S (smooth 1 1) inv * 2 > S (pos 1) inv ∧
    S (pos 1) (factor [(1,1)]) > (5/6:Rat) * S (pos (1*1)) inv := by
  refine ⟨by simp [Sparse], ?_⟩
  decide +kernel

/-- The old multiplier may enter a later band when the bands overlap. -/
theorem disjointness_matters :
    2 ∈ rough 2 1 ∧ BandPair.count (1*2) [(1,3)] ≠ BandPair.count 1 [(1,3)] := by
  decide +kernel

#print axioms enlargement_needed
#print axioms sparsity_alone_fails
#print axioms disjointness_matters
end Egyptian.BandBoundary
