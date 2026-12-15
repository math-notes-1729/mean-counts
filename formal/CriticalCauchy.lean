import CriticalLimit
import EulerTail

/-! The two sides represent the same real number, in the convention
of rational Cauchy representatives used by the paper. -/
namespace Egyptian.Critical
open Egyptian.Enclosures Egyptian.ClassError
set_option maxHeartbeats 1500000
variable {L : Nat}

theorem zeta_cauchy (L : Nat) : CauchyQ (zL L) := by
  intro d
  refine ⟨d+1,fun m n hm hn => PrimeCut.small (Nat.succ_pos d) (Nat.le_succ _) ?_⟩
  have u := (factors_cauchy L (Nat.succ_pos d) hm hn).1
  grind

theorem primitive_identity (pl : 0 < L) (f : Test) :
    CauchyQ (zL L) ∧ CauchyQ (fun T => primitiveSum L T f) ∧
    CauchyQ (fun N => zL L N * grid L f) ∧
    ∀ d : Nat, ∃ B, ∀ T N : Nat, B ≤ T → B ≤ N →
      Near (↑d * primitiveSum L T f) (↑d * (zL L N * grid L f)) 1 := by
  have h := completion pl f
  have a := both_cauchy (a:=fun T => primitiveSum L T f) (b:=fun N => zL L N * grid L f) h
  exact ⟨zeta_cauchy L,a.1,a.2,h⟩

#print axioms zeta_cauchy
#print axioms primitive_identity
end Egyptian.Critical
