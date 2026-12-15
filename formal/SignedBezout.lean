import Std

/-! One signed Bezout identity for the two integer parametrizations. -/
namespace Egyptian.SignedBezout

private theorem natBez (x y : Nat) :
    ∃ u v : Int, (x:Int)*u + (y:Int)*v = (Nat.gcd x y : Int) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases h : x = 0
    · subst x
      exact ⟨0, 1, by simp⟩
    · obtain ⟨u,v,hv⟩ := ih (y%x) (Nat.mod_lt y (by omega)) x
      have hd := congrArg (fun k : Nat => (k:Int)) (Nat.mod_add_div y x)
      simp only [Int.natCast_add, Int.natCast_mul] at hd
      rw [Nat.gcd_rec x y]
      exact ⟨v-(y/x:Nat)*u, u, by grind⟩

private theorem absCoeff (a : Int) : ∃ s : Int, (a.natAbs : Int) = a*s := by
  by_cases h : 0 ≤ a
  · exact ⟨1, by rw [Int.natAbs_of_nonneg h, Int.mul_one]⟩
  · exact ⟨-1, by omega⟩

theorem bezout (a b : Int) :
    ∃ s t : Int, a*s+b*t=(Int.gcd a b : Int) := by
  obtain ⟨u,v,h⟩ := natBez a.natAbs b.natAbs
  obtain ⟨s,hs⟩ := absCoeff a
  obtain ⟨t,ht⟩ := absCoeff b
  rw [hs,ht] at h
  exact ⟨s*u,t*v,by unfold Int.gcd; grind⟩

#print axioms bezout
end Egyptian.SignedBezout
