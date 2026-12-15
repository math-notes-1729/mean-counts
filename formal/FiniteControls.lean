import FiniteGap
import FiniteSample
import FiniteFibre

/-! Counterexamples to altered versions of the finite sampling argument. -/
namespace Egyptian.FiniteControls
open Egyptian.FiniteGap Egyptian.FiniteSample Egyptian.FiniteFibre

/-- At B=9, K=1, l=3 the bottom order equals D=3. The raw order
would include a centre lying on the excluded rational grid. -/
theorem raw_order :
    Centre 3 9 ⟨9,0,9⟩ (1,0) (3,0) ∧
    Order 1 9 9 (1,0) ∧ Order 3 9 3 (1,0) ∧
    size 1 (sub (times (3*3) (1,0)) (times 9 (1,0))) = 0 := by
  refine ⟨by rfl,⟨by decide,⟨(1,0),by rfl⟩,?_⟩,⟨by decide,⟨(1,0),by rfl⟩,?_⟩,by rfl⟩
  · rintro h hp ⟨u,hu⟩
    have a := congrArg Prod.fst hu
    simp only [times,Int.natCast_mul,Int.mul_one,Int.natCast_one,Int.one_mul] at a
    omega
  · rintro h hp ⟨u,hu⟩
    have a := congrArg Prod.fst hu
    simp only [times,Int.natCast_mul,Int.mul_one] at a
    omega

/-- Radius r=1 is small enough for uniqueness at an anchor. Two
centres can still be within 2*r of a sample under this condition alone. -/
theorem doubled_radius :
    let M : Mat := ⟨4,3,4⟩
    Bounds 1 4 M ∧ 4*4*1 < (28 : Nat) ∧
    Centre 2 28 M (2,2) (1,1) ∧ Centre 2 28 M (-2,-2) (-1,-1) ∧
    Same 2 (1,1) (-1,-1) ∧
    Near 1 28 2 (2,2) (0,0) ∧ Near 1 28 2 (-2,-2) (0,0) ∧
    ¬ Same 28 (2,2) (-2,-2) := by
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide⟩,
    by decide,by rfl,by rfl,⟨(1,1),by rfl⟩,
    ⟨(2,2),⟨(0,0),by rfl⟩,by decide⟩,
    ⟨(-2,-2),⟨(0,0),by rfl⟩,by decide⟩,?_⟩
  rintro ⟨u,hu⟩
  have a := congrArg Prod.fst hu
  simp only [sub,times] at a
  omega

/-- A grid of order 128 misses the indicated numerator interval on
the 1/1024 grid. A sample factor is lost if the mesh is ignored. -/
theorem coarse_grid :
    Centre 4 1024 ⟨1,0,256⟩ (0,1) (0,1) ∧
    period 1 0 8 128 = [] ∧ period 0 0 8 128 = [0] ∧
    period 4 3 8 128 = [] := by
  exact ⟨by rfl,by decide,by decide,by decide⟩

/-- The signed numerator -2 occurs twice. One preimage needs j=-1.
Clipping the second numerator to a single period removes it. -/
theorem translated_fibre :
    Diff 2 2 3 (-2) ⟨0,-1⟩ ∧ Diff 2 2 3 (-2) ⟨2,2⟩ ∧
    ∀ z, Diff 2 2 3 (-2) z → 0 ≤ z.b → z.a = 2 ∧ z.b = 2 := by
  refine ⟨?_,?_,?_⟩
  · unfold Diff
    decide
  · unfold Diff
    decide
  · intro z e h
    change 0 ≤ z.a ∧ z.a < 4 ∧ 4*z.b-6*z.a = 2*(-2) at e
    omega

#print axioms raw_order
#print axioms doubled_radius
#print axioms coarse_grid
#print axioms translated_fibre

end Egyptian.FiniteControls
