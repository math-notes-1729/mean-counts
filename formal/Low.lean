import LowFlat
import LowRadius

/-! Entry point and small examples. The first four sums use the
definition of the transform directly, without invoking its formula. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.MatrixCentre
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private def roots12 (n : Nat) : Rat := if n = 1 then 1 else -1

private theorem characters12 : ValidThrough (powers 1 roots12) 2 := by
  apply valid_powers
  intro n pn hn
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl
  · exact ⟨by decide +kernel,fun a p q => by omega⟩
  · refine ⟨by decide +kernel,fun a p q => ?_⟩
    have : a = 1 := by omega
    subst a
    decide +kernel

private def sign (k : Fin 2) : Rat := (-1)^k.val

-- Order two and primitive output in an unrestricted class.
example : orderSum (l:=1) (n:=2) sign ⟨0,0,0⟩ ⟨0,0⟩ ⟨1,0⟩ = -1/4 := by decide +kernel

-- At order one, all four translates above the unique base residue matter.
example : orderSum (l:=2) (n:=1) sign ⟨1,0,0⟩ ⟨1,0⟩ ⟨1,0⟩ = 1/8 := by decide +kernel
example : orderSum (l:=2) (n:=1) sign ⟨1,0,0⟩ ⟨0,1⟩ ⟨1,0⟩ = 0 := by decide +kernel

-- The two orders combined, with a negative coordinate in the output.
example : lowSum (l:=1) (powers 1 roots12) 2 ⟨0,0,0⟩ ⟨0,0⟩ ⟨-1,0⟩ = 3/4 := by decide +kernel

example : lowSum (l:=1) (powers 1 roots12) 2 ⟨0,0,0⟩ ⟨0,0⟩ ⟨-1,0⟩ =
    evalQ Rat (truncated 2 (⟨0,0,0⟩ : Mat 1) ⟨0,0⟩ ⟨-1,0⟩) :=
  low_formula characters12 (by unfold Prim;decide) _ _

-- Mixed signs, common factors, a nonunit pair and an axis case.
example : quotient 2 (freq 3 (⟨1,0,0⟩ : Mat 2) ⟨1,0⟩ ⟨-1,2⟩) = (2,2) := by decide
example : new 6 (⟨1,0⟩ : Col 4) = [] := by decide
example : (support 6 ⟨2,3⟩).length = 144 := by
  rw [support_exact 6 (by unfold Prim;decide : Prim ⟨2,3⟩)]
  decide +kernel
example : (support 1 ⟨0,-1⟩).length = 1 := by decide
example : ¬ Prim ⟨0,0⟩ := by unfold Prim;decide

-- The primitive-output condition is essential. The same order-two
-- character now produces 3/4, not the primitive value -1/4.
example : orderSum (l:=1) (n:=2) sign ⟨0,0,0⟩ ⟨0,0⟩ ⟨0,0⟩ = 3/4 := by decide +kernel
example : cutoff (radius 2 4 4) = 0 := by decide +kernel
example : cutoff (radius 2 7 2) = 1 := by decide +kernel
example : cutoff (radius 2 8 2) = 2 := by decide +kernel
example : lowSum (l:=1) (powers 1 roots12) 0 ⟨0,0,0⟩ ⟨0,0⟩ ⟨-1,0⟩ = 0 := by decide +kernel

#print axioms characters12
#print axioms order_formula
#print axioms flat_eq
#print axioms main_formula
#print axioms support_le
#print axioms full_limit
#print axioms scaled_cost
#print axioms terminal
#print axioms at_radius
end Egyptian.Low
