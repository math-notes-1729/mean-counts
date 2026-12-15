import MatrixEnergy
import MatrixOrder
import MatrixRoot

/-! Entry point. Small kernel checks cover shared factors, degenerate
rings, signed representatives, and both kinds of cancellation. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

-- A primitive column with neither coordinate a unit modulo 6.
private theorem mixed : Orbit.Primitive (⟨2,3⟩ : Col 6) :=
  Orbit.primitive_of_gcd _ (by decide)

example : (classes 2 (⟨2,3⟩ : Col 6)).length = 2 := by decide
example : (old (⟨0,0,0⟩ : Mat 2) (⟨2,3⟩ : Col 6)).length = 24 := by
  rw [old_length mixed]; decide
example : (old (⟨0,0,1⟩ : Mat 2) (⟨2,3⟩ : Col 6)).length = 0 := by
  rw [old_length mixed]; decide

-- Signed inputs; the product in integers is (6,6).
example : (rm 6 (signed (2*6) ⟨-3,0,2⟩)).mv (rv 6 (OrbitCRT.columnMod (2*6) ⟨-2,3⟩)) =
    zero 6 := by rw [signed_centre 2 6]; decide

-- Direct evaluation of small lists without using the counting theorems.
example : (old (⟨0,0,0⟩ : Mat 1) (⟨0,0⟩ : Col 1)).length = 1 := by decide
example : (old (⟨0,0,0⟩ : Mat 2) (⟨1,0⟩ : Col 2)).length = 8 := by decide
example : (new 2 (⟨0,0⟩ : Col 2)).length = 4 := by decide
example : (new 2 (⟨1,0⟩ : Col 2)).length = 0 := by decide

-- A literal character of order four over residues modulo five.
private def fourth (t : Fin (2*2)) : Fin 5 := 2^t.val
private theorem character_fourth : Character fourth := by
  constructor <;> decide

example : matrixSum fourth (l:=2) (n:=2) ⟨1,0⟩ ⟨0,0,0⟩ ⟨1,0⟩ = 0 := by decide
example : columnSum fourth (l:=2) (n:=2) ⟨1,0⟩ ⟨1,0,0⟩ ⟨0,0⟩ = 0 := by decide
example : matrixSum fourth (l:=2) (n:=2) ⟨1,0⟩ ⟨0,0,0⟩ ⟨0,0⟩ = 3 := by decide
example : columnSum fourth (l:=2) (n:=2) ⟨1,0⟩ ⟨0,0,0⟩ ⟨0,0⟩ = 4 := by decide

#print axioms mixed
#print axioms character_fourth
#print axioms lift_count
#print axioms admissible_count
#print axioms bg_root
#print axioms squared_sum
#print axioms coefficient_energy
end Egyptian.MatrixCentre
