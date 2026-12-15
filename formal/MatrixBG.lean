import MatrixCharacter
import MatrixLists
import MatrixMove

/-! The two finite expressions of (bg) for a primitive additive character.
All sums are over the actual residue lists. No counting or translation
property of these lists is taken as an input. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Lean.Grind
open Egyptian.Orbit (Primitive)
open MeanDensity.Composite (down)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1800000

variable {l n : Nat} [NeZero l] [NeZero n] {R : Type} [CommRing R]
variable {k : Col (l*n)} {x : Col l} {M₀ : Mat l} {χ : Fin (l*n) → R}

def matrixSum (χ : Fin (l*n) → R) (k : Col (l*n)) (M₀ : Mat l) (x : Col l) : R :=
  ((old M₀ (rv n k)).map fun M => χ (original k x M)).sum

def columnSum (χ : Fin (l*n) → R) (k : Col (l*n)) (M₀ : Mat l) (x : Col l) : R :=
  ((new n x).map fun w => χ (dual k M₀ w)).sum

theorem cancel_matrix (hχ : Character χ) (hv : Primitive (rv n k))
    (bad : ¬ divides (Nat.gcd l n) x) (M₀ : Mat l) :
    matrixSum χ k M₀ x = 0 := by
  obtain ⟨S,ne⟩ := move_original hv x bad
  exact translate hχ (old_nd M₀ (rv n k)) _ (shiftM_inj _ S)
    (fun _ h => mem_old.mpr (shift_preserves S (mem_old.mp h)))
    (original k x) _ ne (shift_original _ _ _ S)

theorem cancel_column (hχ : Character χ) (bad : ¬ admissible M₀ (rv n k)) (x : Col l) :
    columnSum χ k M₀ x = 0 := by
  obtain ⟨u,ne⟩ := move_dual k M₀ bad
  exact translate hχ (new_nd n x) _ (shiftV_inj _ u)
    (fun _ h => mem_new.mpr (shifted_root u (mem_new.mp h)))
    (dual k M₀) _ ne (shift_dual _ _ _ u)

/-- In the compatible case even a non-character weight is constant
across the two sets of arguments, with the exact multiplicity ratio. -/
theorem paired (hv : Primitive (rv n k)) (a : admissible M₀ (rv n k))
    (b : divides (Nat.gcd l n) x) (χ : Fin (l*n) → R) :
    matrixSum χ k M₀ x = Nat.cast n * columnSum χ k M₀ x := by
  have p := Nat.gcd_pos_of_pos_left n (Nat.pos_of_neZero l)
  have e := old_length hv M₀
  have f := new_length n x
  rw [ite_eq_left a] at e
  rw [ite_eq_left b] at f
  obtain ⟨M,hM⟩ := List.exists_mem_of_length_pos
    (show 0 < (old M₀ (rv n k)).length by rw [e]; exact Nat.mul_pos (Nat.pos_of_neZero _) (Nat.pow_pos p))
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos
    (show 0 < (new n x).length by rw [f]; exact Nat.pow_pos p)
  have g := phase_equal (k:=k) (mem_old.mp hM) (mem_new.mp hw)
  have left := sum_single (s := old M₀ (rv n k)) (fun T => χ (original k x T))
    (χ (dual k M₀ w)) (fun _ h => congrArg χ (phase_equal (mem_old.mp h) (mem_new.mp hw)))
  have right := sum_single (s := new n x) (fun u => χ (dual k M₀ u))
    (χ (original k x M)) (fun _ h => congrArg χ (phase_equal (mem_old.mp hM) (mem_new.mp h)).symm)
  unfold matrixSum columnSum
  rw [left,right,g,e,f,Semiring.natCast_mul]
  grind

/-- Unnormalized form of (bg). In particular nontriviality of the
phase shift is proved arithmetically, not postulated for the input. -/
theorem bg (hχ : Character χ) (hv : Primitive (rv n k)) (M₀ : Mat l) (x : Col l) :
    matrixSum χ k M₀ x = Nat.cast n * columnSum χ k M₀ x := by
  by_cases a : admissible M₀ (rv n k)
  · by_cases b : divides (Nat.gcd l n) x
    · exact paired hv a b χ
    · have e := List.eq_nil_of_length_eq_zero ((new_length n x).trans (ite_eq_right b))
      rw [cancel_matrix hχ hv b,columnSum,e,List.map_nil,List.sum_nil]
      grind
  · have e := List.eq_nil_of_length_eq_zero ((old_length hv M₀).trans (ite_eq_right a))
    rw [cancel_column hχ a,matrixSum,e,List.map_nil,List.sum_nil]
    grind

/-- The paper's denominators after clearing fractions. -/
theorem bg_cleared (hχ : Character χ) (hv : Primitive (rv n k)) (M₀ : Mat l) (x : Col l) :
    Nat.cast (l^5*n^2) * matrixSum χ k M₀ x =
    Nat.cast (l^2*(l*n)^3) * columnSum χ k M₀ x := by
  rw [bg hχ hv,← Semiring.mul_assoc,← Semiring.natCast_mul,
    show l^5*n^2*n = l^2*(l*n)^3 by grind]

/-- Given reciprocals L = 1/l, T = 1/n, this is (bg) without clearing. -/
theorem bg_normalized (hχ : Character χ) (hv : Primitive (rv n k)) (M₀ : Mat l) (x : Col l)
    (L T : R) (hn : Nat.cast n * T = (1 : R)) :
    L^2*(L*T)^3 * matrixSum χ k M₀ x = L^5*T^2 * columnSum χ k M₀ x := by
  rw [bg hχ hv]
  grind

#print axioms cancel_matrix
#print axioms cancel_column
#print axioms paired
#print axioms bg
#print axioms bg_cleared
#print axioms bg_normalized
end Egyptian.MatrixCentre
