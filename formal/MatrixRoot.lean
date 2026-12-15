import MatrixBG

/-! An interface in terms of powers of a root of exact order, with
the fractions in the paper. No analytic Fourier theory is needed. -/
set_option autoImplicit false
namespace Egyptian.MatrixCentre
open Lean.Grind
open Egyptian.Orbit (Primitive)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1400000

variable {F : Type} [Field F] {N l n : Nat} [NeZero N] [NeZero l] [NeZero n]

omit [NeZero N] in
/-- The value used at a residue is independent of the representative. -/
theorem pow_reduce {z : F} (period : z^N = 1) (a : Nat) :
    z^(a%N) = z^a := by
  have h (q : Nat) : z^(N*q) = 1 := by
    induction q with
    | zero => rw [Nat.mul_zero,Semiring.pow_zero]
    | succ q ih => rw [Nat.mul_succ,Semiring.pow_add,ih,period,Semiring.one_mul]
  calc
    _ = z^(a%N) * z^(N*(a/N)) := by rw [h,Semiring.mul_one]
    _ = _ := by rw [← Semiring.pow_add,Nat.mod_add_div]

theorem of_root {z : F} (period : z^N = 1)
    (exactOrder : ∀ d : Nat, 0 < d → d < N → z^d ≠ 1) :
    Character (fun a : Fin N => z^a.val) := by
  constructor
  · rw [Fin.val_zero,Semiring.pow_zero]
  · intro x y
    rw [Fin.val_add,pow_reduce period,Semiring.pow_add]
  · intro d hd
    have nz : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd (Fin.ext h))
    have q := exactOrder d.val nz d.isLt
    exact ⟨_,Field.inv_mul_cancel (a := z^d.val - 1) (by grind)⟩

theorem bg_field {χ : Fin (l*n) → F} (hχ : Character χ)
    {k : Col (l*n)} (hv : Primitive (rv n k)) (M₀ : Mat l) (x : Col l) :
    matrixSum χ k M₀ x / Nat.cast (l^2*(l*n)^3) =
      columnSum χ k M₀ x / Nat.cast (l^5*n^2) := by
  simp only [Field.div_eq_mul_inv,Semiring.natCast_mul,Semiring.natCast_pow,
    Field.inv_mul,Field.inv_pow]
  by_cases hn : (Nat.cast n : F) = 0
  · rw [hn,Field.inv_zero]
    grind
  · rw [CommSemiring.mul_comm (matrixSum _ _ _ _),CommSemiring.mul_comm (columnSum _ _ _ _)]
    exact bg_normalized hχ hv _ _ _ _ (Field.mul_inv_cancel hn)

/-- Both weights now use a single primitive root of order l*n. -/
theorem bg_root {z : F} (period : z^(l*n) = 1)
    (exactOrder : ∀ d : Nat, 0 < d → d < l*n → z^d ≠ 1)
    {k : Col (l*n)} (hv : Primitive (rv n k)) (M₀ : Mat l) (x : Col l) :
    ((old M₀ (rv n k)).map fun M => z^(original k x M).val).sum /
      Nat.cast (l^2*(l*n)^3) =
    ((new n x).map fun w => z^(dual k M₀ w).val).sum /
      Nat.cast (l^5*n^2) :=
  bg_field (of_root period exactOrder) hv _ _

#print axioms pow_reduce
#print axioms of_root
#print axioms bg_field
#print axioms bg_root
end Egyptian.MatrixCentre
