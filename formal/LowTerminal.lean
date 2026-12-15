import LowLimitCost

/-! End-to-end identity and bound for the completion cost. The square
of each discrepancy is the square of a rational scalar in the field,
even if the input character values themselves are not rational. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
open Egyptian.Critical (magnitude)
open Egyptian.Enclosures (CauchyQ)
open Egyptian.Orbit (Vec)
open Egyptian.Harmonic (recp)
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 2100000
variable {F : Type} [Field F] [IsCharP F 0] {l D : Nat} [NeZero l]
variable {χ : Family l F} {u : Vec Int} {A B C T ρ : Rat}

theorem evalQ_sub (F : Type) [Field F] [IsCharP F 0] (a b : Rat) :
    evalQ F (a-b) = evalQ F a - evalQ F b := by
  rw [Rat.sub_eq_add_neg,evalQ_add,evalQ_neg,Ring.sub_eq_add_neg]

theorem evalQ_injective (F : Type) [Field F] [IsCharP F 0] :
    Function.Injective (evalQ F) := by
  intro a b e
  have h := evalQ_sub F a b
  rw [e,show evalQ F b - evalQ F b = 0 by grind] at h
  have q := Field.div_mul_cancel (x:=(Int.cast (a-b).num : F)) (nonzero_nat F _ (a-b).den_nz)
  change evalQ F (a-b) * Nat.cast (a-b).den = Int.cast (a-b).num at q
  rw [h,Semiring.zero_mul] at q
  have t := (IsCharP.intCast_eq_zero_iff 0 (a-b).num).mp q.symm
  rw [Int.natCast_zero,Int.emod_zero,Rat.num_eq_zero] at t
  grind

theorem evalQ_sum (F : Type) [Field F] [IsCharP F 0] {α : Type} (s : List α) (f : α → Rat) :
    evalQ F (s.map f).sum = (s.map fun x => evalQ F (f x)).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,evalQ_zero]
  | cons x s ih => simp only [List.map_cons,List.sum_cons,evalQ_add,ih]

theorem evalQ_square (F : Type) [Field F] [IsCharP F 0] (x : Rat) :
    evalQ F (x^2) = (evalQ F x)^2 := by
  rw [show x^2 = x*x by grind,evalQ_mul];grind

noncomputable def fieldCost (χ : Family l F) (D N : Nat) (s : List (Vec Int))
    (I : Vec Int → Rat) : F :=
  (s.map fun u => ((table l).map fun z =>
    (evalQ F (I u) * lowSum χ D z.1 z.2 u - evalQ F (paper N u (I u) z))^2).sum).sum

theorem cost_identification (hχ : ValidThrough χ D) (N : Nat)
    (s : List (Vec Int)) (p : ∀ u ∈ s, Prim u) (I : Vec Int → Rat) :
    fieldCost χ D N s I = evalQ F (paperCost l D N s I) := by
  rw [fieldCost,paperCost,evalQ_sum]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u hu
  rw [evalQ_sum]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro z _
  rw [evalQ_square,evalQ_sub,actual hχ (p u hu)]

/-- Given the analytic size inputs, the actual character sum minus
the paper's corrected main term has a rational squared-cost sequence
with the claimed upper bound in the Cauchy sense. -/
theorem terminal (hχ : ValidThrough χ D)
    (s : List (Vec Int)) (I : Vec Int → Nat → Rat)
    (nd : s.Nodup) (p : ∀ u ∈ s, Prim u)
    (pr : 0 < ρ) (unit : 1 ≤ B*T) (box : ∀ u ∈ s, Rect ρ (C*(B*T)) u)
    (hI : ∀ u ∈ s, CauchyQ (I u))
    {J : Nat} (bd : ∀ n, J ≤ n → ∀ u ∈ s, magnitude (I u n) ≤ A*B) :
    (∀ n, fieldCost χ D n s (fun u => I u n) =
      evalQ F (paperCost l D n s (fun u => I u n))) ∧
    CauchyQ (fun n => paperCost l D n s (fun u => I u n)) ∧
    ∀ d : Nat, ∃ R, ∀ n, R ≤ n →
      (↑d:Rat) * (paperCost l D n s (fun u => I u n) -
        256*(1+C^2)*A^2 * B^4*T^2 * recp (l^3) * (recp (max 1 D))^2) ≤ 1 := by
  have h := completed_cost (D:=D) l s I nd p pr unit box hI bd
  exact ⟨fun n => cost_identification hχ n s p _,h.1.2.1,transfer_bound h.1 h.2⟩

#print axioms evalQ_sub
#print axioms evalQ_injective
#print axioms evalQ_sum
#print axioms evalQ_square
#print axioms cost_identification
#print axioms terminal
end Egyptian.Low
