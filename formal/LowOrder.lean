import LowLift

/-! One order of the actual low-frequency contribution on a primitive
integer output. The congruence and coprimality are conclusions. -/
set_option autoImplicit false
namespace Egyptian.Low
open Lean.Grind
open Egyptian.MatrixCentre
open Egyptian.Orbit (Vec Sym Primitive)
open Egyptian.OrbitCRT (columnMod)
open Egyptian.Character (two mobius)
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1900000
variable {F : Type} [Field F] {l n : Nat} [NeZero l] [NeZero n]
variable {χ : Fin (l*n) → F} {M : Mat l} {x : Col l} {u : Vec Int}

/-- The sum over all numerators with l times the centre of exact order n. -/
def orderSum (χ : Fin (l*n) → F) (M : Mat l) (x : Col l) (u : Vec Int) :=
  two n (fun i j => if Nat.Coprime n (Nat.gcd i j) then translated χ M x u i j else 0)

/-- If the class has primitive image, each forbidden order already has
zero coefficient at each centre, before summing over the translates. -/
theorem forbidden (hχ : MatrixCentre.Character χ) {k : Col (l*n)} (v : Primitive (rv n k))
    (prim : Primitive (M.mv x)) (bad : ¬Nat.Coprime l n) :
    coefficient χ k M x = 0 := by
  have e : new n x = [] := by
    cases s : new n x with
    | nil => rfl
    | cons w ws =>
      have h : w ∈ new n x := by rw [s];exact List.mem_cons_self
      have r : MatrixCentre.scale n w = x := mem_new.mp h
      rw [← r,← scale_mv] at prim
      exact False.elim (bad (unscale prim).1.symm)
  rw [coefficient,bg_field hχ v,columnSum,e,List.map_nil,List.sum_nil,
    Field.div_eq_mul_inv,Semiring.zero_mul]

/-- An exact integral solution always belongs to a compatible class. -/
theorem solution_compatible {A : Sym Int} {y : Vec Int}
    (ha : signed l A = M) (hy : columnMod l y = x) (h : A.mv y = u) :
    M.mv x = columnMod l u := by
  subst M x u
  simp only [signed,columnMod,Sym.mv,Ring.intCast_add,Ring.intCast_mul]

theorem order_bad (hχ : MatrixCentre.Character χ) (bad : M.mv x ≠ columnMod l u) :
    orderSum χ M x u = 0 := by
  refine Eq.trans (two_same (g:=fun _ _ => 0) ?_) (two_zero _)
  intro i j hi hj
  split
  · exact translated_bad hχ ((column_prim _ hi hj).mpr ‹_›) bad
  · rfl

theorem order_shared (hχ : MatrixCentre.Character χ) (hu : Prim u)
    (ok : M.mv x = columnMod l u) (bad : ¬Nat.Coprime l n) :
    orderSum χ M x u = 0 := by
  refine Eq.trans (two_same (g:=fun _ _ => 0) ?_) (two_zero _)
  intro i j hi hj
  split
  · rw [via_bg hχ _ _ _ ((column_prim _ hi hj).mpr ‹_›),no_root hu ok bad,
      List.map_nil,List.sum_nil,Semiring.mul_zero]
  · rfl

theorem order_good (hχ : MatrixCentre.Character χ) (hu : Prim u)
    (ok : M.mv x = columnMod l u) (cp : Nat.Coprime l n) :
    orderSum χ M x u = (Nat.cast (l^3*n^2))⁻¹ * mobius F n := by
  obtain ⟨w,r,s⟩ := one_root cp x
  have pr := quotient_prim hu r ok
  rw [← Character.ramanujan (induced_exact hχ) (Nat.pos_of_neZero n) pr,
    Character.primitiveSum,← Character.distribute]
  apply two_same
  intro i j hi hj
  split
  · exact translated_good hχ ((column_prim _ hi hj).mpr ‹_›) ok r s
  · exact (Semiring.mul_zero _).symm

theorem order_formula (hχ : MatrixCentre.Character χ) (hu : Prim u) (M : Mat l) (x : Col l) :
    orderSum χ M x u =
      if M.mv x = columnMod l u ∧ Nat.Coprime l n then
        mobius F n / Nat.cast (l^3*n^2) else 0 := by
  by_cases ok : M.mv x = columnMod l u
  · by_cases cp : Nat.Coprime l n
    · rw [ite_eq_left ⟨ok,cp⟩,order_good hχ hu ok cp,Field.div_eq_mul_inv,
        CommSemiring.mul_comm]
    · rw [ite_eq_right (fun e => cp e.2),order_shared hχ hu ok cp]
  · rw [ite_eq_right (fun e => ok e.1),order_bad hχ ok]

#print axioms forbidden
#print axioms solution_compatible
#print axioms order_bad
#print axioms order_shared
#print axioms order_good
#print axioms order_formula
end Egyptian.Low
