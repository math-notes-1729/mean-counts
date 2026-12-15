import LowClasses
import LowMain
import MobiusLimit

/-! Completion in the rational Cauchy convention. I is a signed scalar.
The analytic construction of the integral is not used here. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.Orbit (Vec)
open Egyptian.OrbitCRT (columnMod)
open Egyptian.Critical (zL magnitude mag scale_signed both_cauchy)
open Egyptian.Harmonic (recp positive inverse decreasing)
open Egyptian.Ramanujan (partialSum)
open Egyptian.ClassError (Near)
open Egyptian.Enclosures (CauchyQ)
set_option maxHeartbeats 1900000
variable {l D N : Nat} [NeZero l] {u : Vec Int} {I B : Rat}

def value (u : Vec Int) (I s : Rat) (z : Row l) : Rat :=
  (mainFactor z.1 z.2 u * s) * I

noncomputable def cut (D : Nat) (u : Vec Int) (I : Rat) (z : Row l) : Rat :=
  value u I (partialSum l D) z

noncomputable def target (N : Nat) (u : Vec Int) (I : Rat) (z : Row l) : Rat :=
  value u I (1 / zL l N) z

theorem target_eq (N : Nat) (u : Vec Int) (I : Rat) (z : Row l) :
    target N u I z =
      if fits u z then I / (↑(l^3)*zL l N) else 0 := by
  unfold target value mainFactor fits recp
  split
  · simp only [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_mul];grind
  · grind

theorem actual {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {χ : Family l F} (hχ : ValidThrough χ D) (hu : Prim u) (I : Rat) (z : Row l) :
    evalQ F I * lowSum χ D z.1 z.2 u = evalQ F (cut D u I z) := by
  rw [low_formula hχ hu]
  change _ = evalQ F (truncated D z.1 z.2 u * I)
  rw [evalQ_mul,Lean.Grind.CommSemiring.mul_comm]

theorem factor_bounds (u : Vec Int) (z : Row l) :
    0 ≤ mainFactor z.1 z.2 u ∧ mainFactor z.1 z.2 u ≤ recp (l^3) := by
  have h := positive (l^3) (Nat.pow_pos (Nat.pos_of_neZero _))
  unfold mainFactor
  split <;> grind

theorem class_transfer {e a b : Rat} (h : Near a b e) (bound : magnitude I ≤ B)
    (u : Vec Int) (z : Row l) :
    Near (value u I a z) (value u I b z) (B*recp (l^3)*e) := by
  have t := factor_bounds u z
  have c := scale_signed (ClassError.scale t.1 h) I
  have p := Rat.mul_le_mul_of_nonneg_right bound t.1
  have q := Rat.mul_le_mul_of_nonneg_left t.2 (Rat.le_trans (mag _).1 bound)
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans p q) (show 0 ≤ e by unfold Near at h;grind)
  unfold value Near at *
  grind

theorem per_class (pd : 0 < D) (ln : l ≤ N) (dn : D ≤ N)
    (bound : magnitude I ≤ B) (u : Vec Int) (z : Row l) :
    Near (cut D u I z) (target N u I z) (8*B*recp (l^3)*recp D) := by
  have h := class_transfer (Ramanujan.reciprocal (Nat.pos_of_neZero l) pd ln dn) bound u z
  rw [show 8*B*recp (l^3)*recp D = B*recp (l^3)*(8*recp D) by grind]
  exact h

theorem independent_cutoffs (pd : 0 < D) (pn : 0 < N)
    (bound : magnitude I ≤ B) (u : Vec Int) (z : Row l) :
    Near (cut D u I z) (target N u I z) (B*recp (l^3)*(8*recp D+recp N)) :=
  class_transfer (Ramanujan.any_cut (Nat.pos_of_neZero _) pd pn) bound _ _

theorem completion (u : Vec Int) (I : Rat) (z : Row l) :
    SameLimit (fun D => cut D u I z) (fun N => target N u I z) := by
  have c : ∀ d : Nat, ∃ R, ∀ D N : Nat, R ≤ D → R ≤ N →
      Near (↑d * cut D u I z) (↑d * target N u I z) 1 := by
    intro d
    let b := (↑d:Rat) * (magnitude I * recp (l^3))
    let r := (9*b).ceil.toNat + 1
    have p : 0 < r := Nat.succ_pos _
    have h := Rat.intCast_le_intCast.mpr (show (9*b).ceil ≤ (↑r:Int) by unfold r;omega)
    rw [Rat.intCast_natCast] at h
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans Rat.le_ceil h)
      (Rat.le_of_lt (positive _ p))
    have k := inverse _ p
    have bp : 0 ≤ b := Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (mag _).1
      (Rat.le_of_lt (positive _ (Nat.pow_pos (Nat.pos_of_neZero _)))))
    refine ⟨r,fun D N rd rn => ?_⟩
    have g := ClassError.scale (Rat.natCast_nonneg (a:=d))
      (independent_cutoffs (Nat.lt_of_lt_of_le p rd) (Nat.lt_of_lt_of_le p rn)
        (Rat.le_refl (a:=magnitude I)) u z)
    have v := Rat.mul_le_mul_of_nonneg_left (decreasing p rd) bp
    have w := Rat.mul_le_mul_of_nonneg_left (decreasing p rn) bp
    unfold b at a v w
    unfold Near at *
    grind
  have e := both_cauchy (a:=fun D => cut D u I z) (b:=fun N => target N u I z) c
  exact ⟨e.1,e.2,c⟩

#print axioms target_eq
#print axioms actual
#print axioms factor_bounds
#print axioms class_transfer
#print axioms per_class
#print axioms independent_cutoffs
#print axioms completion
end Egyptian.Low
