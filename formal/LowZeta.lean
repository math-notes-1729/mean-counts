import CriticalLimit
import LowCauchy
import LowCompletion

/-! Replace the sifted-zeta approximants by the expression in the
paper: the ordinary zeta sum times the finite Euler correction. -/
set_option autoImplicit false
namespace Egyptian.Low
open Egyptian.Orbit (Vec)
open Egyptian.OrbitCRT (columnMod)
open Egyptian.ClassError (Near)
open Egyptian.Critical (zL positive_zeta factors_cauchy both_cauchy)
open Egyptian.Harmonic (positive recp decreasing)
open Egyptian.Enclosures (CauchyQ)
set_option maxHeartbeats 2000000
variable {l R m n : Nat} [NeZero l]

def corrected (l n : Nat) := ZetaSieve.zeta n * FactorTree.euler (FirstDensity.factors 1 l)

def paper (n : Nat) (u : Vec Int) (I : Rat) (z : Row l) :=
  if fits u z then I / (↑(l^3) * corrected l n) else 0

theorem paper_value (n : Nat) (u : Vec Int) (I : Rat) (z : Row l) :
    paper n u I z = value u I (1 / corrected l n) z := by
  unfold paper value mainFactor fits recp
  split
  · simp only [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_mul];grind
  · grind

private theorem inv_close {a b e : Rat} (p : 1 ≤ a) (q : 1 ≤ 2*b) (h : Near a b e) :
    Near (1/a) (1/b) (2*e) := by
  have pa : 0 < a := by grind
  have pb : 0 < b := by grind
  have t := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt pb)
  have w : 1 ≤ 2*(a*b) := by grind
  have r := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ e by unfold Near at h;grind)
  have u : (1/a)*(a*b) = b := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pa),Rat.one_mul]
  have v : (1/b)*(a*b) = a := by
    rw [Rat.mul_comm a,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt pb),Rat.one_mul]
  unfold Near at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos pa pb) <;>
    rw [Rat.add_mul,u,v] <;> grind

theorem corrected_error (pr : 4 ≤ R) (rm : R ≤ m) (rn : R ≤ n) :
    Near (1 / zL l m) (1 / corrected l n) (6*recp R) := by
  have pl := Nat.pos_of_neZero l
  have p : 0 < R := by omega
  have q : 0 < n := by omega
  have h := factors_cauchy l p rm rn
  have e : Near (zL l n) (corrected l n) (2*recp n) := Ramanujan.approximate pl q
  have pm : 1 ≤ zL l m := positive_zeta pl (by omega)
  have pn : 1 ≤ zL l n := positive_zeta pl q
  have c := decreasing p rn
  have d := decreasing (by decide : 0 < 4) pr
  have b := Harmonic.inverse 4 (by decide)
  have a : 1 ≤ 2*corrected l n := by unfold Near at e;grind
  have t : Near (zL l m) (corrected l n) (3*recp R) := by unfold Near at *;grind
  rw [show 6*recp R = 2*(3*recp R) by grind]
  exact inv_close pm a t

theorem corrected_limit (l : Nat) [NeZero l] :
    SameLimit (fun m => 1 / zL l m) (fun n => 1 / corrected l n) := by
  have c : ∀ d : Nat, ∃ R, ∀ m n : Nat, R ≤ m → R ≤ n →
      Near (↑d * (1 / zL l m)) (↑d * (1 / corrected l n)) 1 := by
    intro d
    let r := 6*d+4
    refine ⟨r,fun m n rm rn => ?_⟩
    have z := ClassError.scale (Rat.natCast_nonneg (a:=d))
      (corrected_error (l:=l) (by unfold r;omega : 4 ≤ r) rm rn)
    have y := PrimeCut.small (show 0 < r by unfold r;omega) (show 6*d ≤ r by unfold r;omega)
      Rat.le_refl
    rw [Rat.natCast_mul] at y
    unfold Near at *
    grind
  have a := both_cauchy (a:=fun n => 1 / zL l n) (b:=fun n => 1 / corrected l n) c
  exact ⟨a.1,a.2,c⟩

theorem same_trans {f g h : Nat → Rat} (x : SameLimit f g) (y : SameLimit g h) :
    SameLimit f h := by
  refine ⟨x.1,y.2.1,fun d => ?_⟩
  obtain ⟨A,p⟩ := x.2.2 (2*d)
  obtain ⟨B,q⟩ := y.2.2 (2*d)
  refine ⟨A+B,fun m n rm rn => ?_⟩
  have a := p m (A+B) (by omega) (by omega)
  have b := q (A+B) n (by omega) (by omega)
  rw [Rat.natCast_mul] at a b
  unfold Near at *
  grind

theorem paper_limit (u : Vec Int) (z : Row l) {I : Nat → Rat} (hI : CauchyQ I) :
    SameLimit (fun n => target n u (I n) z) (fun n => paper n u (I n) z) := by
  simp only [paper_value]
  exact same_mul (same_mul (same_self (cauchy_constant (mainFactor z.1 z.2 u)))
    (corrected_limit l)) (same_self hI)

/-- Both the cutoff and the rational integral representative may vary. -/
theorem full_limit (u : Vec Int) (z : Row l) {I : Nat → Rat} (hI : CauchyQ I) :
    SameLimit (fun D => cut D u (I D) z) (fun n => paper n u (I n) z) := by
  have h : SameLimit (Ramanujan.partialSum l) (fun n => 1 / zL l n) :=
    Ramanujan.inverse_limit (Nat.pos_of_neZero _)
  refine same_trans ?_ (paper_limit u z hI)
  exact same_mul (same_mul (same_self (cauchy_constant (mainFactor z.1 z.2 u))) h) (same_self hI)

#print axioms paper_value
#print axioms corrected_error
#print axioms corrected_limit
#print axioms same_trans
#print axioms paper_limit
#print axioms full_limit
end Egyptian.Low
