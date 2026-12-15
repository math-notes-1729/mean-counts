import PrimeContinuity

/-! The comparison uses independent precisions for the two sides.
All analytic inputs are visible in the statement of from_prefix. -/
namespace Egyptian.PrimeLimit
open Egyptian.Finite Egyptian.PrimeTransfer Egyptian.Enclosures Egyptian.PrimeWeighted
open Egyptian.PrimeContinuity
open Egyptian.LiPoint (Point floor)
set_option autoImplicit false
set_option maxHeartbeats 1400000

def Below (f g : Nat → Rat) := CauchyQ f ∧ CauchyQ g ∧
  ∀ d : Nat, ∃ J, ∀ j k : Nat, J ≤ j → J ≤ k → ↑d*(f j-g k) ≤ 1

variable {f g : Nat → Rat} {x : Point} {Q : Nat}

theorem by_mesh (hf : CauchyQ f) (hg : CauchyQ g) (h : ∀ j, f j ≤ g j) : Below f g := by
  refine ⟨hf,hg,fun d => ?_⟩
  obtain ⟨J,z⟩ := hg d
  refine ⟨J,fun j k u v => ?_⟩
  have a := z j k u v
  have b := Rat.mul_le_mul_of_nonneg_left (h j) (Rat.natCast_nonneg (a:=d))
  grind

theorem compare (h : Below f g) (c s : Rat) (p : 0 ≤ c) :
    Below (fun j => c*(f j+s)) (fun j => c*(g j+s)) := by
  refine ⟨times (Low.cauchy_constant _) (plus h.1 (Low.cauchy_constant _)),
    times (Low.cauchy_constant _) (plus h.2.1 (Low.cauchy_constant _)),fun d => ?_⟩
  let b := ↑d*c
  let n := b.ceil.toNat
  have u := Rat.intCast_le_intCast.mpr (show b.ceil ≤ (↑n:Int) by unfold n;omega)
  rw [Rat.intCast_natCast] at u
  have a := Rat.le_trans Rat.le_ceil u
  have v := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d)) p
  obtain ⟨J,t⟩ := h.2.2 n
  refine ⟨J,fun j k w z => ?_⟩
  have e := t j k w z
  unfold b at a
  by_cases l : 0 ≤ f j-g k
  · have := Rat.mul_le_mul_of_nonneg_right a l
    grind
  · have := Rat.mul_nonneg v (show 0 ≤ g k-f j by grind)
    grind

def left (x : Point) (Q : Nat) (b : Nat → Rat) (j : Nat) :=
  sum x Q b j * sum x Q b j
def prefixes (x : Point) (Q : Nat) (j : Nat) := volume x Q (offset j) j
def factor (x : Point) (Q : Nat) (b : Nat → Rat) := 12*↑(floor x)*moment Q b

theorem factor_nn (x : Point) (Q : Nat) (b : Nat → Rat) : 0 ≤ factor x Q b :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (moment_nn _ _)

theorem exact_loss (p : 4 ≤ floor x) (h : Q ≤ floor x) (b : Nat → Rat) :
    Below (left x Q b) (fun j => factor x Q b*(prefixes x Q j + loss Q)) :=
  by_mesh (times (weighted_sum x Q b) (weighted_sum x Q b))
    (times (Low.cauchy_constant _) (plus (prefix_sum _ _) (Low.cauchy_constant _)))
    (fun j => weighted p h b (offset j) j)

theorem from_prefix (p : 4 ≤ floor x) (h : Q ≤ floor x) (b : Nat → Rat)
    (V : Nat → Rat) (bv : Below (prefixes x Q) V) :
    Below (left x Q b) (fun j => 12*↑(floor x)*moment Q b*(V j + ↑Q)) := by
  have cmp := compare bv _ (↑Q) (factor_nn x Q b)
  refine ⟨(exact_loss p h b).1,cmp.2.1,fun d => ?_⟩
  obtain ⟨J,a⟩ := cmp.2.2 d
  refine ⟨J,fun j k u v => ?_⟩
  have e := a j k u v
  have w : left x Q b j ≤ factor x Q b*(prefixes x Q j + loss Q) :=
    weighted p h b (offset j) j
  have t := Rat.mul_le_mul_of_nonneg_left (loss_le Q) (factor_nn x Q b)
  have m := Rat.mul_le_mul_of_nonneg_left
    (show left x Q b j ≤ factor x Q b*(prefixes x Q j + ↑Q) by grind)
    (Rat.natCast_nonneg (a:=d))
  change ↑d*(left x Q b j - factor x Q b*(V k + ↑Q)) ≤ 1
  grind

private theorem pos_sum (q : Nat) :
    2*total (pos q) (fun k => (↑k:Rat)*1*1) = ↑q*(↑q+1) := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    have e : pos (q+1) = pos q ++ [q+1] := by
      unfold pos; rw [List.range_succ,List.filter_append];simp
    rw [e,Rat.natCast_add]
    simp only [total,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Rat.natCast_add] at ih ⊢
    grind

theorem rounding_cost (Q : Nat) (b : Nat → Rat) :
    2*total (pos Q) b*total (pos Q) b ≤ moment Q b*↑Q*(↑Q+1) := by
  have h := weighted_cs (pos Q) b (fun _ => 1) (fun _ hq => (mem_pos.mp hq).1)
  have z := congrArg (fun a => moment Q b*a) (pos_sum Q)
  simp only [Rat.mul_one] at h z
  unfold moment at *
  grind

#print axioms by_mesh
#print axioms compare
#print axioms exact_loss
#print axioms from_prefix
#print axioms rounding_cost
end Egyptian.PrimeLimit
