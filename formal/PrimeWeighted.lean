import PrimeMagnitude

/-! Discrepancy at real endpoints. The pointwise majorant is proved here
from unweighted counts and the dyadic integral. -/
namespace Egyptian.PrimeWeighted
open Egyptian.Finite Egyptian.PrimeTransfer Egyptian.PrimeMesh
open Egyptian.LiPoint (Point floor)
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem raw {q r N : Nat} (pq : 0 < q) (h : q ≤ N) :
    q * interval q r N ≤ 2*N := by
  let ok := fun a : Nat => decide (a = r)
  let test := fun a : Nat => ok (a%q)
  have h1 : Intervals.count test 0 q ≤ 1 := by
    have nd : ((List.range' 0 q).filter test).Nodup := (List.nodup_range' 1).filter _
    have sub : (List.range' 0 q).filter test ⊆ [r] := by
      intro a ha
      simp only [List.mem_filter,List.mem_range'_1,Nat.zero_add,test,ok,decide_eq_true_eq] at ha
      rw [List.mem_singleton]
      exact (Nat.mod_eq_of_lt ha.1.2).symm.trans ha.2
    exact nd.length_le_of_subset sub
  have z : q*Intervals.count test 1 N ≤ N*Intervals.count test 0 q + q*Intervals.count test 0 q :=
    (Intervals.residue_test q pq ok 1 N).2.2.1
  let l := domain N (Band.hi (inClass q r) N)
  have sub : l ⊆ (List.range' 1 N).filter test := by
    intro a ha
    simp only [l,mem_domain,Band.hi,inClass,Bool.and_eq_true,decide_eq_true_eq] at ha
    simp only [List.mem_filter,List.mem_range'_1,test,ok,decide_eq_true_eq]
    exact ⟨⟨ha.1.1,by omega⟩,ha.2.1.2⟩
  have d : l.length ≤ Intervals.count test 1 N := (nd_domain _ _).length_le_of_subset sub
  have e (xs : List Nat) : (xs.map (fun _ => 1 : Nat → Nat)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]
  have k := Nat.mul_le_mul_left q d
  have u := Nat.mul_le_mul_left N h1
  have v := Nat.mul_le_mul_left q h1
  change q * (l.map (fun _ => 1)).sum ≤ 2*N
  rw [e];omega

theorem pointwise {x : Point} {q : Nat} (j : Nat) (pq : 0 < q) (h : q ≤ floor x) :
    ↑q*delta x j q ≤ 6*↑(floor x) := by
  have p := Harmonic.natpos pq
  have nn : (0:Rat) ≤ ↑(floor x) := Rat.natCast_nonneg
  have m := PrimeMagnitude.main_bound j pq h
  have mp := Rat.mul_nonneg (Rat.le_of_lt p) m.1
  have b : 6*↑(floor x) / (↑q:Rat) * ↑q = 6*↑(floor x) :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  have w : delta x j q ≤ 6*↑(floor x) / (↑q:Rat) := by
    apply top_le
    · apply Rat.le_of_mul_le_mul_right _ p; grind
    intro r _
    have v := Rat.natCast_le_natCast.mpr (raw (r:=r) pq h)
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at v
    have z : (0:Rat) ≤ ↑(q*interval q r (floor x)) := Rat.natCast_nonneg
    rw [Rat.natCast_mul] at z
    rw [abs_bounds]
    constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;> grind
  have t := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt p)
  rwa [b,Rat.mul_comm] at t

theorem mass {x : Point} (j : Nat) (l : List Nat) (ps : ∀ q ∈ l, 0 < q ∧ q ≤ floor x) :
    total l (fun q => ↑q*delta x j q*delta x j q) ≤ 6*↑(floor x)*total l (delta x j) := by
  induction l with
  | nil => simp [total]
  | cons q l ih =>
    obtain ⟨p,h⟩ := ps q List.mem_cons_self
    have u := Rat.mul_le_mul_of_nonneg_right (pointwise j p h)
      (show 0 ≤ delta x j q from top_nn _ _)
    have v := ih (fun i hi => ps i (List.mem_cons_of_mem _ hi))
    simp only [total,List.map_cons,List.sum_cons] at v ⊢
    grind

def moment (Q : Nat) (b : Nat → Rat) := total (pos Q) (fun q => b q*b q/↑q)
def sum (x : Point) (Q : Nat) (b : Nat → Rat) (j : Nat) :=
  total (pos Q) (fun q => b q*delta x j q)
def volume (x : Point) (Q : Nat) (a : Rat) (j : Nat) := total (pos Q) (budget x a j)
def loss (Q : Nat) := total (pos Q) unitWeight

theorem moment_nn (Q : Nat) (b : Nat → Rat) : 0 ≤ moment Q b := by
  have h (l : List Nat) (p : ∀ q ∈ l, 0 < q) : 0 ≤ total l (fun q => b q*b q/↑q) := by
    induction l with
    | nil => exact Rat.le_refl
    | cons q l ih =>
      apply Rat.add_nonneg _ (ih fun i hi => p i (List.mem_cons_of_mem _ hi))
      have u := Harmonic.natpos (p q List.mem_cons_self)
      apply Rat.le_of_mul_le_mul_right _ u
      rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt u)]
      by_cases f : 0 ≤ b q
      · exact Rat.mul_nonneg f f
      · have := Rat.mul_nonneg (show 0 ≤ -b q by grind) (show 0 ≤ -b q by grind);grind
  exact h _ (fun _ hq => (mem_pos.mp hq).1)

theorem loss_le (Q : Nat) : loss Q ≤ ↑Q := by
  have z (l : List Nat) (p : ∀ q ∈ l, 0 < q) : total l unitWeight ≤ ↑l.length := by
    induction l with
    | nil => simp [total]
    | cons q l ih =>
      have u := (bounded (p q List.mem_cons_self)).2
      have v := ih (fun i hi => p i (List.mem_cons_of_mem _ hi))
      simp only [List.length_cons,Rat.natCast_add,total,List.map_cons,List.sum_cons] at v ⊢
      grind
  have size (X : Nat) : (pos X).length = X := by
    induction X with
    | zero => rfl
    | succ x ih =>
      unfold pos at *
      rw [List.range_succ,List.filter_append,List.length_append,ih];simp
  have v := z (pos Q) (fun _ hq => (mem_pos.mp hq).1)
  rwa [size] at v

theorem weighted {x : Point} (p : 4 ≤ floor x) {Q : Nat} (h : Q ≤ floor x)
    (b : Nat → Rat) (a : Rat) (j : Nat) :
    sum x Q b j * sum x Q b j ≤ 12*↑(floor x)*moment Q b*(volume x Q a j + loss Q) := by
  have ps : ∀ q ∈ pos Q, 0 < q := fun _ e => (mem_pos.mp e).1
  have u := weighted_cs _ b (delta x j) ps
  have v := mass j (pos Q) (fun q hq => ⟨ps q hq,Nat.le_trans (mem_pos.mp hq).2 h⟩)
  have w := Rat.mul_le_mul_of_nonneg_left (combine x p a j (pos Q) ps)
    (Rat.mul_nonneg (by decide : (0:Rat) ≤ 6) (Rat.natCast_nonneg (a:=floor x)))
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans v w) (moment_nn Q b)
  unfold sum volume loss
  unfold moment at *
  grind

#print axioms raw
#print axioms pointwise
#print axioms mass
#print axioms moment_nn
#print axioms loss_le
#print axioms weighted
end Egyptian.PrimeWeighted
