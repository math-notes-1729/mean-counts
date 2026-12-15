import FactorPartition
import CutBox

/-! Sharp interval cost for either direction with all the original filters.
Only the lower bounds for a and D enter. -/
namespace Egyptian.FactorLift
open MeanDensity MeanDensity.Composite Egyptian.FirstWindow Egyptian.BoxPoints
open Egyptian.DyadicCut
set_option maxHeartbeats 1800000
variable {A D F k a b : Nat} [NeZero k]

theorem row_bound (pa : 0 < a) (pb : 0 < b) (m X : Nat) (P : Nat → Bool) (f : Nat) :
    (a*b)*multiplicity m X P a b f ≤ X + 2*(a*b) := by
  have g (s : Bool) : (fibre s m X P a b f).length ≤ span X (a*b) f := by
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [window,List.length_range',width,first,span]
    omega
  have h := Nat.mul_le_mul_left (a*b) (Nat.add_le_add (g false) (g true))
  rw [← Nat.two_mul,← Nat.mul_assoc,Nat.mul_comm (a*b) 2] at h
  exact Nat.le_trans h (span_error (Nat.mul_pos pa pb) X f).1

theorem uniform (pos : 0 < A*D) (ha : A ≤ a) (hb : D ≤ b)
    (m X : Nat) (P : Nat → Bool) (f : Nat) :
    A*D*multiplicity m X P a b f ≤ X + 2*(A*D) := by
  have h := Nat.mul_le_mul ha hb
  have w := Nat.lt_of_lt_of_le pos h
  have u := row_bound (Nat.pos_of_mul_pos_right w) (Nat.pos_of_mul_pos_left w) m X P f
  let M := multiplicity m X P a b f
  by_cases g : M ≤ 2
  · exact Nat.le_trans (Nat.mul_le_mul_left _ g) (by rw [Nat.mul_comm];omega)
  have e := Nat.mul_le_mul_right (M-2) h
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm _ 2,Nat.mul_comm (a*b) 2] at e
  unfold M at *
  omega

theorem total_bound (pos : 0 < A*D) (d : Bool) (m X : Nat) (P : Nat → Bool)
    {l : List Point} (h : ∀ x ∈ l, A ≤ x.2.1 ∧ D ≤ x.2.2.1) :
    A*D*branch d m X P l ≤ (X + 2*(A*D))*l.length := by
  induction l with
  | nil => simp [branch]
  | cons x l ih =>
    have w := h x (by simp)
    have t := uniform pos w.1 w.2 m X P (factor d x)
    have u := ih fun z e => h z (List.mem_cons_of_mem _ e)
    simp only [branch,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

theorem cut_data {s : List (Box k)} (hs : s.Nodup)
    (x : Span A) (y : Span D) (z : Span F) (pa : 0 < A) (pd : 0 < D) (pf : 0 < F) :
    let l := DyadicCut.rows x y z s
    l.Nodup ∧ (∀ w ∈ l, proper w) ∧ (∀ w ∈ l, A ≤ w.2.1 ∧ D ≤ w.2.2.1) ∧
    (∀ w, w ∈ l ↔ contains x y z w ∧ ∃ b ∈ s, tag b w) := by
  have pr := Nat.lt_of_lt_of_le pf (initial z).1
  have spec (w : Point) :
      w ∈ DyadicCut.rows x y z s ↔ contains x y z w ∧ ∃ b ∈ s, tag b w := by
    rw [DyadicCut.rows,FirstPowerBox.smallerPoints,List.mem_filter,decide_eq_true_eq,BoxPoints.spec pr,
      ← member x y z pa pd w]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩
  refine ⟨(BoxPoints.nd pr hs).sublist List.filter_sublist,
    fun w h => ((spec w).mp h).1.2.2.2,?_,spec⟩
  intro w h
  have g := ((spec w).mp h).1
  exact ⟨Nat.le_trans (initial x).1 g.1.1,Nat.le_trans (initial y).1 g.2.1.1⟩

#print axioms row_bound
#print axioms uniform
#print axioms total_bound
#print axioms cut_data
end Egyptian.FactorLift
