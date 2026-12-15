import RectangleAbel
import BoxPoints

/-! Discrete layer sums. Every occurrence is retained. -/
namespace Egyptian.RectangleAbel
open Egyptian.Harmonic Egyptian.BoxPoints Egyptian.ClassError
set_option maxHeartbeats 1500000

variable {α : Type} {A D n m : Nat} {l : List α}

def partialSum (A : Nat) (key : α → Nat) (f : α → Rat) (l : List α) (i : Nat) :=
  (l.map fun x => if key x < A+i then f x else 0).sum

theorem zero_map (A n : Nat) : reweight A (fun _ => 0) n = 0 := by
  induction n with
  | zero => rw [reweight,Rat.mul_zero]
  | succ i ih => rw [reweight,ih];grind

theorem evaluate (key : α → Nat) (f : α → Rat)
    (h : ∀ x ∈ l, A ≤ key x ∧ key x < A+n) :
    reweight A (partialSum A key f l) n = (l.map fun x => recp (key x)*f x).sum := by
  induction l with
  | nil => exact zero_map A n
  | cons x l ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    have w : partialSum A key f (x::l) =
        fun i => (if key x < A+i then f x else 0) + partialSum A key f l i := by
      funext i
      simp [partialSum]
    rw [w,add,step A n _ a,ite_eq_left b,ih (fun y g => h y (List.mem_cons_of_mem _ g))]
    rfl

def count (l : List Point) (A D i j : Nat) :=
  (l.filter fun w => decide (w.2.1 < A+i ∧ w.2.2.1 < D+j)).length

theorem cut_count (l : List Point) (A D i j : Nat) (B : Rat) :
    B*↑(count l A D i j) =
    partialSum D (fun w : Point => w.2.2.1)
      (fun w => if w.2.1 < A+i then B else 0) l j := by
  induction l with
  | nil => simp [count,partialSum,Rat.mul_zero]
  | cons x l ih =>
    unfold count partialSum at *
    by_cases a : x.2.1 < A+i <;> by_cases b : x.2.2.1 < D+j <;>
      simp [a,b,Rat.natCast_add] <;> grind

theorem both {l : List Point} (h : ∀ w ∈ l, A ≤ w.2.1 ∧ w.2.1 < A+n ∧
    D ≤ w.2.2.1 ∧ w.2.2.1 < D+m) (B : Rat) :
    reweight A (fun i => reweight D (fun j => B*↑(count l A D i j)) m) n =
    B*(l.map fun w => recp w.2.1 * recp w.2.2.1).sum := by
  have e : (fun i => reweight D (fun j => B*↑(count l A D i j)) m) =
      partialSum A (fun w : Point => w.2.1) (fun w => recp w.2.2.1 * B) l := by
    funext i
    simp only [cut_count]
    rw [evaluate _ _ (fun w g => (h w g).2.2)]
    unfold partialSum
    congr 1
    apply List.map_congr_left
    intro w _
    split <;> grind
  rw [e,evaluate _ _ (fun w g => ⟨(h w g).1,(h w g).2.1⟩)]
  clear h e
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons w l ih => simp only [List.map_cons,List.sum_cons,ih];grind

#print axioms zero_map
#print axioms evaluate
#print axioms cut_count
#print axioms both
end Egyptian.RectangleAbel
