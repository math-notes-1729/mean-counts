import CubeWeights

namespace Egyptian.CubeKernel
open Egyptian.CubeMean Egyptian.CubeMatrix Egyptian.CubeWeights
open Egyptian.Harmonic (recp positive)
open Egyptian.LiPoint (den pos twice)
open Egyptian.ClassError (Near)
set_option autoImplicit false
set_option maxHeartbeats 1800000

def drift (w : Weights) := 4*(w.D*w.R)*w.R*w.S
def budget (w : Weights) := w.H*price w + w.D*w.H*(w.L*(1+drift w))
def height (w : Weights) := w.D*w.H*w.H

theorem overhead (w : Weights) : 0 ≤ w.D*w.H*(w.L*(1+drift w)) := by
  have r := Rat.le_of_lt w.r
  have p : 0 ≤ drift w := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) (Rat.mul_nonneg w.d r)) r) w.s
  exact Rat.mul_nonneg (Rat.mul_nonneg w.d w.h)
    (Rat.mul_nonneg w.l (Rat.add_nonneg (by decide) p))

theorem budget_nn (w : Weights) : 0 ≤ budget w :=
  Rat.add_nonneg (Rat.mul_nonneg w.h (price_nn w)) (overhead w)

theorem control (w : Weights) (z : Col) (n : Nat) (Y Z : Mat)
    (p : Box (sub Y Z) (w.R*recp (den n)))
    (a : w.phi (n+1) Y ≠ 0) (b : w.phi n Z ≠ 0) :
    Near (w.psi (n+1) (solve Y z)) (w.psi n (solve Z z))
      (w.L*(1+drift w)*recp (den n)) := by
  obtain ⟨m,u,v⟩ := w.support (n+1) Y a
  obtain ⟨k,s,t⟩ := w.support n Z b
  have c : 0 ≤ w.L*(1+drift w)*recp (den n) := by
    have r := Rat.le_of_lt w.r
    have l : 0 ≤ drift w := Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) (Rat.mul_nonneg w.d r)) r) w.s
    exact Rat.mul_nonneg (Rat.mul_nonneg w.l (Rat.add_nonneg (by decide) l))
      (Rat.le_of_lt (positive _ (pos n)))
  by_cases g : w.psi n (solve Z z) = 0
  · by_cases h : w.psi (n+1) (solve Y z) = 0
    · rw [g,h];unfold Near;grind
    have l := variation (Rat.ne_of_gt s) (Rat.ne_of_gt u) (inv_box k s t) p
      (w.range_col (n+1) (solve Y z) h)
    have r := w.reg_v n (solve Y z) (solve Z z) _ (show
        Close (solve Y z) (solve Z z) (4*(w.D*w.R)*(w.R*recp (den n))*w.S) by
      exact ⟨⟨l.1.2,l.1.1⟩,⟨l.2.2,l.2.1⟩⟩)
    unfold drift
    unfold Near at r ⊢
    grind
  have l := variation (Rat.ne_of_gt u) (Rat.ne_of_gt s) (inv_box m u v) (swapped p)
    (w.range_col n (solve Z z) g)
  have r := w.reg_v n _ _ _ l
  unfold drift
  unfold Near at r ⊢
  grind

theorem jump (w : Weights) (z : Col) (n : Nat) (Y Z : Mat)
    (p : Box (sub Y Z) (w.R*recp (den n))) :
    Near (kernel w z (n+1) Y) (kernel w z n Z) (budget w*recp (den n)) := by
  have t := density_step w n Y Z p
  have r := Rat.mul_nonneg (overhead w) (Rat.le_of_lt (positive _ (pos n)))
  unfold kernel budget
  by_cases a : w.phi (n+1) Y = 0
  · have h := mul (w.column n (solve Z z)) t
    unfold density at *
    rw [a] at h ⊢
    unfold Near at h ⊢;grind
  have h := mul (w.column (n+1) (solve Y z)) t
  by_cases b : w.phi n Z = 0
  · unfold density at *
    rw [b] at h ⊢
    unfold Near at h ⊢;grind
  have v := mul (size w n Z) (control w z n Y Z p a b)
  unfold Near at h v ⊢;grind

theorem stable (w : Weights) (z : Col) : Stable w.R (budget w) (kernel w z) := by
  intro n M i j k
  have r := Rat.le_of_lt w.r
  have e := Rat.mul_nonneg r (Rat.le_of_lt (positive _ (pos (n+1))))
  have h := shifted e M i j k
  have p := Harmonic.decreasing (pos n) (show den n ≤ den (n+1) by rw [twice];omega)
  have s := Rat.mul_le_mul_of_nonneg_left p r
  apply jump
  unfold node
  unfold Box Near at h ⊢
  grind

theorem size_kernel (w : Weights) (z : Col) (n : Nat) (Y : Mat) :
    Near (kernel w z n Y) 0 (height w) := by
  have a := mul (size w n Y) (w.column n (solve Y z))
  unfold kernel height
  unfold Near at a ⊢
  grind

theorem support (w : Weights) (z : Col) (n : Nat) (Y : Mat)
    (h : kernel w z n Y ≠ 0) : Small z (2*w.R*w.S) := by
  have a : w.phi n Y ≠ 0 := by
    intro e;apply h;unfold kernel density;rw [e];grind
  have b : w.psi n (solve Y z) ≠ 0 := by
    intro e;apply h;unfold kernel;rw [e,Rat.mul_zero]
  have c := w.support n Y a
  have v := mv c.1 (w.range_col _ _ b)
  rwa [right (Rat.ne_of_gt c.2.1)] at v

#print axioms control
#print axioms jump
#print axioms stable
#print axioms size_kernel
#print axioms support
end Egyptian.CubeKernel
