import ClassError

/-! A positive summation-by-parts operator. Uniform discrepancies for
prefix counts cost just the largest weight, irrespective of the length. -/
namespace Egyptian.RectangleAbel
open Egyptian.ClassError Egyptian.Harmonic
set_option maxHeartbeats 1800000

def reweight (A : Nat) (u : Nat → Rat) : Nat → Rat
  | 0 => recp A * u 0
  | n+1 => reweight A u n + recp (A+n) * (u (n+1)-u n)

variable {A n : Nat} {u v : Nat → Rat} {E : Rat}

theorem stable_aux (p : 0 < A) (h : ∀ i ≤ n, Near (u i) (v i) E)
    (r : Rat) (hr : r ≤ recp (A+n)) :
    Near (reweight A u n-r*u n) (reweight A v n-r*v n) ((recp A-r)*E) := by
  induction n generalizing r with
  | zero =>
    have t := ClassError.scale (show 0 ≤ recp A-r by rw [Nat.add_zero] at hr;grind) (h 0 (by omega))
    rw [reweight,reweight]
    unfold Near at *
    grind
  | succ n ih =>
    have g := ih (fun i hi => h i (by omega)) (recp (A+n)) Rat.le_refl
    have w := decreasing (show 0 < A+n by omega) (show A+n ≤ A+(n+1) by omega)
    have s := ClassError.scale (show 0 ≤ recp (A+n)-r by grind) (h (n+1) (by omega))
    rw [reweight,reweight]
    unfold Near at *
    grind

theorem stable (p : 0 < A) (h : ∀ i ≤ n, Near (u i) (v i) E) :
    Near (reweight A u n) (reweight A v n) (recp A*E) := by
  have g := stable_aux p h 0 (Rat.le_of_lt (positive _ (by omega)))
  unfold Near at *
  grind

theorem linear (A n : Nat) (C : Rat) :
    reweight A (fun i => C*↑i) n = C*hsum A n := by
  induction n with
  | zero => simp [reweight,hsum,empty,Rat.mul_zero]
  | succ n ih =>
    rw [reweight,ih]
    unfold hsum
    rw [last,Rat.natCast_add]
    grind

theorem step (A n t : Nat) (P : A ≤ t) (w : Rat) :
    reweight A (fun i => if t < A+i then w else 0) n =
      if t < A+n then recp t * w else 0 := by
  induction n with
  | zero => rw [reweight];simp [show ¬ t < A by omega,Rat.mul_zero]
  | succ n ih =>
    rw [reweight,ih]
    by_cases h : t < A+n
    · simp [h,show t < A+(n+1) by omega,Rat.sub_self,Rat.mul_zero,Rat.add_zero]
    by_cases g : t < A+(n+1)
    · have e : t = A+n := by omega
      rw [ite_eq_left g,ite_eq_right h,ite_eq_left g,ite_eq_right h,e];grind
    · simp [g,h,Rat.sub_self,Rat.mul_zero,Rat.add_zero]

theorem add (A n : Nat) (u v : Nat → Rat) :
    reweight A (fun i => u i + v i) n = reweight A u n + reweight A v n := by
  induction n with
  | zero => simp [reweight,Rat.mul_add]
  | succ n ih => rw [reweight,ih,reweight,reweight]; grind

#print axioms stable_aux
#print axioms stable
#print axioms linear
#print axioms step
#print axioms add
end Egyptian.RectangleAbel
