import AbelList

/-! A rectangular discrepancy bound with no logarithmic loss. -/
namespace Egyptian.RectangleAbel
open Egyptian.BoxPoints Egyptian.Harmonic Egyptian.ClassError
set_option maxHeartbeats 2000000
variable {A D n m : Nat} {l : List Point} {B C E : Rat}

theorem weighted (pa : 0 < A) (pd : 0 < D)
    (h : ∀ w ∈ l, A ≤ w.2.1 ∧ w.2.1 < A+n ∧ D ≤ w.2.2.1 ∧ w.2.2.1 < D+m)
    (err : ∀ i ≤ n, ∀ j ≤ m,
      Near (B*↑(count l A D i j)) (C*↑i*↑j) (E*↑A*↑D)) :
    Near (B*(l.map fun w => recp w.2.1 * recp w.2.2.1).sum) (C*hsum A n*hsum D m) E := by
  let u := fun i => reweight D (fun j => B*↑(count l A D i j)) m
  have g (i) (hi : i ≤ n) :
      Near (u i) (C*hsum D m*↑i) (recp D*(E*↑A*↑D)) := by
    have v := stable pd (u:=fun j => B*↑(count l A D i j))
      (v:=fun j => C*↑i*↑j) (n:=m) (err i hi)
    rw [linear,show C*↑i*hsum D m=C*hsum D m*↑i by grind] at v
    exact v
  have w := stable pa (u:=u) (v:=fun i => C*hsum D m*↑i) g
  have a := inverse A pa
  have b := inverse D pd
  have r : recp A*(recp D*(E*↑A*↑D)) = E := by
    calc
      _ = E*(recp A*↑A)*(recp D*↑D) := by grind
      _ = E := by rw [a,b,Rat.mul_one,Rat.mul_one]
  unfold u at w
  rw [both h,linear,r,show C*hsum D m*hsum A n = C*hsum A n*hsum D m by grind] at w
  exact w

#print axioms weighted
end Egyptian.RectangleAbel
