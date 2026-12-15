import WindowCount

/-! Explicit loss for the first range after summing over all classes.
P is an integer separation parameter, A,D are the side scales. -/
namespace Egyptian.BoxLoss
open Egyptian.Harmonic Egyptian.WindowCount Egyptian.ClassError
set_option maxHeartbeats 2200000
variable {k A D F P L H m q : Nat}

def numerator (k L H F q : Nat) :=
  k^3*L*F*F + 2*k^2*H*(q+1)*F + k*H*L*(2*(q+1)+1)

def loss (k q : Nat) := k^3 + 2*k^2*(q+1) + k*(2*(q+1)+1)

theorem cancel (pk : 0 < k) (pf : 0 < F) (L H q : Nat) :
    (↑F:Rat) * (↑(k^3)*bound k L H F q) = ↑(numerator k L H F q) := by
  have a := inverse _ pk
  have b := inverse _ pf
  unfold bound LinearBlock.err numerator
  simp only [Nat.pow_two,show k^3=k*k*k by grind,Rat.natCast_mul,Rat.natCast_add]
  grind

theorem budget (l : L ≤ A) (h : H ≤ D) (a : P ≤ A) (f : P ≤ F)
    (r : P*F ≤ D) (k q : Nat) :
    P*numerator k L H F q ≤ F*(loss k q*(A*D)) := by
  have x := Nat.mul_le_mul_left (k^3*F) (Nat.mul_le_mul l r)
  have y := Nat.mul_le_mul_left (2*k^2*(q+1)*F) (Nat.mul_le_mul a h)
  have z := Nat.mul_le_mul_left (k*(2*(q+1)+1)) (Nat.mul_le_mul f (Nat.mul_le_mul l h))
  have g := Nat.add_le_add (Nat.add_le_add x y) z
  unfold numerator loss
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans g (Nat.le_of_eq (by grind)))

theorem summed (pk : 0 < k) (pf : 0 < F) (l : L ≤ A) (h : H ≤ D)
    (a : P ≤ A) (f : P ≤ F) (r : P*F ≤ D) (q : Nat) :
    (↑P:Rat)*(↑(k^3)*bound k L H F q) ≤ ↑(loss k q*(A*D)) := by
  have g := Rat.natCast_le_natCast.mpr (budget l h a f r k q)
  rw [Rat.natCast_mul P,Rat.natCast_mul F,← cancel pk pf] at g
  apply Rat.le_of_mul_le_mul_right _ (show (0:Rat) < ↑F from Rat.natCast_lt_natCast.mpr pf)
  grind

theorem widen {x y e t : Rat} (h : Near x y e) (g : e ≤ t) : Near x y t := by
  unfold Near at *
  grind

theorem combined (pk : 0 < k) (pf : 0 < F) (l : L ≤ A) (h : H ≤ D)
    (a : P ≤ A) (f : P ≤ F) (r : P*F ≤ D) (size : m ≤ k^3)
    {x y : Rat} (e : Near x y (↑m*bound k L H F q)) :
    Near (↑P*x) (↑P*y) (↑(loss k q*(A*D))) := by
  have p : 0 ≤ bound k L H F q := by
    have rk := Rat.le_of_lt (positive k pk)
    have rf := Rat.le_of_lt (positive F pf)
    have t : 0 ≤ 2*(↑(q+1):Rat)+1 := by have := Rat.natCast_nonneg (a:=q+1); grind
    exact Rat.mul_nonneg rk (Rat.add_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg rk (Rat.mul_nonneg rf t))))
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) p
  have v := Rat.natCast_nonneg (a:=P)
  exact widen (ClassError.scale v e)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left u v) (summed pk pf l h a f r q))

#print axioms cancel
#print axioms budget
#print axioms summed
#print axioms combined
end Egyptian.BoxLoss
