import Series

/-! A rational proof of the dyadic logarithm comparison, starting
with the odd-power polynomial used for the numerical endpoint. -/
namespace Egyptian.Harmonic
open Egyptian.Enclosures
set_option maxHeartbeats 2400000

theorem posmul {a b : Rat} (p : 0 < a) (q : 0 < b) : 0 < a*b := by
  have t := Rat.mul_lt_mul_of_pos_left q p
  rwa [Rat.mul_zero] at t

theorem natpos {n : Nat} (p : 0 < n) : (0:Rat) < n :=
  Rat.natCast_lt_natCast.mpr p

theorem power_mono {a b : Rat} (ha : 0 ≤ a) (ab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero];exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have nn := Rat.pow_nonneg (n := n) (Rat.le_trans ha ab)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left ab nn)

theorem difference {a b : Rat} (ha : 0 ≤ a) (ab : a ≤ b) (n : Nat) :
    (↑(n+1) : Rat)*a^n*(b-a) ≤ b^(n+1)-a^(n+1) ∧
    b^(n+1)-a^(n+1) ≤ (↑(n+1) : Rat)*b^n*(b-a) := by
  induction n with
  | zero => simp only [Rat.pow_succ,Rat.pow_zero];grind
  | succ n ih =>
    have f := Rat.mul_le_mul_of_nonneg_right ih.1 ha
    have g := Rat.mul_le_mul_of_nonneg_right ih.2 (Rat.le_trans ha ab)
    have v := Rat.mul_le_mul_of_nonneg_right (power_mono ha ab (n+1))
      (show 0 ≤ b-a by grind)
    rw [Rat.natCast_add]
    simp only [Rat.pow_succ] at f g v ⊢
    grind

def poly (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => poly x n + 2*x^(2*n+1)/↑(2*n+1)

def slope (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => slope x n + 2*x^(2*n)

theorem next_term (x : Rat) (i n : Nat) :
    horner x 0 i (n+1) =
      horner x 0 i n + 2*x^(2*n+1)/↑(2*(i+n)+1) := by
  induction n generalizing i with
  | zero =>
    rw [horner,horner,horner]
    simp only [Rat.pow_succ,Rat.div_def]
    grind
  | succ n ih =>
    rw [horner,ih,horner,show i+1+n=i+(n+1) by omega,
      show 2*(n+1)+1=(2*n+1)+1+1 by omega]
    simp only [Rat.div_def,Rat.pow_succ]
    grind

theorem horner_eq (x : Rat) (n : Nat) : horner x 0 0 n = poly x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next_term,ih,Nat.zero_add,poly]

theorem at_third (n : Nat) : logApprox 2 n = poly (1/3) n := by
  rw [logApprox,horner_eq,show ((2:Rat)-1)/(2+1)=1/3 by decide +kernel]

theorem secant {a b : Rat} (ha : 0 ≤ a) (ab : a ≤ b) (n : Nat) :
    slope a n * (b-a) ≤ poly b n - poly a n ∧
    poly b n - poly a n ≤ slope b n * (b-a) := by
  induction n with
  | zero => simp only [slope,poly];grind
  | succ n ih =>
    let d : Rat := ↑(2*n+1)
    have pd : 0 < d := natpos (by omega)
    have ea := Rat.div_mul_cancel (a := 2*a^(2*n+1)) (Rat.ne_of_gt pd)
    have eb := Rat.div_mul_cancel (a := 2*b^(2*n+1)) (Rat.ne_of_gt pd)
    have u := difference ha ab (2*n)
    have l : 2*a^(2*n)*(b-a) ≤ 2*b^(2*n+1)/d-2*a^(2*n+1)/d := by
      apply Rat.le_of_mul_le_mul_right _ pd
      unfold d at *
      grind
    have r : 2*b^(2*n+1)/d-2*a^(2*n+1)/d ≤ 2*b^(2*n)*(b-a) := by
      apply Rat.le_of_mul_le_mul_right _ pd
      unfold d at *
      grind
    rw [slope,slope,poly,poly]
    unfold d at *
    grind

theorem geometry (x : Rat) (n : Nat) : slope x n * (1-x*x) = 2*(1-x^(2*n)) := by
  induction n with
  | zero => grind [slope]
  | succ n ih =>
    rw [slope,show 2*(n+1)=2*n+1+1 by omega,Rat.pow_succ,Rat.pow_succ]
    grind

theorem residual_power {x : Rat} (h : 0 ≤ x) (u : x ≤ 1/3) (n : Nat) :
    (↑(n+1):Rat)*x^(2*n) ≤ 1 := by
  induction n with
  | zero => change (1:Rat)*x^0 ≤ 1; rw [Rat.pow_zero];decide +kernel
  | succ n ih =>
    have t := Rat.mul_le_mul_of_nonneg_right u h
    have a : x*x ≤ 1/9 := by grind
    have p := Rat.pow_nonneg (n := 2*n) h
    have z := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) p
    have v := Rat.mul_le_mul_of_nonneg_left a (Rat.mul_nonneg (Rat.natCast_nonneg (a := n+1+1)) p)
    rw [show 2*(n+1)=2*n+1+1 by omega,Rat.pow_succ,Rat.pow_succ]
    simp only [Rat.natCast_add] at v ih ⊢
    grind

#print axioms difference
#print axioms at_third
#print axioms secant
#print axioms geometry
#print axioms residual_power
end Egyptian.Harmonic
