import WickWords

/-! Finite rational estimates. No real exponential or asymptotic input. -/
namespace Egyptian.RationalTilt
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {t c : Rat} {s : Nat}

theorem power_add (x : Rat) (m n : Nat) : x^(m+n) = x^m*x^n := by
  induction n with
  | zero => simp [Rat.pow_zero,Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem power_mul (x : Rat) (m n : Nat) : x^(m*n) = (x^m)^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih => rw [Nat.mul_succ,power_add,ih,Rat.pow_succ]

theorem reciprocal_pair (x y : Rat) (e : x*y=1) (n : Nat) : x^n*y^n=1 := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ,Rat.mul_assoc,← Rat.mul_assoc x,Rat.mul_comm x,
      Rat.mul_assoc _ x,e,Rat.mul_one,ih]

theorem growth (ht : 1 ≤ t) (hc : c*t=c+1) (n : Nat) :
    c + ↑n ≤ c*t^n ∧ c*t^n ≤ c + ↑n*t^n := by
  induction n with
  | zero => simp [Rat.pow_zero,Rat.mul_one,Rat.add_zero]
  | succ n ih =>
    have a : 1 ≤ t^n := by
      simpa only [Rat.pow_zero] using MomentWords.pow_step ht (Nat.zero_le n)
    have b := MomentWords.pow_step ht (Nat.le_succ n)
    have d := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=n))
    have e : c*t^(n+1)=c*t^n+t^n := by rw [Rat.pow_succ,Rat.mul_comm (t^n),← Rat.mul_assoc,hc,
      Rat.add_mul,Rat.one_mul]
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    constructor <;> grind

def scale (s : Nat) : Rat := 32*↑s
def base (s : Nat) : Rat := 1+(scale s)⁻¹

theorem scale_pos (hs : 0 < s) : 0 < scale s :=
  Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr hs)

theorem base_ge (hs : 0 < s) : 1 ≤ base s := by
  have a := Rat.le_of_lt (Rat.inv_pos.mpr (scale_pos hs))
  unfold base
  grind

theorem scale_mul (hs : 0 < s) : scale s * base s = scale s + 1 := by
  rw [base,Rat.mul_add,Rat.mul_one,Rat.mul_inv_cancel _ (Rat.ne_of_gt (scale_pos hs))]

theorem boundaries (hs : 0 < s) :
    (33/32:Rat) ≤ base s ^ s ∧ 6*base s ^ s ≤ 8 := by
  obtain ⟨a,b⟩ := growth (base_ge hs) (scale_mul hs) s
  unfold scale at a b
  have c : 32*(33/32:Rat)=33 := by decide +kernel
  have h := Rat.natCast_pos.mpr hs
  have p := Rat.le_of_lt h
  have d := Rat.mul_pos (by decide +kernel : (0:Rat) < 32) h
  constructor
  · apply Rat.le_of_mul_le_mul_left _ d
    rw [Rat.mul_comm (32:Rat) ↑s,Rat.mul_assoc,c]
    grind
  · apply Rat.le_of_mul_le_mul_left _ h
    grind

theorem decay (hs : 0 < s) {n m : Nat} (u : s*n ≤ m) :
    1 ≤ (32/33:Rat)^n * base s ^ m := by
  have a := MomentWords.pow_mono (by decide +kernel) (boundaries hs).1 n
  rw [← power_mul] at a
  have b := Rat.le_trans a (MomentWords.pow_step (base_ge hs) u)
  have d := Rat.mul_le_mul_of_nonneg_left b
    (Rat.pow_nonneg (n:=n) (by decide +kernel : (0:Rat) ≤ 32/33))
  rwa [reciprocal_pair _ _ (by decide +kernel)] at d

#print axioms power_add
#print axioms power_mul
#print axioms reciprocal_pair
#print axioms growth
#print axioms scale_pos
#print axioms base_ge
#print axioms scale_mul
#print axioms boundaries
#print axioms decay
end Egyptian.RationalTilt
