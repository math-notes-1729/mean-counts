import Std

/-! Endpoint estimates common to both types, before the order cut. -/
namespace Egyptian.WindowFacts

def lo (X K f : Nat) := (X/2+f)/K
def hi (X K f : Nat) := (X+f)/K
def span (X K f : Nat) := hi X K f - lo X K f

theorem band_iff {X D J e : Nat} :
    lo X D J < e ∧ e ≤ hi X D J ↔ X/2 < D*e-J ∧ D*e-J ≤ X := by
  by_cases h : 0 < D
  · rw [lo,hi,Nat.div_lt_iff_lt_mul h,Nat.le_div_iff_mul_le h,Nat.mul_comm e D]
    omega
  · have z : D = 0 := by omega
    simp [lo,hi,z]
    omega

theorem span_error {D : Nat} (pos : 0 < D) (X J : Nat) :
    2*D*span X D J ≤ X + 2*D ∧ X ≤ 2*D*span X D J + 2*D := by
  have mul := Nat.mul_div_le (X/2+J) D
  have mul' := Nat.mul_div_le (X+J) D
  have lt := Nat.lt_mul_div_succ (X/2+J) pos
  have lt' := Nat.lt_mul_div_succ (X+J) pos
  rw [Nat.mul_succ] at lt lt'
  have le : lo X D J ≤ hi X D J := Nat.div_le_div_right (by omega : X/2+J ≤ X+J)
  have h : D*span X D J + D*lo X D J = D*hi X D J := by
    rw [← Nat.mul_add,span,Nat.sub_add_cancel le]
  unfold lo hi at h
  rw [Nat.mul_assoc 2 D]
  omega

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun i => f i+g i).sum = (l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem gcd_mod_factor {u M : Nat} (d : u ∣ M) (x : Nat) :
    Nat.gcd u (x%M) = Nat.gcd u x := by
  rw [Nat.gcd_rec u (x%M),Nat.mod_mod_of_dvd _ d,← Nat.gcd_rec u x]

def representative (M D J x : Nat) := (D*x+(J*M-J))%M

theorem representative_mod {M : Nat} (D J e : Nat) :
    representative M D J (e%M) = representative M D J e := by
  unfold representative
  rw [Nat.add_mod (D*(e%M)),Nat.mul_mod_mod,← Nat.add_mod]

#print axioms band_iff
#print axioms span_error
end Egyptian.WindowFacts
