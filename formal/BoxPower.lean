import BoxLoss

/-! Absolute fourth-root range for the modulus. The error is
explicit and requires no asymptotic side condition on the logarithm. -/
namespace Egyptian.BoxPower
open Egyptian.Harmonic Egyptian.ClassError Egyptian.BoxLoss
set_option maxHeartbeats 2300000
variable {k B C P F q : Nat}

def logCap (B C : Nat) := 4*B*C+1
def cost (C : Nat) := 16*C+10

theorem cover (hp : P < (B+1)^4) (h : F ≤ P^C) :
    2*F ≤ 2^logCap B C := by
  have g : B+1 ≤ 2^B := Nat.lt_two_pow_self
  have a := Nat.le_trans (Nat.le_of_lt hp) (Nat.pow_le_pow_left g 4)
  rw [← Nat.pow_mul, Nat.mul_comm B 4] at a
  have t := Nat.le_trans h (Nat.pow_le_pow_left a C)
  rw [← Nat.pow_mul] at t
  rw [logCap,Nat.pow_succ,Nat.mul_comm 2 F]
  exact Nat.mul_le_mul_right _ t

theorem polynomial (pk : 0 < k) (kb : k ≤ B) (b : B^4 ≤ P) (C : Nat) :
    B*loss k (logCap B C) ≤ P*cost C := by
  have pb := Nat.lt_of_lt_of_le pk kb
  have j : logCap B C+1 ≤ (4*C+2)*B := by
    rw [logCap,show (4*C+2)*B=4*B*C+2*B by grind];omega
  have u : 2*(logCap B C+1)+1 ≤ (8*C+5)*B := by
    rw [show (8*C+5)*B=2*((4*C+2)*B)+B by grind];omega
  have a := Nat.pow_le_pow_left kb 3
  have y := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_left kb 2) j)
  have z := Nat.mul_le_mul_right ((8*C+5)*B)
    (Nat.le_trans kb (show B ≤ B^2 by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pb))
  have d := Nat.le_trans (Nat.mul_le_mul_left k u) z
  have g := Nat.mul_le_mul_left B (Nat.add_le_add (Nat.add_le_add a y) d)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (cost C) b)
  unfold loss cost
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans g (Nat.le_of_eq (by grind)))

theorem rescale {x y : Rat} {Q R : Nat} (pp : 0 < P)
    (e : Near (↑P*x) (↑P*y) (↑(R*Q))) (h : B*R ≤ P*C) :
    Near (↑B*x) (↑B*y) (↑(C*Q)) := by
  have v := ClassError.scale (Rat.natCast_nonneg (a:=B)) e
  have g := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right Q h)
  rw [Nat.mul_assoc,Nat.mul_assoc,Rat.natCast_mul B,Rat.natCast_mul P] at g
  have u := widen v g
  have p : (0:Rat) < ↑P := Rat.natCast_lt_natCast.mpr pp
  unfold Near at *
  exact ⟨Rat.le_of_mul_le_mul_right (by grind) p,Rat.le_of_mul_le_mul_right (by grind) p⟩

theorem fourth_root (pp : 0 < P) : ∃ B : Nat, 0 < B ∧ B^4 ≤ P ∧ P < (B+1)^4 := by
  induction P with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => exact ⟨1,by decide,by decide,by decide⟩
    | succ p =>
      obtain ⟨m,pm,ma,mb⟩ := ih (Nat.succ_pos _)
      by_cases h : p+2 < (m+1)^4
      · exact ⟨m,pm,by omega,h⟩
      · have t : (m+1)^4 < (m+1+1)^4 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
        exact ⟨m+1,by omega,by omega,by omega⟩

#print axioms cover
#print axioms polynomial
#print axioms rescale
#print axioms fourth_root
end Egyptian.BoxPower
