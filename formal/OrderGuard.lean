import Std
/-! Regression test for the factor ordering in Section 9.
All inequalities are in Nat. The fixed margin A²D₀ ≥ P²F² is the
squared form of the common hypothesis in the revised lemma. -/
namespace Egyptian.OrderGuard

def inBox (A D₀ F a D t : Nat) :=
  A ≤ a ∧ a < 2*A ∧ D₀ ≤ D ∧ D < 2*D₀ ∧ F ≤ t ∧ t < 2*F

/-- The smaller of a complementary pair must lie below the square root. -/
theorem necessary {a D t h : Nat} (eq : t*h = 1+a*a*D) (ord : t ≤ h) :
    t*t ≤ 1+a*a*D := by rw [← eq]; exact Nat.mul_le_mul_left _ ord

/-- Unbounded sequence of empty boxes in the former first range. -/
theorem empty_box {P a D t h : Nat} (hp : 4 ≤ P)
    (box : inBox P (P^8) (P^6) a D t) (eq : t*h = 1+a*a*D) :
    ¬t ≤ h := by
  obtain ⟨_,a2,_,d2,tf,_⟩ := box
  have a2' := Nat.mul_self_le_mul_self (Nat.le_of_lt a2)
  have up := Nat.mul_le_mul a2' (Nat.le_of_lt d2)
  have lo := Nat.mul_self_le_mul_self tf
  have large := Nat.mul_self_le_mul_self hp
  have heavy := Nat.mul_le_mul_right (P^10) large
  have nz : 0 < P^10 := Nat.pow_pos (by omega)
  have e : 2*P*(2*P)*(2*P^8) = 8*P^10 := by
    rw [show (10:Nat)=8+2 by decide,Nat.pow_add,Nat.pow_two]; grind
  have e' : P^6*P^6 = P*P*P^10 := by
    rw [← Nat.pow_add,← Nat.pow_two,← Nat.pow_add]
  rw [e] at up
  rw [e'] at lo
  intro g
  have := necessary eq g
  omega

theorem old_range {P : Nat} (hp : 4 ≤ P) :
    0 < P ∧ P ≤ P^8 ∧ P ≤ P^6 ∧ P^6*P ≤ P^8 ∧
    P*P*P^8 < P*P*(P^6*P^6) := by
  have p : 0 < P := by omega
  have up : ∀ i j : Nat, i ≤ j → P^i ≤ P^j := fun _ _ le => Nat.pow_le_pow_right p le
  have a := up 1 8 (by decide)
  have b := up 1 6 (by decide)
  rw [Nat.pow_one] at a b
  refine ⟨p,a,b,up 7 8 (by decide),?_⟩
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos p p)
  rw [← Nat.pow_add]
  have gt := Nat.mul_lt_mul_of_pos_left (by omega : 1 < P) (Nat.pow_pos (n:=8) p)
  rw [Nat.mul_one] at gt
  exact Nat.lt_of_lt_of_le gt (up 9 12 (by decide))

/-- No omitted order test, even on a subinterval touching a dyadic wall. -/
theorem guard {P A D₀ F a D t h : Nat} (hp : 2 ≤ P)
    (margin : P*P*(F*F) ≤ A*A*D₀) (box : inBox A D₀ F a D t)
    (eq : t*h = 1+a*a*D) : t < h := by
  obtain ⟨ha,_,hd,_,_,ht⟩ := box
  have k := Nat.mul_le_mul_right (F*F) (Nat.mul_self_le_mul_self hp)
  have bound := Nat.mul_le_mul (Nat.mul_self_le_mul_self ha) hd
  have u := Nat.mul_self_le_mul_self (Nat.le_of_lt ht)
  rw [show 2*F*(2*F) = 2*2*(F*F) by grind] at u
  have lt : t*t < t*h := by omega
  exact Nat.lt_of_mul_lt_mul_left lt

theorem keep_all {P A D₀ F : Nat} (hp : 2 ≤ P)
    (margin : P*P*(F*F) ≤ A*A*D₀) (xs : List (Nat × Nat × Nat × Nat))
    (admissible : ∀ r ∈ xs, inBox A D₀ F r.1 r.2.1 r.2.2.1 ∧
        r.2.2.1*r.2.2.2 = 1+r.1*r.1*r.2.1) :
    (xs.filter fun r => decide (r.2.2.1 = min r.2.2.1 r.2.2.2)) = xs := by
  apply List.filter_eq_self.mpr
  intro r hr
  have h := admissible r hr
  exact decide_eq_true (Nat.min_eq_left (Nat.le_of_lt (guard hp margin h.1 h.2))).symm

#print axioms old_range
#print axioms empty_box
#print axioms guard
#print axioms keep_all
end Egyptian.OrderGuard
