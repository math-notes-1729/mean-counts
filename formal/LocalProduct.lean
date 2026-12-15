import EulerTail

/-! Matching the ordinary prime cutoff to the exact local cardinality
of V_k, including all prime powers. -/
namespace Egyptian.LocalProduct
open MeanDensity MeanDensity.Composite Egyptian.Harmonic Egyptian.Finite
open Egyptian.PrimeCut
set_option maxHeartbeats 2200000
variable {p N k b q : Nat}

theorem only (w : Place p N) (pr : prime q = true) (d : q ∣ N) : q = p := by
  have gt := FactorTree.big pr
  by_cases e : q ∣ p
  · have := w.prime q e
    omega
  obtain ⟨r,h⟩ := w.power
  have c := ((Split.cop pr p).mpr e).pow_right (r+1)
  rw [← h] at c
  exact False.elim ((Split.cop pr _).mp c d)

theorem same (w : Place p N) (ne : q ≠ p) :
    (prime q = true ∧ ¬ q ∣ k*N) ↔ (prime q = true ∧ ¬ q ∣ k) := by
  refine ⟨fun ⟨h,d⟩ => ⟨h,fun g => d (Nat.dvd_trans g (Nat.dvd_mul_right _ _))⟩,?_⟩
  exact fun ⟨h,d⟩ => ⟨h,fun g => ne (only w h (((Split.cop h k).mpr d).dvd_of_dvd_mul_left g))⟩

theorem remove (w : Place p N) (co : Nat.Coprime k N) (b : Nat) :
    product k b = product (k*N) b * (if p ≤ b then 1-recp p*recp p else 1) := by
  have hp := w.gt
  induction b with
  | zero => rw [start,start,ite_eq_right (by omega),Rat.one_mul]
  | succ b ih =>
    rw [step k,step (k*N)]
    by_cases eq : b+1=p
    · have pr : prime p = true := (prime_spec _).mpr ⟨hp,w.prime⟩
      have d : ¬p ∣ k := (Split.cop pr k).mp (Nat.Coprime.coprime_dvd_left w.divides co.symm)
      have e : p ∣ k*N := Nat.dvd_trans w.divides (Nat.dvd_mul_left _ _)
      rw [ite_eq_right (by omega),Rat.mul_one] at ih
      rw [eq,ite_eq_left ⟨pr,d⟩,ite_eq_right (fun h => h.2 e),ite_eq_left (Nat.le_refl _),ih,Rat.mul_comm]
    · have e := same (k:=k) w eq
      have l : p ≤ b+1 ↔ p ≤ b := by omega
      simp only [e,l,ih]
      split <;> grind

theorem local_factor (w : Place p N) :
    (↑(N*(N^2-(N/p)^2)) : Rat) = ↑(N^3)*(1-recp p*recp p) := by
  have hp := w.gt
  have inv := inverse p (by omega)
  have d : (↑p:Rat)*↑(N/p)=↑N := by
    rw [← Rat.natCast_mul,Nat.mul_div_cancel' w.divides]
  have x : (↑(N/p):Rat) = ↑N*recp p := by grind
  have s := Nat.div_le_self N p
  have u := Nat.mul_le_mul s s
  rw [Nat.pow_two,Nat.pow_two,show N^3=N*N*N by grind]
  have t := congrArg (fun r : Nat => (r:Rat)) (Nat.sub_add_cancel u)
  rw [Rat.natCast_add,Rat.natCast_mul (N/p),Rat.natCast_mul N] at t
  rw [Rat.natCast_mul,Rat.natCast_mul (N*N),Rat.natCast_mul N]
  grind

theorem cardinal (f : Factors N) (h : N ≤ b) :
    ∀ k, Nat.Coprime k N →
    (↑(boxWeight f):Rat)*product (k*N) b = ↑(N^3)*product k b := by
  induction f with
  | one => intro k _;simp [boxWeight]
  | power p N w =>
    intro k co
    have d := Nat.le_trans (Nat.le_of_dvd (place_pos w) w.divides) h
    have u := remove w co b
    rw [ite_eq_left d] at u
    rw [boxWeight,local_factor w,u]
    grind
  | @join A B a c co ia ic =>
    intro k p
    have i := ia (Nat.le_trans (Nat.le_mul_of_pos_right _ c.pos) h) k
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right _ _) p)
    have t := ic (Nat.le_trans (Nat.le_mul_of_pos_left _ a.pos) h) (k*A)
      (Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) p,co⟩)
    rw [boxWeight,← Nat.mul_assoc,Nat.mul_pow,Rat.natCast_mul,Rat.natCast_mul]
    rw [Rat.mul_assoc,t]
    grind

#print axioms remove
#print axioms local_factor
#print axioms cardinal
end Egyptian.LocalProduct
