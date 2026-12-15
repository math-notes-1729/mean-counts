import DivisorAverage
import PrimeMesh

/-! A logarithmic upper bound for q/phi(q) without an analytic input.
Peel off the greatest prime, retaining the index for a repeated prime. -/
namespace Egyptian.PrimeTotient
open Egyptian.PrimeMesh Egyptian.PrimeTransfer Egyptian.Finite
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rows (m n : Nat) := (List.range' 0 n).filter fun i => decide (Nat.gcd i m = 1)

theorem mem_rows {m n i : Nat} : i ∈ rows m n ↔ i < n ∧ Nat.Coprime i m := by
  simp [rows,List.mem_range'_1,Nat.coprime_iff_gcd_eq_one]

theorem period (m p : Nat) : (rows m (p*m)).length = p*phi m := by
  have eq : (rows m m).length = phi m := by
    apply eq_len ((List.nodup_range' 1).filter _) (List.nodup_range.filter _)
    intro i
    simp
  rw [← eq,Nat.mul_comm p m]
  unfold rows
  rw [← Intervals.count,← Intervals.count,Intervals.count_eq,Intervals.count_eq]
  apply Intervals.complete
  intro x
  simp [Nat.gcd_comm (x+m),Nat.gcd_add_self_right,Nat.gcd_comm m x]

theorem peel {m p : Nat} (ph : prime p = true) :
    p*phi m ≤ phi (p*m) + (if p ∣ m then 0 else phi m) := by
  let extra := if p ∣ m then [] else (units m).map (fun k => p*k)
  have ext : extra.length = (if p ∣ m then 0 else phi m) := by
    unfold extra phi
    split <;> simp
  have sub : rows m (p*m) ⊆ units (p*m) ++ extra := by
    intro i hi
    obtain ⟨lt,c⟩ := mem_rows.mp hi
    rw [List.mem_append]
    by_cases h : p ∣ i
    · right
      have pm : ¬p ∣ m := by
        intro d
        have g := Nat.dvd_gcd h d
        rw [c.gcd_eq_one] at g
        have := Nat.dvd_one.mp g
        have := ((prime_spec p).mp ph).1
        omega
      obtain ⟨k,rfl⟩ := h
      unfold extra
      rw [ite_eq_right pm]
      apply List.mem_map.mpr
      refine ⟨k,?_,rfl⟩
      simp only [units,List.mem_filter,List.mem_range,decide_eq_true_eq]
      exact ⟨Nat.lt_of_mul_lt_mul_left lt,(Nat.coprime_mul_iff_left.mp c).2.gcd_eq_one⟩
    · left
      simp only [units,List.mem_filter,List.mem_range,decide_eq_true_eq]
      exact ⟨lt,(Nat.coprime_mul_iff_right.mpr ⟨((Split.cop ph i).mpr h).symm,c⟩).gcd_eq_one⟩
  have nd : (rows m (p*m)).Nodup := (List.nodup_range' 1).filter _
  have a := nd.length_le_of_subset sub
  rw [period,List.length_append,ext] at a
  exact a

private theorem largest (P : Nat → Prop) (n : Nat) (e : ∃ i, i ≤ n ∧ P i) :
    ∃ p, P p ∧ ∀ i, i ≤ n → P i → i ≤ p := by
  induction n with
  | zero =>
    obtain ⟨i,_,h⟩ := e
    exact ⟨i,h,by intros;omega⟩
  | succ n ih =>
    by_cases b : P (n+1)
    · exact ⟨n+1,b,fun _ h _ => h⟩
    have l (i) (u : i ≤ n+1) (v : P i) : i ≤ n := by
      have : i ≠ n+1 := fun h => b (h ▸ v)
      omega
    obtain ⟨i,u,v⟩ := e
    obtain ⟨p,h,g⟩ := ih ⟨i,l i u v,v⟩
    exact ⟨p,h,fun j s t => g j (l j s t) t⟩

theorem scale (q : Nat) (hq : 0 < q) :
    ∃ t, 2^t ≤ q ∧ q ≤ (t+1)*phi q ∧
      ∀ b : Nat, 1 ≤ b → (∀ p, prime p = true → p ∣ q → p ≤ b) → t+1 ≤ b := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases e : q = 1
    · subst q
      exact ⟨0,by decide,by decide +kernel,fun _ h _ => h⟩
    obtain ⟨u,v,w⟩ := Selberg.factor_prime q (by omega)
    obtain ⟨p,⟨pr,div⟩,g⟩ := largest (fun i => prime i = true ∧ i ∣ q)
      q ⟨u,Nat.le_of_dvd hq w,v,w⟩
    obtain ⟨m,rfl⟩ := div
    have gt := ((prime_spec p).mp pr).1
    have pm : 0 < m := Nat.pos_of_mul_pos_left hq
    have lt : m < p*m := by
      have := Nat.mul_le_mul_right m gt
      omega
    obtain ⟨t,h,z,bound⟩ := ih m lt pm
    have a := peel (m:=m) pr
    have qd : ∀ i, i ∣ m → i ∣ p*m := fun _ hi => Nat.dvd_mul_left_of_dvd hi p
    by_cases d : p ∣ m
    · rw [ite_eq_left d,Nat.add_zero] at a
      refine ⟨t,Nat.le_trans h (Nat.le_of_lt lt),?_,?_⟩
      · exact Nat.le_trans (Nat.mul_le_mul_left p z) (by
          rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ a)
      · exact fun b hb r => bound b hb (fun i hi y => r i hi (qd i y))
    rw [ite_eq_right d] at a
    have k : t+1 ≤ p-1 := by
      apply bound _ (by omega)
      intro i pi di
      have u := g i (Nat.le_of_dvd hq (qd i di)) ⟨pi,qd i di⟩
      have : i ≠ p := fun eq => d (eq ▸ di)
      omega
    refine ⟨t+1,?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm];exact Nat.mul_le_mul gt h
    · have l := Nat.mul_le_mul_left p z
      have f := Nat.mul_le_mul_left (t+1+1) a
      have u := Nat.mul_le_mul_right (phi m) (show t+1+1 ≤ p by omega)
      grind
    · intro b _ r
      have := r p pr (Nat.dvd_mul_right _ _)
      omega

#print axioms period
#print axioms peel
#print axioms scale
end Egyptian.PrimeTotient
