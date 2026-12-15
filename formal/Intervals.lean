import Std

/-! Complete-period contribution and explicit endpoint loss for
any nonnegative integral periodic weight on an integer interval. -/
namespace Egyptian.Intervals

def S (w : Nat → Nat) (s H : Nat) := ((List.range' s H).map w).sum

theorem join (w : Nat → Nat) (s a b : Nat) : S w s (a+b) = S w s a + S w (s+a) b := by
  simp only [S,← List.range'_append_1,List.map_append,List.sum_append]

theorem rotate {w : Nat → Nat} {M : Nat} (e : ∀ x, w (x+M) = w x) (s : Nat) :
    S w s M = S w 0 M := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h : w s + S w (s+1) M = S w s M + w (s+M) := by
      calc
        _ = S w s (M+1) := by
          simp only [S,List.range'_succ,List.map_cons,List.sum_cons]
        _ = _ := by
          simp only [S,List.range'_1_concat,List.map_append,List.sum_append,List.map_singleton,
            List.sum_singleton]
    rw [e,ih] at h
    omega

theorem complete {w : Nat → Nat} {M : Nat} (e : ∀ x, w (x+M) = w x) (s k : Nat) :
    S w s (M*k) = k*S w 0 M := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [Nat.mul_succ,join,ih,rotate e (s+M*k),Nat.succ_mul]

theorem interval {w : Nat → Nat} {M : Nat} (positive : 0 < M)
    (e : ∀ x, w (x+M) = w x) (s H : Nat) :
    let R := S w 0 M
    H/M*R ≤ S w s H ∧ S w s H ≤ (H/M+1)*R ∧
    M*S w s H ≤ H*R + M*R ∧ H*R ≤ M*S w s H + M*R := by
  have mono (a b : Nat) (h : a ≤ b) : S w s a ≤ S w s b := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [join]
    omega
  have l := mono _ _ (Nat.mul_div_le H M)
  have u := mono _ _ (Nat.le_of_lt (Nat.lt_mul_div_succ H positive))
  rw [complete e] at l u
  have a := Nat.mul_le_mul_left M l
  have b := Nat.mul_le_mul_left M u
  have c := Nat.mul_le_mul_right (S w 0 M) (Nat.mul_div_le H M)
  have d := Nat.mul_le_mul_right (S w 0 M) (Nat.le_of_lt (Nat.lt_mul_div_succ H positive))
  dsimp only
  grind

def count (P : Nat → Bool) (s H : Nat) := ((List.range' s H).filter P).length
theorem count_eq (P : Nat → Bool) (s H : Nat) :
    count P s H = S (fun i => if P i then 1 else 0) s H := by
  unfold count S
  induction List.range' s H with
  | nil => rfl
  | cons i l ih => cases h : P i <;> simp [h,ih,Nat.add_comm]

theorem residue_test (M : Nat) (hm : 0 < M) (ok : Nat → Bool) (s H : Nat) :
    let P := fun x => ok (x%M)
    let R := count P 0 M
    H/M*R ≤ count P s H ∧ count P s H ≤ (H/M+1)*R ∧
    M*count P s H ≤ H*R + M*R ∧ H*R ≤ M*count P s H + M*R := by
  dsimp only
  rw [count_eq,count_eq]
  exact interval hm (fun x => by rw [Nat.add_mod_right]) s H

#print axioms rotate
#print axioms complete
#print axioms interval
#print axioms count_eq
#print axioms residue_test
end Egyptian.Intervals
