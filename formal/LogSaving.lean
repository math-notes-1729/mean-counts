import Dyadic

/-! From a power margin to arbitrary fixed logarithmic savings.
L is the existing binary logarithmic scale 1+floor(log₂ X). -/
namespace Egyptian.LogSaving
open Egyptian.Dyadic
set_option maxHeartbeats 2000000
variable {i j X P B c : Nat}

theorem square (h : 4 ≤ j) : j*j ≤ 2^j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => decide
  | succ j ih =>
    have y : 2*(4+j)+1 ≤ (4+j)*(4+j) := by
      have := Nat.zero_le (j*j)
      grind
    rw [← Nat.add_assoc,Nat.pow_succ]
    grind

def threshold (a : Nat) := 2^(2^(2*a+4))

theorem power {a : Nat} (h : threshold a ≤ X) : (L X)^a ≤ X := by
  have px : 0 < X := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h
  have y := (Nat.le_log2 (Nat.ne_of_gt px)).mpr (show 2^(2^(2*a+4)) ≤ X from h)
  have p : 0 < X.log2 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) y
  let j := X.log2.log2
  have b : 2*a+4 ≤ j := (Nat.le_log2 (Nat.ne_of_gt p)).mpr y
  have low : 2^j ≤ X.log2 := (Nat.le_log2 (Nat.ne_of_gt p)).mp (Nat.le_refl _)
  have up : L X ≤ 2^(j+1) := Nat.lt_log2_self
  have z : (j+1)*a ≤ X.log2 := by
    have t := Nat.mul_le_mul_left j (show 2*a ≤ j by omega)
    have g := Nat.mul_le_mul_right a (show 1 ≤ j by omega)
    have w := square (show 4 ≤ j by omega)
    grind
  have v := Nat.pow_le_pow_left up a
  rw [← Nat.pow_mul] at v
  exact Nat.le_trans v (Nat.le_trans (Nat.pow_le_pow_right (by decide) z)
    ((Nat.le_log2 (Nat.ne_of_gt px)).mp (Nat.le_refl _)))

theorem reflect {u v n : Nat} (pn : 0 < n) (h : u^n ≤ v^n) : u ≤ v :=
  Nat.le_of_not_lt (fun g => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left g (Nat.ne_of_gt pn)))

theorem admissible (pc : 0 < c) (h : X ≤ P^c) (bp : P < (B+1)^4)
    (large : threshold (i*4*c) ≤ X) : (L X)^i ≤ B := by
  have u := Nat.le_trans (power large) h
  rw [Nat.pow_mul,Nat.pow_mul] at u
  have v := (Nat.pow_lt_pow_iff_left (show 4 ≠ 0 by decide)).mp
    (Nat.lt_of_le_of_lt (reflect pc u) bp)
  omega

theorem both {J N : Nat} (pc : 0 < c) (h : X ≤ P^c) (bp : P < (B+1)^4)
    (large : threshold (max J N * 4 * c) ≤ X) :
    (L X)^J ≤ B ∧ (L X)^N ≤ B := by
  have g := admissible pc h bp large
  have p : 0 < L X := Nat.succ_pos _
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right p (Nat.le_max_left _ _)) g,
    Nat.le_trans (Nat.pow_le_pow_right p (Nat.le_max_right _ _)) g⟩

#print axioms square
#print axioms power
#print axioms admissible
#print axioms both
end Egyptian.LogSaving
