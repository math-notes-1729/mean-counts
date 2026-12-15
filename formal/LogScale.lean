import CellAccuracy
import IntegralLog

namespace Egyptian.IntegralLog
open Egyptian.Enclosures Egyptian.Harmonic Egyptian.Dyadic Egyptian.Fourth
set_option maxHeartbeats 1700000

theorem left_mono {a b : Nat} (h : a ≤ b) (j : Nat) : left a j ≤ left b j := by
  have le : width a j ≤ width b j := Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _)
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
  have p := size_pos j
  have t : 0 ≤ mass (size j+width a j) d recp :=
    sum_nonneg (fun i l _ => Rat.le_of_lt (positive i (by omega)))
  unfold left hsum
  rw [e,join]
  grind

theorem left_pow (n j : Nat) :
    left (2^(n+1)) j = left (2^n) j + block (2^(j+n+1)) := by
  have e : size j + width (2^n) j = 2^(j+n+1) := by
    rw [width, size,show j+n+1=j+1+n by omega,Nat.pow_add 2 (j+1) n]
    have p := Nat.pow_pos (n := n) (by decide : 0 < 2)
    rw [Nat.mul_comm (2^(j+1)), Nat.add_comm,← Nat.succ_mul,
      Nat.succ_eq_add_one,Nat.sub_add_cancel p]
  have f : width (2^(n+1)) j = width (2^n) j+2^(j+n+1) := by
    rw [← e,width,width,Nat.pow_succ]
    have p := Nat.pow_pos (n := n) (by decide : 0 < 2)
    rw [show 2^n*2-1=(2^n-1)+(1+(2^n-1)) by omega]
    grind
  unfold left block hsum
  rw [f,join,e]

theorem left_bounds {k j Y : Nat} (pj : 2*k ≤ j) (py : 2*k ≤ Y) (n : Nat) :
    ↑n*logApprox 2 Y ≤ left (2^n) j ∧
    (↑k:Rat)*(left (2^n) j-↑n*logApprox 2 Y) ≤ ↑n := by
  induction n with
  | zero =>
    have z : left (2^0) j = 0 := by simp [left,width,hsum,empty]
    rw [z];grind
  | succ n ih =>
    have a := block_convergence k (j+n) Y (by omega) py
    rw [left_pow,Rat.natCast_add]
    grind

theorem scale_error {k j Y X : Nat} (pk : 2 ≤ k) (pj : 2*k ≤ j)
    (py : 2*k ≤ Y) (px : 2^(2*k) ≤ X) :
    Err ↑k (left X j) (↑(L X)*logApprox 2 Y) ↑(L X) := by
  have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) px)
  have lo := left_mono (Nat.log2_self_le ne) j
  have hi := left_mono (Nat.le_of_lt ((Nat.log2_lt ne).mp (Nat.lt_succ_self X.log2))) j
  have a := Rat.le_trans (left_bounds pj py X.log2).1 lo
  have b := (left_bounds pj py (L X)).2
  have e : (↑(L X):Rat) = ↑X.log2 + 1 := by simp [L]
  have g := Rat.mul_le_mul_of_nonneg_left hi (Rat.natCast_nonneg (a := k))
  have f := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a := k))
  have u := nonneg_bounds pk py
  have v := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans u.2.2.1 u.2.2.2)
    (Rat.natCast_nonneg (a := k))
  have d := Rat.natCast_le_natCast.mpr ((Nat.le_log2 ne).mpr px)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at d
  change (↑k:Rat)*left X j ≤ ↑k*left (2^(L X)) j at g
  constructor
  · grind
  · rw [e]
    clear b a lo hi g ne u e
    grind

#print axioms left_mono
#print axioms left_pow
#print axioms left_bounds
#print axioms scale_error
end Egyptian.IntegralLog
