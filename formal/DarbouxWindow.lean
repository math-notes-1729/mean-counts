import IntegralLog
import Packing
import PeriodicMass

/-! Rational enclosures of the integral over [a,a+n].  No lower
bound is imposed on the length, which may be zero. -/
namespace Egyptian.DarbouxWindow
open Egyptian.Harmonic
set_option maxHeartbeats 1800000
variable {a n j m : Nat} {J : Rat}

def Inside (a n : Nat) (J : Rat) := hsum (a+1) n ≤ J ∧ J ≤ hsum a n
def upper (a n j : Nat) := hsum (a * 2^j) (n * 2^j)
def lower (a n j : Nat) := hsum (a * 2^j + 1) (n * 2^j)

theorem bracket (pa : 0 < a) (n : Nat) :
    Inside a n (hsum a n) ∧ hsum a n ≤ hsum (a+1) n + recp a := by
  have e := (first a n recp).symm.trans (last _ _ _)
  have z := positive (a+n) (by omega)
  have d := decreasing pa (Nat.le_add_right a n)
  unfold Inside hsum
  grind

theorem refine_mesh (pa : 0 < a) (n j : Nat) :
    upper a n (j+1) ≤ upper a n j ∧ lower a n j ≤ lower a n (j+1) := by
  unfold upper lower
  rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (a*2^j) 2,
    Nat.mul_comm (n*2^j) 2]
  exact IntegralLog.doubles (Nat.mul_pos pa (Nat.pow_pos (by decide))) _

theorem nest (pa : 0 < a) (n : Nat) (le : j ≤ m) :
    upper a n m ≤ upper a n j ∧ lower a n j ≤ lower a n m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ d ih =>
    exact ⟨Rat.le_trans (refine_mesh pa n (j+d)).1 ih.1,
      Rat.le_trans ih.2 (refine_mesh pa n (j+d)).2⟩

theorem enclose (pa : 0 < a) (n j : Nat) :
    Inside a n (upper a n j) ∧ Inside a n (lower a n j) ∧
     upper a n j - lower a n j ≤ recp (a*2^j) := by
  have h := nest pa n (Nat.zero_le j)
  simp only [upper,lower,Nat.pow_zero,Nat.mul_one] at h
  have z := bracket (Nat.mul_pos pa (Nat.pow_pos (show 0<2 by decide) (n:=j))) (n*2^j)
  unfold Inside upper lower
  unfold Inside at z
  grind

theorem h_range (pa : 0 < a) (len : n ≤ a) : 0 ≤ hsum a n ∧ hsum a n ≤ 1 := by
  refine ⟨sum_nonneg (by intro i si _;exact Rat.le_of_lt (positive _ (by omega))),?_⟩
  have e : mass a n recp ≤ mass a n (fun _ => recp a) :=
    Selberg.mono fun i hi => decreasing pa (List.mem_range'_1.mp hi).1
  have b : mass a n (fun _ => recp a) = recp a * ↑n := by
    clear e len
    induction n with
    | zero => simp [empty]
    | succ n ih => rw [last,ih,Rat.natCast_add];grind
  rw [b] at e
  have z := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr len)
    (Rat.le_of_lt (positive _ pa))
  rw [inverse _ pa] at z
  exact Rat.le_trans e z

theorem bounds (pa : 0 < a) (len : n ≤ a) (win : Inside a n J) :
    0 ≤ J ∧ J ≤ 1 ∧ hsum a n ≤ J + recp a := by
  have z := h_range (a:=a+1) (n:=n) (by omega) (by omega)
  have e := h_range pa len
  have f := bracket pa n
  unfold Inside at win
  grind

#print axioms bracket
#print axioms refine_mesh
#print axioms enclose
#print axioms bounds
end Egyptian.DarbouxWindow
