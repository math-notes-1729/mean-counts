import LogScale
import PrimeMagnitude
import DarbouxWindow

/-! Mesh-independent comparison of natural logarithms with binary size. -/
namespace Egyptian.CommonLog
open Egyptian.IntegralLog Egyptian.Harmonic Egyptian.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {X n m y i j t : Nat}

theorem positive (n i : Nat) : 0 ≤ left n i := by
  have p := size_pos i
  exact sum_nonneg (fun r h _ => Rat.le_of_lt (Harmonic.positive _ (by omega)))

theorem doubling (hr : 0 < n) (t : Nat) :
    (↑t:Rat) ≤ 2 * hsum n (2^t*n-n) := by
  have z := PrimeMagnitude.blocks hr t
  let d := 2^t*n-n
  have a := (Harmonic.first n d recp).symm.trans (Harmonic.last n d recp)
  have b := decreasing hr (Nat.le_add_right n d)
  change (↑t:Rat) ≤ 2 * mass (n+1) d recp at z
  change (↑t:Rat) ≤ 2 * mass n d recp
  grind

theorem gap (py : 0 < y) (h : 2^t*y ≤ n) (i : Nat) :
    (↑t:Rat) ≤ 2*(left n i-left y i) := by
  have a := IntegralLog.left_mono h i
  have p := size_pos i
  have q := Nat.mul_pos py p
  have d := doubling q t
  have e : size i+width y i = y*size i := by
    rw [width,Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (size i) py
    omega
  have r : size i+width (2^t*y) i = 2^t*(y*size i) := by
    have u := Nat.mul_pos (Nat.pow_pos (n:=t) (by decide : 0 < 2)) py
    rw [width,Nat.sub_mul,Nat.one_mul,← Nat.mul_assoc]
    have := Nat.le_mul_of_pos_left (size i) u
    omega
  have w : width (2^t*y) i = width y i + (2^t*(y*size i)-y*size i) := by
    have u := Nat.le_mul_of_pos_left (y*size i) (Nat.pow_pos (n:=t) (by decide : 0 < 2))
    omega
  unfold left hsum at a d ⊢
  rw [w,join,e] at a
  grind

theorem lower (p : 0 < X) (i : Nat) : (↑X.log2:Rat) ≤ 2*left X i := by
  have a := gap (y:=1) (t:=X.log2) (by decide)
    (show 2^X.log2*1 ≤ X by simpa using Nat.log2_self_le (Nat.ne_of_gt p)) i
  have b := positive 1 i
  grind

theorem pow_bound (n i : Nat) : left (2^n) i ≤ ↑n := by
  induction n with
  | zero => simp [left,width,hsum,empty]
  | succ n ih =>
    have a := (DarbouxWindow.h_range (Nat.pow_pos (n:=i+n+1) (by decide : 0 < 2))
      (Nat.le_refl _)).2
    rw [left_pow,block,Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem upper (X i : Nat) : left X i ≤ ↑(L X) :=
  Rat.le_trans (IntegralLog.left_mono (Nat.le_of_lt Nat.lt_log2_self) i) (pow_bound _ _)

theorem binary (h : 2 ≤ X) (i : Nat) : (↑(L X):Rat) ≤ 4 * left X i := by
  have p : 0 < X := by omega
  have a := lower p i
  have b := (Nat.le_log2 (Nat.ne_of_gt p)).mpr (show 2^1 ≤ X by omega)
  have c := Rat.natCast_le_natCast.mpr (show L X ≤ 2*X.log2 by unfold L; omega)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at c
  grind

theorem mul_power (a b : Rat) (e : Nat) : (a*b)^e=a^e*b^e := by
  induction e with
  | zero => simp [Rat.pow_zero]
  | succ e ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ];grind

#print axioms mul_power
#print axioms positive
#print axioms doubling
#print axioms gap
#print axioms lower
#print axioms pow_bound
#print axioms upper
#print axioms binary
end Egyptian.CommonLog
