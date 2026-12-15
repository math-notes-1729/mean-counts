import CommonLog
import WindowMean

/-! Darboux comparisons for natural logs, including log(log X). -/
namespace Egyptian.LogReadings
open Egyptian.IntegralLog Egyptian.Harmonic Egyptian.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {X n m y i j t : Nat}

theorem lower_pow (px : 0 < X) (i : Nat) : (↑X.log2:Rat) ≤ 2*right X i := by
  have a := PrimeMagnitude.blocks (size_pos i) X.log2
  have b := Nat.mul_le_mul_right (size i) (Nat.log2_self_le (Nat.ne_of_gt px))
  have u : 2^X.log2*size i-size i ≤ width X i := by
    rw [width,Nat.sub_mul,Nat.one_mul];omega
  exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left
    (WindowMean.widen (Nat.succ_pos _) u) (by decide +kernel))

theorem binary (h : 2 ≤ X) (i : Nat) : (↑(L X):Rat) ≤ 4*right X i := by
  have p : 0 < X := by omega
  have a := lower_pow p i
  have b := (Nat.le_log2 (Nat.ne_of_gt p)).mpr (show 2^1 ≤ X by omega)
  have c := Rat.natCast_le_natCast.mpr (show L X ≤ 2*X.log2 by unfold L; omega)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at c
  grind

def gridEnd (X i : Nat) := ((left X i * ↑(size i)).ceil).toNat
def upperLogLog (X i : Nat) := hsum (size i) (gridEnd X i - size i)

theorem cover_log (X i : Nat) :
    left X i * ↑(size i) ≤ (↑(gridEnd X i):Rat) ∧ gridEnd X i ≤ L X * size i := by
  let y := left X i * ↑(size i)
  have b := Rat.mul_nonneg (CommonLog.positive X i) (Rat.natCast_nonneg (a:=size i))
  have p : 0 ≤ y.ceil := by
    have v := Rat.le_ceil (x:=y)
    have z : (0:Rat) ≤ ↑y.ceil := Rat.le_trans b v
    exact Rat.intCast_le_intCast.mp (by simpa using z : ((↑(0:Int)):Rat) ≤ ↑y.ceil)
  have n : (↑y.ceil.toNat:Rat) = ↑y.ceil := by
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg p]
  change y ≤ ↑y.ceil.toNat ∧ y.ceil.toNat ≤ _
  rw [n]
  refine ⟨Rat.le_ceil,?_⟩
  have u : y.ceil ≤ ↑(L X * size i) := by
    apply Rat.ceil_le_iff.mpr
    simpa only [Rat.intCast_natCast,Rat.natCast_mul] using
      Rat.mul_le_mul_of_nonneg_right (CommonLog.upper X i) (Rat.natCast_nonneg (a:=size i))
  omega

theorem outer (X i : Nat) : 0 ≤ upperLogLog X i ∧ upperLogLog X i ≤ ↑(L (L X)) := by
  have p := size_pos i
  have u : gridEnd X i-size i ≤ width (L X) i := by
    have a := (cover_log X i).2
    rw [width,Nat.sub_mul,Nat.one_mul]
    omega
  exact ⟨sum_nonneg (fun _ h _ => Rat.le_of_lt (Harmonic.positive _ (by omega))),
    Rat.le_trans (WindowMean.widen p u) (CommonLog.upper _ _)⟩

theorem side {A : Nat} (x : 2 ≤ X) (a : 2 ≤ A) (h : 8192 ≤ (L X).log2)
    (cmp : right X i ≤ left A i * (upperLogLog X i)^10) :
    L X ≤ A.log2 * (L X).log2^11 := by
  have v := Harmonic.power_mono (outer X i).1 (outer X i).2 10
  have b := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left v (CommonLog.positive A i))
    (Rat.mul_le_mul_of_nonneg_right (CommonLog.upper A i)
      (Rat.pow_nonneg Rat.natCast_nonneg))
  have t := Rat.le_trans (binary x i)
    (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans cmp b) (by decide +kernel))
  have l : L X ≤ 4 * (L A * (L (L X))^10) := by
    apply Rat.natCast_le_natCast.mp
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow] using t
  have ap := (Nat.le_log2 (show A ≠ 0 by omega)).mpr (show 2^1 ≤ A by omega)
  have g := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (show L A ≤ 2*A.log2 by unfold L;omega)
    (Nat.pow_le_pow_left (show L (L X) ≤ 2*(L X).log2 by change (L X).log2+1 ≤ _; omega) 10))
  apply Nat.le_trans (Nat.le_trans l g)
  rw [Nat.mul_pow,Nat.pow_succ _ 10]
  have r := Nat.mul_le_mul_left (A.log2 * (L X).log2^10) h
  exact Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.le_trans r (Nat.le_of_eq (by grind)))

/-- A lower reading at d minus an upper one at e. -/
def close (X W d e i : Nat) : Prop :=
  right d i ≤ left e i ∨ (right d i-left e i)^3 ≤ ↑W * left X i

theorem ratio {W w d e : Nat} (pe : 0 < e) (hw : 4 ≤ w) (large : 64*W*L X < w^3)
    (h : close X W d e i) : d ≤ 2^w*e := by
  apply Nat.le_of_not_lt
  intro bad
  have a := CommonLog.gap pe (Nat.le_of_lt bad) i
  have b := (bracket d i).2
  have p := size_pos i
  have bound : recp (size i) ≤ 1 := by
    have t := decreasing (by decide : 0 < 1) p
    exact Rat.le_trans t (by decide +kernel)
  have u : (4:Rat) ≤ ↑w := by simpa using Rat.natCast_le_natCast.mpr hw
  have v : (↑w:Rat) ≤ 4*(right d i-left e i) := by grind
  have c := Harmonic.power_mono Rat.natCast_nonneg v 3
  rw [CommonLog.mul_power,← Rat.natCast_pow,show (4:Rat)^3=64 by decide +kernel] at c
  have f : (right d i-left e i)^3 ≤ ↑W * left X i := by
    rcases h with g|g
    · grind
    · exact g
  have q := Rat.mul_le_mul_of_nonneg_left (CommonLog.upper X i) (Rat.natCast_nonneg (a:=W))
  have z : w^3 ≤ 64*W*L X := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  omega

theorem scale {C A B : Nat} (a : 2 ≤ A) (b : 2 ≤ B)  
    (h : right A i + right B i ≤ ↑C * left X i) :
    A.log2+1+(B.log2+1) ≤ (2*C+2)*L X := by
  have u := lower_pow (show 0 < A by omega) i
  have v := lower_pow (show 0 < B by omega) i
  have t := Rat.mul_le_mul_of_nonneg_left (CommonLog.upper X i) (Rat.natCast_nonneg (a:=C))
  have p : (1:Rat) ≤ ↑(L X) := by
    simpa using Rat.natCast_le_natCast.mpr (show 1 ≤ L X from Nat.succ_pos _)
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  grind

#print axioms lower_pow
#print axioms binary
#print axioms cover_log
#print axioms outer
#print axioms side
#print axioms ratio
#print axioms scale
end Egyptian.LogReadings
