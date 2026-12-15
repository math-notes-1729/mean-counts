import BandMean
import SmoothTail

/-! A bound on the actual number selected in the box, with no residual arithmetic sums. -/
namespace Egyptian.SmoothMean
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p q s z d b X : Nat}

open Egyptian.BandPair (geometric)
open Egyptian.BandStep (expand)

def span : Nat → Nat → Nat
  | _, 0 => 0
  | k, m+1 => 256*k + span (1024*k) m

theorem span_size (k m : Nat) : span k m + k ≤ 1024^m * k := by
  induction m generalizing k with
  | zero => simp [span]
  | succ m ih =>
    have a := ih (1024*k)
    rw [span,Nat.pow_succ,Nat.mul_assoc]
    omega

theorem expand_eq (b k m : Nat) :
    expand (2^b) (geometric 256 1024 k m) = 2^(b+span k m) := by
  induction m generalizing b k with
  | zero => rfl
  | succ m ih =>
    rw [geometric,expand,← Nat.pow_add,ih,span,Nat.add_assoc]

theorem discounted {k : Nat} (pk : 0 < k) (b z m : Nat) :
    S (smooth (2^b) z) (factor (geometric 256 1024 k m)) ≤
      (5/6:Rat)^m * ↑(b + 1024^m*k + 1:Nat) := by
  have a := bands pk (2^b) z m
  rw [expand_eq] at a
  apply Rat.le_trans a
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (by decide +kernel))
  apply Rat.le_trans (BalancedMoment.harmonic (b+span k m))
  have w := span_size k m
  exact Rat.natCast_le_natCast.mpr (by omega)

def mainTerm (i j s n k m C : Nat) : Rat :=
  ↑(2^60:Nat)*(↑(6*2^i*2^j:Nat)*(↑C:Rat)^(2^63)*
    ((5/6:Rat)^m*↑(s*n+1024^m*k+1:Nat)))

def errorSquare (i j s n : Nat) : Rat :=
  (↑(2*2^i*2^j:Nat) * ((32/33:Rat)^n*(4*↑(16*s+1:Nat))))*
    (↑(2^60:Nat)*(↑(6*2^i*2^j:Nat)*(↑((i+j)/4+1):Rat)^(2^63)))

theorem box {i j w k C : Nat} (m n : Nat) {f : Nat → Nat → Nat → Bool}
    (large : 20 ≤ i+j) (hs : 0 < s) (pk : 0 < k) (width : w ≤ k)
    (hz : s*n+s ≤ j) (room : s*n+(i+j)/4 ≤ max i j)
    (size : 2*(s+(i+j)/4+1) ≤ s*C)
    (hw : ∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j → narrow w (selected f a D)) :
    ∃ err : Nat, (↑(BalancedPacket.mass f i j):Rat) ≤ mainTerm i j s n k m C + ↑err ∧
      (↑err:Rat)^2 ≤ errorSquare i j s n := by
  have sep := BandPair.geometric_sparse (by decide : 1 ≤ 256)
    (by decide : 256+1 ≤ 1024) width m
  have le : 2^(s*n) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have a : 2^(s*n)*2^s ≤ 2^j := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hz
  have b : 2^(s*n)*2^((i+j)/4) ≤ max (2^i) (2^j) := by
    rw [← Nat.pow_add]
    rcases Nat.le_total i j with h|h
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_max_right _ _)
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_max_left _ _)
  obtain ⟨e,x,y⟩ := window_estimate large sep (Nat.pow_pos (by decide)) le a b hw
  refine ⟨e,Rat.le_trans x (Rat.add_le_add_right.mpr ?_),Rat.le_trans y ?_⟩
  · unfold mainTerm
    apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
    have h := RoughMean.bounded hs size 63
    have pos := BandStep.positive (xs:=smooth (2^(s*n)) (2^s)) (fun _ hd => (smooth_iff.mp hd).1)
      (geometric 256 1024 k m)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg) pos)
    exact Rat.mul_le_mul_of_nonneg_left (discounted pk _ _ _)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg Rat.natCast_nonneg))
  · unfold errorSquare
    exact Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (tail_bound hs n) Rat.natCast_nonneg)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.pow_nonneg Rat.natCast_nonneg)))

#print axioms span_size
#print axioms expand_eq
#print axioms discounted
#print axioms box
end Egyptian.SmoothMean
