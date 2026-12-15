import WindowSizes
import WindowBound

/-! Short divisor windows with an actual saving of 1/1000 in the binary scale. -/
namespace Egyptian.WindowScale
open Egyptian.LogBlocks
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {N J C R i j s k w : Nat}

open Egyptian.BalancedPacket (selected narrow)
set_option exponentiation.threshold 1100

theorem main_as_nat (i j s n k m D R : Nat) :
    (↑(2^60:Nat)*(↑(6*2^i*2^j:Nat)*(↑D:Rat)^R*
      ((5/6:Rat)^m*↑(s*n+1024^m*k+1:Nat)))) =
      ↑(mainCost i j s n k m D R)*(5/6:Rat)^m := by
  unfold mainCost
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  grind

theorem tail_as_nat (i j s n R : Nat) :
    (↑(2*2^i*2^j:Nat) * ((32/33:Rat)^n*(4*↑(16*s+1:Nat))))*
      (↑(2^60:Nat)*(↑(6*2^i*2^j:Nat)*(↑((i+j)/4+1):Rat)^R)) =
      ↑(tailCost i j s R)*(32/33:Rat)^n := by
  unfold tailCost
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  grind

theorem saving {f : Nat → Nat → Nat → Bool}
    (h : Budget C (2^63) N J)
    (scale : i+j ≤ C*N) (side : N ≤ min i j * J^11) (short : 16*w^2 ≤ N)
    (hw : ∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j → narrow w (selected f a D)) :
    (BalancedPacket.mass f i j)^1000 ≤ (2*volume i j)^1000*N^999 := by
  obtain ⟨l,t,r⟩ := fit h side
  obtain ⟨e,u,v⟩ := SmoothMean.box (J/40) (J^2) l (positive h)
    (show 0 < first J from Nat.pow_pos (by decide)) (width h short) t r (rough_scale h scale) hw
  unfold SmoothMean.mainTerm at u
  unfold SmoothMean.errorSquare at v
  generalize 2^63 = K at h u v
  rw [main_as_nat] at u
  rw [tail_as_nat] at v
  exact finish h (main_size h i j) (tail_size h scale) u v

theorem short_windows (C : Nat) : ∃ M, ∀ N ≥ M, ∀ i j w : Nat, ∀ f : Nat → Nat → Nat → Bool,
    i+j ≤ C*N → N ≤ min i j * N.log2^11 → 16*w^2 ≤ N →
    (∀ a D, 2^i ≤ a → a < 2*2^i → 2^j ≤ D → D < 2*2^j → narrow w (selected f a D)) →
    (BalancedPacket.mass f i j)^1000 ≤ (2*(2^i*2^j))^1000*N^999 := by
  obtain ⟨M,hM⟩ := eventual C (2^63)
  exact ⟨M,fun N h _ _ _ _ a b c d => saving (hM N h) a b c d⟩

#print axioms main_as_nat
#print axioms tail_as_nat
#print axioms saving
#print axioms short_windows
end Egyptian.WindowScale
