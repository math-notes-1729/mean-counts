import LogBudget
import PrimeMass

/-! Choose all integer scales for a dyadic window. -/
namespace Egyptian.WindowScale
open Egyptian.LogBlocks
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {N J C R i j s k w : Nat}

def step (N J : Nat) := N / J^14
def first (J : Nat) := 2^(J/2)
def bound (C J : Nat) := 4*(C+2)*J^14

theorem positive (h : Budget C R N J) : 0 < step N J :=
  Nat.div_pos h.denom (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1000) h.big))

theorem below (N J : Nat) : step N J * J^14 ≤ N := by
  rw [step,Nat.mul_comm]
  exact Nat.mul_div_le _ _

theorem height (h : Budget C R N J) :
    step N J * J^2 + 1024^(J/40)*first J + 1 ≤ 3*N := by
  have pj : 0 < J := Nat.lt_of_lt_of_le (by decide : 0 < 1000) h.big
  have pn := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h.lo
  have r : step N J * J^2 ≤ N := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pj (by decide : 2 ≤ 14))) (below N J)
  have b : 1024^(J/40)*first J ≤ N := by
    rw [first,show (1024:Nat) = 2^10 by decide,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (band_height J)) h.lo
  omega

theorem width (h : Budget C R N J) (t : 16*w^2 ≤ N) : w ≤ first J := by
  apply LogSaving.reflect (show 0 < 2 by decide)
  apply width_exponent
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (log_width J)
  rw [first,← Nat.pow_mul,Nat.mul_comm (J/2),Nat.mul_comm (2^4),← Nat.pow_add]
  exact Nat.le_trans t (Nat.le_trans (Nat.le_of_lt h.hi) a)

theorem fit (h : Budget C R N J) (side : N ≤ min i j * J^11) :
    20 ≤ i+j ∧ step N J * J^2 + step N J ≤ j ∧
      step N J * J^2 + (i+j)/4 ≤ max i j := by
  have u := h.big
  have b : 4 ≤ J^2 := Nat.le_trans (by omega : 4 ≤ J)
    (Nat.le_self_pow (by decide : 2 ≠ 0) J)
  have a : 2*(J^2 + 1) ≤ J^3 := by
    rw [show J^3=J*J^2 from Nat.pow_succ']
    exact Nat.le_trans (base_slack b) (Nat.mul_le_mul_right _ (by omega))
  have p : 0 < J := by omega
  have e : step N J * J^3 ≤ min i j := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=11) p)
    rw [Nat.mul_assoc,← Nat.pow_add]
    exact Nat.le_trans (below N J) side
  have m := Nat.le_trans (Nat.mul_le_mul_left (step N J) a) e
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_one] at m
  have r := Nat.le_mul_of_pos_left (J^2) (positive h)
  have t : 10 ≤ step N J * J^2 := Nat.le_trans (by omega : 10 ≤ J)
    (Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) J) r)
  exact ⟨large_box t (by omega),by omega,enough_room (by omega)⟩

theorem rough_scale (h : Budget C R N J) (scale : i+j ≤ C*N) :
    2*(step N J+(i+j)/4+1) ≤ step N J * bound C J := by
  have pn := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h.lo
  have pj : 0 < J := Nat.lt_of_lt_of_le (by decide : 0 < 1000) h.big
  have d : N ≤ 2*step N J * J^14 := SmoothMean.floor_bound (Nat.pow_pos pj) h.denom
  have v : step N J ≤ N := Nat.div_le_self _ _
  have f : step N J+(i+j)/4+1 ≤ (C+2)*N := by rw [Nat.add_mul];omega
  have g := Nat.le_trans f (Nat.mul_le_mul_left _ d)
  rw [bound, show step N J*(4*(C+2)*J^14)=2*((C+2)*(2*step N J*J^14)) by grind]
  exact Nat.mul_le_mul_left 2 g

#print axioms positive
#print axioms below
#print axioms height
#print axioms width
#print axioms fit
#print axioms rough_scale
end Egyptian.WindowScale
