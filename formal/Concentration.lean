import ChargeMean
import BandMultiplier

/-! Application to reciprocal weights, with the same parameters as BandStep. -/
namespace Egyptian.SmoothMean
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p q s z d b X : Nat}

theorem inv_mul (pp : 0 < p) (r : Nat) : (↑p:Rat)*inv (p*r) = inv r := by
  unfold inv
  rw [Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm (↑r:Rat)⁻¹,← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pp)),Rat.one_mul]

theorem plain (X z : Nat) : Admits (smooth X z) z inv 2 := by
  intro p hp r _
  have pp := Nat.le_of_lt ((prime_spec _).mp (prime_mem.mp hp).1).1
  rw [Rat.mul_assoc,inv_mul pp]
  grind

theorem cost_large {u : Nat} (sm : Smooth d z) (h : 2^u < d) : u ≤ cost z d := by
  have pd := Nat.lt_trans (Nat.pow_pos (by decide : 0 < 2)) h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.le_of_lt h) (cost_range pd sm).1)

theorem range_split (X z u : Nat) :
    (↑u:Rat) * S (smooth X z) inv ≤
      ↑u * S (pos (2^u)) inv + paid (smooth X z) z inv := by
  let xs := smooth X z
  let front := xs.filter (fun d => decide (d ≤ 2^u))
  have nx : xs.Nodup := (ndpos _).filter _
  have sub : front ⊆ pos (2^u) := by
    intro d hd
    obtain ⟨a,b⟩ := List.mem_filter.mp hd
    exact mem_pos.mpr ⟨(smooth_iff.mp a).1,of_decide_eq_true b⟩
  have a := minor (nx.filter _) (ndpos _) sub (fun _ h => inv_nn (mem_pos.mp h).1)
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.natCast_nonneg (a:=u))
  apply Rat.le_trans _ (Rat.add_le_add_right.mpr b)
  rw [subset_sum nx (nx.filter _) (fun _ t => (List.mem_filter.mp t).1),← smul,← smul,
    paid,← Selberg.add]
  apply Selberg.mono
  intro d hd
  have e := smooth_iff.mp hd
  have c := inv_nn e.1
  by_cases v : d ≤ 2^u
  · rw [ite_eq_left (List.mem_filter.mpr ⟨hd,decide_eq_true v⟩)]
    have t := Rat.mul_nonneg (Rat.natCast_nonneg (a:=cost z d)) c
    grind
  · have n : d ∉ front := fun f => v (of_decide_eq_true (List.mem_filter.mp f).2)
    have t := cost_large e.2.2 (Nat.lt_of_not_ge v)
    have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr t) c
    rw [ite_eq_right n,Rat.mul_zero,Rat.zero_add]
    exact r

theorem concentrate {s : Nat} (p : 0 < s) (X : Nat) :
    S (smooth X (2^s)) inv ≤ 2 * S (pos (2^(16*s))) inv := by
  have a := weighted_mean (smooth_closed X (2^s)) ((ndpos _).filter _)
    (fun _ hd => inv_nn (smooth_iff.mp hd).1) (by decide +kernel) (plain X (2^s))
  have b := range_split X (2^s) (16*s)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at b
  have c : (↑s:Rat) * S (smooth X (2^s)) inv ≤ ↑s*(2*S (pos (2^(16*s))) inv) := by grind
  exact Rat.le_of_mul_le_mul_left c (Rat.natCast_pos.mpr p)

theorem bands {k : Nat} (p : 0 < k) (X z m : Nat) :
    S (smooth X z) (factor (BandPair.geometric 256 1024 k m)) ≤
      (5/6:Rat)^m * S (pos (BandStep.expand X (BandPair.geometric 256 1024 k m))) inv :=
  BandStep.geometric_bound p X z m
    (fun _ _ => concentrate (Nat.mul_pos (Nat.pow_pos (by decide)) p) _)

#print axioms inv_mul
#print axioms plain
#print axioms cost_large
#print axioms range_split
#print axioms concentrate
#print axioms bands
end Egyptian.SmoothMean
