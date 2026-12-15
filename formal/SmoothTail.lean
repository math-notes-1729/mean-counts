import Concentration
import FiniteTilt

/-! The same finite inequality with tilted weights gives an exponentially small tail. -/
namespace Egyptian.SmoothMean
open Egyptian.Finite Egyptian.FirstBases Egyptian.Selberg Egyptian.BandCharge
open Egyptian.BalancedPacket Egyptian.RoughMean
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p q s z d b X : Nat}

open Egyptian.RationalTilt

def tilt (s d : Nat) : Rat := (base s)^(cost (2^s) d) * inv d

theorem tint (hs : 0 < s) (hd : 0 < d) : 0 ≤ tilt s d :=
  Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_trans (by decide +kernel) (base_ge hs))) (inv_nn hd)

theorem tilted (hs : 0 < s) (X : Nat) : Admits (smooth X (2^s)) (2^s) (tilt s) 4 := by
  intro p hp r hr
  obtain ⟨pr,h⟩ := prime_mem.mp hp
  have pp := ((prime_spec p).mp pr).1
  have dr := Nat.pos_of_mul_pos_left (smooth_iff.mp hr).1
  have a := MomentWords.pow_step (base_ge hs) (bit_upper pp h)
  have b := (boundaries hs).2
  have c : (2+4)*base s^bits p ≤ 2*4 := by grind
  have e := Rat.mul_le_mul_of_nonneg_right c (tint hs dr)
  have i := inv_mul (Nat.le_of_lt pp) r
  unfold tilt at *
  rw [charge_step pr h dr,power_add]
  grind

theorem shift_sum (xs : List Nat) (pos : ∀ d ∈ xs, 0 < d) (hs : 0 < s) :
    RationalTilt.scale s * S xs (tilt s) ≤ RationalTilt.scale s * S xs inv + paid xs (2^s) (tilt s) := by
  rw [paid,← smul,← smul,← Selberg.add]
  apply Selberg.mono
  intro d hd
  have t := (growth (base_ge hs) (scale_mul hs) (cost (2^s) d)).2
  have v := Rat.mul_le_mul_of_nonneg_right t (inv_nn (pos d hd))
  unfold tilt
  grind

theorem tilted_mass (X : Nat) (hs : 0 < s) :
    S (smooth X (2^s)) (tilt s) ≤ 2*S (smooth X (2^s)) inv := by
  have a := weighted_mean (smooth_closed X (2^s)) ((ndpos _).filter _)
    (fun _ hd => tint hs (smooth_iff.mp hd).1) (by decide +kernel) (tilted hs X)
  have b := shift_sum (smooth X (2^s)) (fun _ hd => (smooth_iff.mp hd).1) hs
  unfold RationalTilt.scale at b
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hs)
  grind

theorem tail_decay (hs : 0 < s) (n : Nat) :
    S (tail (2^(s*n)) (2^s)) inv ≤
      (32/33:Rat)^n * (2 * S (smooth (2^(s*n)*2^s) (2^s)) inv) := by
  let H := 2^(s*n)
  let z := 2^s
  have a : S (tail H z) inv ≤ S (tail H z) (fun d => (32/33:Rat)^n * tilt s d) := by
    apply Selberg.mono
    intro d hd
    obtain ⟨l,_,sm⟩ := tail_iff.mp hd
    have c := cost_large sm l
    have r := Rat.mul_le_mul_of_nonneg_right (decay hs c)
      (inv_nn (Nat.lt_trans (Nat.pow_pos (by decide)) l))
    rw [Rat.one_mul,Rat.mul_assoc] at r
    exact r
  have b : (tail H z).Nodup := ((ndpos _).filter _).filter _
  have sub : tail H z ⊆ smooth (H*z) z := fun _ h => (List.mem_filter.mp h).1
  have t := minor b ((ndpos _).filter _) sub (fun _ h => tint hs (smooth_iff.mp h).1)
  rw [smul] at a
  exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans t (tilted_mass (H*z) hs))
    (Rat.pow_nonneg (by decide +kernel)))

theorem tail_bound (hs : 0 < s) (n : Nat) :
    S (tail (2^(s*n)) (2^s)) inv ≤
      (32/33:Rat)^n * (4 * ↑(16*s+1:Nat)) := by
  have a := tail_decay hs n
  have b := concentrate hs (2^(s*n)*2^s)
  have c : S (pos (2^(16*s))) inv ≤ ↑(16*s+1:Nat) := BalancedMoment.harmonic _
  apply Rat.le_trans a
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.pow_nonneg (by decide +kernel))
  grind

#print axioms tint
#print axioms tilted
#print axioms shift_sum
#print axioms tilted_mass
#print axioms tail_decay
#print axioms tail_bound
end Egyptian.SmoothMean
