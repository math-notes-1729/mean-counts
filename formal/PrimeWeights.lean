import Squarefree
namespace Egyptian.Selberg
open Egyptian.Finite
set_option maxHeartbeats 900000

/-- Completely multiplicative extension. All applications are on
squarefree arguments, including least common multiples. -/
noncomputable def extW (w : Nat → Rat) (n : Nat) : Rat :=
  if hn : 1 < n then
    let p := Classical.choose (factor_prime n hn)
    w p * extW w (n/p)
  else if n=0 then 0 else 1
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega)
    ((prime_spec _).mp (Classical.choose_spec (factor_prime _ hn)).1).1

theorem extW_one (w : Nat → Rat) : extW w 1 = 1 := by rw [extW]; simp
theorem extW_zero (w : Nat → Rat) : extW w 0 = 0 := by rw [extW]; simp

theorem peel (w : Nat → Rat) (p : Nat) (pr : prime p = true) (n : Nat) :
    extW w (p*n) = w p * extW w n := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases e : n=0
    · rw [e,Nat.mul_zero,extW_zero,Rat.mul_zero]
    have hp := ((prime_spec p).mp pr).1
    have hn : 1 < p*n := Nat.lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ (by omega))
    let q := Classical.choose (factor_prime (p*n) hn)
    obtain ⟨h1,h2⟩ : prime q = true ∧ q ∣ p*n := Classical.choose_spec (factor_prime (p*n) hn)
    have hq := ((prime_spec q).mp h1).1
    have a : extW w (p*n) = w q * extW w (p*n/q) := by
      rw [extW,dite_eq_left hn]
    rw [a]
    by_cases eq : q=p
    · rw [eq,Nat.mul_div_cancel_left _ (by omega)]
    have dc : ¬q ∣ p := by
      intro dv
      rcases ((prime_spec _).mp pr).2 q dv with s|s
      · omega
      · contradiction
    have d := ((Split.cop h1 p).mpr dc).dvd_of_dvd_mul_left h2
    have h3 := Nat.div_lt_self (show 0 < n by omega) hq
    rw [Nat.mul_div_assoc p d,ih _ h3 p pr]
    have e1 : extW w n = w q*extW w (n/q) := by
      have hv := Nat.mul_div_cancel' d
      exact (congrArg (extW w) hv).symm.trans (by
        exact ih _ h3 q h1)
    rw [e1]
    grind

theorem extW_prime (w : Nat → Rat) {p : Nat} (pr : prime p = true) : extW w p = w p := by
  have := peel w p pr 1
  rwa [Nat.mul_one,extW_one,Rat.mul_one] at this

theorem extW_mul (w : Nat → Rat) (a b : Nat) :
    extW w (a*b) = extW w a * extW w b := by
  induction a using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,Nat.zero_mul,extW_zero,Rat.zero_mul]
    by_cases o : n=1
    · rw [o,Nat.one_mul,extW_one,Rat.one_mul]
    obtain ⟨p,pr,⟨k,rfl⟩⟩ := factor_prime n (by omega)
    have hp := ((prime_spec p).mp pr).1
    have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p*k)
    have lt : k < p*k := by have := Nat.mul_lt_mul_of_pos_right hp hk; omega
    rw [Nat.mul_assoc,peel w p pr,peel w p pr,ih k lt,Rat.mul_assoc]

theorem extW_pos (w : Nat → Rat) (h : ∀ p, prime p = true → 0 < w p)
    (n : Nat) (hn : 0 < n) : 0 < extW w n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases o : n=1
    · rw [o,extW_one]; decide +kernel
    obtain ⟨p,pr,d⟩ := factor_prime n (by omega)
    have hp := ((prime_spec p).mp pr).1
    have a : extW w n = w p * extW w (n/p) :=
      (congrArg (extW w) (Nat.mul_div_cancel' d)).symm.trans (peel w p pr (n/p))
    have gt : 0 < n/p := Nat.pos_of_mul_pos_left (by rwa [Nat.mul_div_cancel' d] : 0 < p*(n/p))
    rw [a]
    exact Rat.mul_pos (h p pr) (ih _ (Nat.div_lt_self hn hp) gt)

noncomputable def mu := extW (fun _ => -1)
theorem mu_sign (n : Nat) (hn : 0 < n) : mu n = 1 ∨ mu n = -1 := by
  unfold mu
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases o : n=1
    · rw [o,extW_one]; exact .inl rfl
    obtain ⟨p,pr,d⟩ := factor_prime n (by omega)
    have hp := ((prime_spec p).mp pr).1
    have gt : 0 < n/p := Nat.pos_of_mul_pos_left (by rwa [Nat.mul_div_cancel' d] : 0 < p*(n/p))
    have e := peel (fun _ => -1) p pr (n/p)
    rw [Nat.mul_div_cancel' d] at e
    rw [e]
    rcases ih _ (Nat.div_lt_self hn hp) gt with h|h <;> rw [h] <;> decide +kernel

#print axioms peel
#print axioms extW_mul
#print axioms extW_pos
#print axioms mu_sign
end Egyptian.Selberg
