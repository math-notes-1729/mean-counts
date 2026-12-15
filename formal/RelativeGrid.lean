import ActualGrid

namespace Egyptian.Fourth
open Egyptian.IntegerMean Egyptian.Harmonic Egyptian.Density
set_option maxHeartbeats 1600000

theorem choose_scale (C a : Rat) (p : 0 < a) :
    ∃ k : Nat, 2 ≤ k ∧ C ≤ ↑k*a := by
  let k := (C/a).ceil.toNat + 2
  have z := Rat.intCast_le_intCast.mpr (show (C/a).ceil ≤ (↑k : Int) by unfold k;omega)
  rw [Rat.intCast_natCast] at z
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans Rat.le_ceil z) (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at u
  exact ⟨k,by unfold k;omega,u⟩

variable {m q b r k j Y : Nat} {C t a z w D : Rat}

theorem relative (pk : 0 < k) (pw : 0 ≤ w) (pD : 0 < D)
    (e : D*a = t) (h : (↑j:Rat)*C ≤ ↑k*t) (u : Err ↑k (D*z) (w*t) (C*w)) :
    closeTo j z (a*w) := by
  have p := posmul (natpos pk) pD
  have v := Rat.mul_le_mul_of_nonneg_right h pw
  have g := Rat.mul_le_mul_of_nonneg_left u.up (Rat.natCast_nonneg (a := j))
  have f := Rat.mul_le_mul_of_nonneg_left u.down (Rat.natCast_nonneg (a := j))
  rw [← e] at v g f
  clear h u e
  constructor <;> apply Rat.le_of_mul_le_mul_left _ p <;> grind

theorem target_floor (pb : 0 < b) (pq : 0 < q)
    (cop : Nat.gcd (Nat.gcd b q) r = 1) :
    ∃ d : Rat, 0 < d ∧ ∃ n : Nat, ∀ Y : Nat, n ≤ Y → d ≤ target b q r Y := by
  obtain ⟨ε,pε,n,h⟩ := (euler_limit pb pq cop).2
  refine ⟨(1/8)*ε,posmul (by decide +kernel) pε,n+4,fun Y hy => ?_⟩
  have z := h n Y (Nat.le_refl _) (by omega)
  rw [Rat.zero_add] at z
  have a := Rat.mul_le_mul_of_nonneg_right
    (logarithm (k := 2) (Y := Y) (by decide) (by omega)).1 (Rat.le_of_lt pε)
  have l := (logarithm (k := 2) (Y := Y) (by decide) (by omega)).1
  exact Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left z
    (Rat.le_trans (by decide +kernel) l))

def amp (m q : Nat) := (8:Rat)*(↑q*↑m)

theorem amp_pos (pm : 0 < m) (pq : 0 < q) : 0 < amp m q :=
  posmul (by decide +kernel) (posmul (natpos pq) (natpos pm))

/-- From a uniformly positive finite product to the exact cutoff quantifiers. -/
theorem asymptotic {P : Nat → Bool} {A : Nat → Rat} (pm : 0 < m) (pb : 0 < b)
    (pq : 0 < q) (cop : Nat.gcd (Nat.gcd b q) r = 1)
    (test : ∀ X Y : Nat, m ≤ Y → q ≤ Y → PeriodII.Matches m X Y P (PeriodII.sieve b q r Y))
    (coef : ∀ Y : Nat, q ≤ Y → amp m q*A Y = target b q r Y) :
    Approx (fun X => Second.labelSum m X (Band.hi P X)) A := by
  intro j
  obtain ⟨d,pd,n,fl⟩ := target_floor pb pq cop
  obtain ⟨k,pk,large⟩ := choose_scale (↑j*(29+20*↑q)) d pd
  refine ⟨n+m+q+2*k+480*q*k,fun Y hy => ?_⟩
  have qy : q ≤ Y := by omega
  have e := coef Y qy
  have t := fl Y (by omega)
  have pa := amp_pos pm pq
  constructor
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt pa)
    rw [Rat.mul_zero,e]
    grind
  obtain ⟨N,start⟩ := eventually_room (pad m (modulus Y) k) k
  refine ⟨N,fun X hx => ?_⟩
  obtain ⟨px,room⟩ := start X hx
  have goal := Rat.le_trans large (Rat.mul_le_mul_of_nonneg_left t
    (Rat.natCast_nonneg (a := k)))
  have v := actual pm px (test X Y (by omega) qy) (divides_factorial pq qy)
    cop pk (by omega) (by omega) room
  apply relative (by omega : 0 < k) Rat.natCast_nonneg pa e goal
  simp only [amp,Rat.mul_assoc] at v ⊢
  exact v

#print axioms choose_scale
#print axioms relative
#print axioms target_floor
#print axioms asymptotic
end Egyptian.Fourth
