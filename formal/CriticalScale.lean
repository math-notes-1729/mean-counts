import CriticalFibres

/-! Rational realization of the two coefficients. Real and imaginary
test functions are handled separately. The cutoff is floor(D/n). -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.ZetaSieve Egyptian.Enclosures
set_option maxHeartbeats 2500000
variable {L T D n N : Nat} {f : Test}

def base (L n : Nat) := L*L*L*n
def denom (L n : Nat) := base L n * (L*L*n)
def zL (L N : Nat) := sifted (FirstDensity.factors 1 L) N
def full (L n : Nat) (f : Test) (a b : Nat) :=
  grid L (fibre L n a b f) / ↑(denom L n)
def trunc (L D N n : Nat) (f : Test) (a b : Nat) :=
  coeff L (D/n) (fibre L n a b f) / (↑(denom L n) * zL L N)
def discrepancy (L D N n : Nat) (f : Test) : Test :=
  fun a b => full L n f a b - trunc L D N n f a b

theorem base_pos (pl : 0 < L) (pn : 0 < n) : 0 < base L n :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pl pl) pl) pn

theorem den_pos (pl : 0 < L) (pn : 0 < n) : 0 < denom L n :=
  Nat.mul_pos (base_pos pl pn) (Nat.mul_pos (Nat.mul_pos pl pl) pn)

theorem tail_index (pn : 0 < n) (h : n ≤ D) : 0 < D/n ∧ D ≤ 2*(D/n)*n := by
  have a := (Nat.le_div_iff_mul_le pn).mpr (show 1*n ≤ D by omega)
  have b := Nat.div_add_mod D n
  have c := Nat.mod_lt D pn
  have d := Nat.le_mul_of_pos_right n a
  rw [Nat.mul_assoc,Nat.mul_comm (D/n)]
  omega

theorem denominator (pl : 0 < L) (pn : 0 < n) (pN : 0 < N) :
    (0:Rat) < ↑(denom L n) * zL L N :=
  Rat.mul_pos (natpos (den_pos pl pn)) (by unfold zL; have := positive_zeta pl pN; grind)

theorem identity (pl : 0 < L) (pn : 0 < n) (pN : 0 < N)
    (D : Nat) (f : Test) (a b : Nat) :
    discrepancy L D N n f a b * (↑(denom L n) * zL L N) = losses L (D/n) N n f a b := by
  have v := Rat.ne_of_gt (denominator pl pn pN)
  have w := Rat.ne_of_gt (natpos (den_pos pl pn))
  unfold discrepancy full trunc losses gap main
  have c : ∀ a b r : Rat, (a-b)*r = a*r - b*r := by intros;grind
  rw [c,Rat.div_mul_cancel v,← Rat.mul_assoc,Rat.div_mul_cancel w]
  unfold zL
  grind

theorem tail_factor (pl : 0 < L) (pn : 0 < n) (h : n ≤ D) (pN : 0 < N) :
    (2*↑L*↑L*recp (D/n)) * ↑(base L n * D) ≤ 4 * (↑(denom L n) * zL L N) := by
  obtain ⟨pt,e⟩ := tail_index pn h
  have d : (↑D:Rat) ≤ ↑(2*(D/n)*n) := Rat.natCast_le_natCast.mpr e
  have v := Rat.mul_le_mul_of_nonneg_left d (Rat.le_of_lt (positive _ pt))
  rw [Rat.natCast_mul,Rat.natCast_mul] at v
  have u : recp (D/n)*↑D ≤ 2*↑n := by have := inverse _ pt;grind
  have x := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a:=base L n * (L*L)))
  have y := Rat.mul_le_mul_of_nonneg_left (positive_zeta pl pN)
    (Rat.natCast_nonneg (a:=denom L n))
  unfold denom at *
  unfold zL
  simp only [Rat.natCast_mul] at x y ⊢
  grind

#print axioms identity
#print axioms tail_factor
end Egyptian.Critical
