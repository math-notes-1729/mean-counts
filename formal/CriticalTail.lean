import CriticalDominance

/-! The total deficit of the positive approximation controls the
error uniformly, with independent scalar and density cutoffs. -/
namespace Egyptian.Critical
open Egyptian.Harmonic Egyptian.FactorTree Egyptian.ZetaSieve Egyptian.ClassError
open Egyptian.FirstDensity (factors)
set_option maxHeartbeats 1800000
variable {L T N : Nat} {ps : List Nat}

theorem bounded_euler (v : Valid ps 1) : 0 ≤ euler ps ∧ euler ps ≤ 1 := by
  induction ps with
  | nil => decide +kernel
  | cons p ps ih =>
    obtain ⟨w,pr,_⟩ := in_tail v
    have pp : 0 < p := Nat.le_of_lt (big pr)
    have u := Rat.le_of_lt (positive p pp)
    have s := Rat.mul_nonneg u u
    have a := atMostOne pp
    have t := times u a
    have b : 0 ≤ 1-recp p*recp p := by grind
    rw [euler_step v]
    exact ⟨Rat.mul_nonneg b (ih w).1,Rat.le_trans (times b (ih w).2) (by grind)⟩

theorem arithmetic (pl : 0 < L) (pt : 0 < T) (le : T ≤ N) :
    sifted (factors 1 L) N - zeta T * euler (factors 1 L) ≤ 2*recp T := by
  let b := L+N
  have pb : 0 < b := by omega
  have nb : N ≤ b*b := Nat.le_trans (show N ≤ b by omega) (Nat.le_mul_of_pos_right _ pb)
  have v := factors_valid 1 pl
  have e := sieve_error pb (Nat.le_refl (b*b)) v
    (fun p hp => Nat.le_trans (Nat.le_of_dvd pl (inside pl p hp)) (Nat.le_add_right L N))
  have a := (tail (factors 1 L) (Nat.lt_of_lt_of_le pt le) nb).1
  have z := tail [] pt (Nat.le_trans le nb)
  rw [plain,plain] at z
  have r := bounded_euler v
  have u := Rat.mul_le_mul_of_nonneg_left z.2 r.1
  have t := Rat.mul_le_mul_of_nonneg_right r.2 (Rat.le_of_lt (positive T pt))
  have d := decreasing pt (show T ≤ b by omega)
  grind

theorem coeff_const (pl : 0 < L) (T : Nat) :
    coeff L T (fun _ _ => 1) = zeta T * (↑L*↑L*euler (factors 1 L)) := by
  unfold coeff partialMass twist
  rw [← plain]
  unfold sifted mass
  rw [Rat.mul_comm,← Selberg.smul]
  apply Selberg.congr
  intro k _
  rw [primitive_count (factors_valid 1 pl) (inside pl),Rat.mul_comm]

theorem good_one (L : Nat) : Good L (fun _ _ => 1) :=
  ⟨fun _ _ => by decide,fun _ _ => rfl,fun _ _ => rfl⟩

theorem deficit (pl : 0 < L) (pt : 0 < T) (le : T ≤ N) :
    0 ≤ gap L T N (fun _ _ => 1) ∧ gap L T N (fun _ _ => 1) ≤ 2*↑L*↑L*recp T := by
  refine ⟨dominate pl (good_one L) pt le,?_⟩
  unfold gap main
  rw [coeff_const pl,grid_const]
  have h := Rat.natCast_nonneg (a:=L)
  have r := Rat.mul_le_mul_of_nonneg_left (arithmetic pl pt le) (Rat.mul_nonneg h h)
  grind

theorem positive_zeta (pl : 0 < L) (pn : 0 < N) :
    1 ≤ sifted (factors 1 L) N := by
  have h := (tail (factors 1 L) Nat.one_pos pn).1
  have a := (accepted pl 1).mpr (by simp)
  have r : sifted (factors 1 L) 1 = 1 := by
    unfold sifted mass
    rw [show List.range' 1 1 = [1] by rfl]
    simp [weight,a,invOne,Rat.add_zero]
  rw [r] at h
  exact h

#print axioms arithmetic
#print axioms deficit
#print axioms positive_zeta
end Egyptian.Critical
