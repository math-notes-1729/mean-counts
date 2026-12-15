import CriticalScale
import ZetaLimit

/-! Relate the partial Euler product with primes dividing the modulus
deleted to the actual coprime reciprocal-square sum. -/
namespace Egyptian.Ramanujan
open Egyptian.FactorTree Egyptian.FirstDensity Egyptian.Critical
open Egyptian.ClassError Egyptian.Harmonic Egyptian.ZetaSieve
set_option maxHeartbeats 2000000
variable {L D N : Nat}

theorem blocks (pl : 0 < L) (le : L ≤ N) :
    (PrimeCut.primes L N ++ factors 1 L).Perm (PrimeCut.primes 1 N) := by
  have nd : (PrimeCut.primes L N ++ factors 1 L).Nodup := by
    rw [List.nodup_append]
    refine ⟨(PrimeCut.valid L N).1,(factors_valid 1 pl).1,?_⟩
    intro p h q g e
    subst q
    exact (PrimeCut.mem.mp h).2.2 (inside pl p g)
  apply (List.perm_ext_iff_of_nodup nd (PrimeCut.valid 1 N).1).mpr
  intro p
  simp only [List.mem_append,PrimeCut.mem,FirstDensity.mem pl]
  constructor
  · rintro (⟨u,pr,_⟩|⟨h,pr,t⟩)
    · exact ⟨u,pr,fun d => Nat.ne_of_gt (big pr) (Nat.dvd_one.mp d)⟩
    · exact ⟨Nat.le_trans (Nat.le_of_dvd pl h) le,pr,t⟩
  · rintro ⟨h,pr,t⟩
    by_cases b : p ∣ L
    · exact .inr ⟨b,pr,t⟩
    · exact .inl ⟨h,pr,b⟩

theorem multiply (pl : 0 < L) (le : L ≤ N) :
    PrimeCut.product L N * euler (factors 1 L) = PrimeCut.product 1 N := by
  have e := blocks pl le
  have a := perm_prod e
  have b := perm_prod (e.map (fun p => p*p-1))
  rw [List.prod_append] at a
  rw [List.map_append,List.prod_append] at b
  have u := denpos (PrimeCut.valid L N)
  have v := denpos (factors_valid 1 pl)
  unfold den at u v
  unfold PrimeCut.product euler den PairProduct.num
  rw [← a,← b,HarmonicClass.recip_mul u v,Rat.natCast_mul]
  grind

theorem approximate (pl : 0 < L) (pn : 0 < N) :
    Near (zL L N) (zeta N * euler (factors 1 L)) (2*recp N) := by
  have a := arithmetic pl pn (Nat.le_refl N)
  have b := deficit pl pn (Nat.le_refl N)
  unfold gap main at b
  rw [coeff_const pl,grid_const] at b
  have p := Rat.natCast_pos.mpr pl
  have c : zeta N * euler (factors 1 L) ≤ zL L N := by
    unfold zL
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p p)
    grind
  have g := positive N pn
  unfold Near zL at *
  grind

theorem product_bound (pl : 0 < L) (le : L ≤ N) :
    Near (PrimeCut.product L N * zL L N) 1 (6*recp N) := by
  have pn := Nat.lt_of_lt_of_le pl le
  have e := ZetaSieve.independent pn (Nat.le_refl N) (Nat.le_refl N)
  rw [← multiply pl le] at e
  have b := PrimeCut.unit L N
  have h := ClassError.scale b.1 (approximate pl pn)
  have t := Rat.mul_le_mul_of_nonneg_right b.2 (Rat.le_of_lt (positive _ pn))
  unfold Near at *
  grind

#print axioms multiply
#print axioms approximate
#print axioms product_bound
end Egyptian.Ramanujan
