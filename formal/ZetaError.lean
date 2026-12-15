import PrimeCut
import ZetaSieve

/-! Uniform error for sieving a truncated zeta sum by small primes.
The loss from all the stages together is at most 1/b if n ≥ b². -/
namespace Egyptian.ZetaSieve
open Egyptian.Harmonic Egyptian.FactorTree Egyptian.ClassError
set_option maxHeartbeats 2200000
variable {ps : List Nat} {p i b n m : Nat}

theorem plain (n : Nat) : sifted [] n = zeta n := by
  apply Selberg.congr
  intro j _
  simp [weight,accept]

theorem tail (ps : List Nat) (pm : 0 < m) (h : m ≤ n) :
    sifted ps m ≤ sifted ps n ∧ sifted ps n ≤ sifted ps m + recp m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have l : 0 ≤ mass (m+1) d (weight ps) := by
    apply sum_nonneg
    intro j hj _
    have g := Rat.le_of_lt (positive j (by omega))
    unfold weight
    split
    · exact Rat.mul_nonneg g g
    · exact Rat.le_refl
  have u : mass (m+1) d (weight ps) ≤ mass (m+1) d (fun j => recp j * recp j) := by
    apply Selberg.mono
    intro j hj
    rw [List.mem_range'_1] at hj
    have g := Rat.le_of_lt (positive j (by omega))
    unfold weight
    split
    · exact Rat.le_refl
    · exact Rat.mul_nonneg g g
  have a := ChargeBound.tail pm d
  have t := positive (m+d) (by omega)
  unfold sifted
  rw [join,Nat.add_comm 1 m]
  grind

theorem sieve_error (pb : 0 < b) (h : b*b ≤ n) (v : Valid ps 1)
    (small : ∀ p ∈ ps, p ≤ b) :
    0 ≤ sifted ps n - euler ps * zeta n ∧ sifted ps n - euler ps * zeta n ≤ recp b := by
  induction ps with
  | nil =>
    rw [plain,show euler [] = 1 by decide +kernel,Rat.one_mul]
    have t := positive b pb
    grind
  | cons p ps ih =>
    obtain ⟨w,pr,_⟩ := in_tail v
    have pp : 0 < p := Nat.le_of_lt (big pr)
    have le := small p List.mem_cons_self
    have g := ih w (fun q hq => small _ (List.mem_cons_of_mem _ hq))
    have r := Rat.le_of_lt (positive p pp)
    have d := Rat.mul_nonneg r r
    have a := atMostOne pp
    have e := times r a
    have t : 0 ≤ 1-recp p*recp p := by grind
    have u := Rat.mul_nonneg t g.1
    have y := Rat.mul_le_mul_of_nonneg_left g.2 t
    have l := (Nat.le_div_iff_mul_le pp).mpr (Nat.le_trans (Nat.mul_le_mul_left b le) h)
    have f := tail ps (Nat.lt_of_lt_of_le pb l) (Nat.div_le_self n p)
    have x := Rat.mul_le_mul_of_nonneg_left f.1 d
    have q := decreasing pb l
    have z := Rat.mul_le_mul_of_nonneg_left (show sifted ps n ≤ sifted ps (n/p)+recp b by grind) d
    have s := sieve v n
    rw [euler_step v]
    grind

theorem survivor (pb : 0 < b) : sifted (PrimeCut.primes 1 b) b = 1 := by
  have e : sifted (PrimeCut.primes 1 b) b =
      Selberg.S (List.range' 1 b) (fun j => if 1=j then 1 else 0) := by
    apply Selberg.congr
    intro j hj
    rw [List.mem_range'_1] at hj
    by_cases d : 1=j
    · subst j
      have a : accept (PrimeCut.primes 1 b) 1 = true := by
        simp only [accept,List.all_eq_true,decide_eq_true_eq]
        exact fun p hp => (PrimeCut.mem.mp hp).2.2
      rw [weight,ite_eq_left a,ite_eq_left rfl,invOne,Rat.one_mul]
    · obtain ⟨p,pr,dv⟩ := Selberg.factor_prime j (by omega)
      have t := Nat.le_of_dvd hj.1 dv
      have pp := big pr
      have xp : p ∈ PrimeCut.primes 1 b :=
        PrimeCut.mem.mpr ⟨by omega,pr,fun u => by have := Nat.dvd_one.mp u; omega⟩
      have a : accept (PrimeCut.primes 1 b) j ≠ true := by
        intro ha
        simp only [accept,List.all_eq_true,decide_eq_true_eq] at ha
        exact ha p xp dv
      rw [weight,ite_eq_right a,ite_eq_right d]
  rw [e]
  exact Selberg.diagonal (List.nodup_range' 1) 1 (by rw [List.mem_range'_1];omega) 1

#print axioms plain
#print axioms tail
#print axioms sieve_error
#print axioms survivor
end Egyptian.ZetaSieve
