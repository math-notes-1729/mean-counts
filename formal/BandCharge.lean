import BandPairBands

/-! The short interval discount in rational form. The factorization M * R = N
need not be coprime at this stage. -/
namespace Egyptian.BandCharge
open Egyptian.BandPair
open Egyptian.BalancedPacket (narrow submul)
open Egyptian.BlockDivisors Egyptian.FirstBases Egyptian.Selberg
set_option autoImplicit false
set_option maxHeartbeats 1500000

def discountWeight (bs : List BandPair.Band) (N : Nat) : Rat :=
  (2/3:Rat) ^ BandPair.count N bs

theorem nn (bs : List BandPair.Band) (N : Nat) : 0 ≤ discountWeight bs N :=
  Rat.pow_nonneg (by decide +kernel : (0:Rat) ≤ 2/3)

theorem anti {x y : Nat} (h : x ≤ y) : (2/3:Rat)^y ≤ (2/3:Rat)^x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Rat.le_refl
  | succ d ih =>
    rw [← Nat.add_assoc,Rat.pow_succ]
    have b := Rat.mul_le_mul_of_nonneg_left (by decide +kernel : (2/3:Rat) ≤ 1)
      (Rat.pow_nonneg (n:=x+d) (by decide +kernel : (0:Rat) ≤ 2/3))
    rw [Rat.mul_one] at b
    exact Rat.le_trans b ih

theorem scale (k : Nat) : (3:Rat)^k * (2/3:Rat)^k = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ]
    have a : (3:Rat)*(2/3)=2 := by decide +kernel
    grind

theorem rational {k u v : Nat} (a : 3^k * u ≤ 2^k * v) :
    (u:Rat) ≤ (2/3:Rat)^k * ↑v := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=k) (by decide +kernel : (0:Rat) < 3))
  rw [← Rat.mul_assoc,scale]
  simpa only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] using
    Rat.natCast_le_natCast.mpr a


theorem lower (l : List Nat) (f : Nat → Rat) (c : Rat)
    (h : ∀ k ∈ l, c ≤ f k) : c * ↑l.length ≤ S l f := by
  induction l with
  | nil => simp [S]
  | cons a l ih =>
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,Rat.mul_add,Rat.mul_one,
      Rat.add_comm,Selberg.cons]
    have b := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have u := h a List.mem_cons_self
    grind

theorem divisors {N M : Nat} (pn : 0 < N) (d : M ∣ N) (bs : List BandPair.Band) :
    discountWeight bs N * ↑(tau M) ≤ S (dvs M) (discountWeight bs) := by
  apply lower
  intro b hb
  have u := Nat.dvd_trans ((dv (Nat.pos_of_dvd_of_pos d pn)).mp hb) d
  exact anti (count_mono (Nat.pos_of_dvd_of_pos u pn) pn u bs)

/-- A factorization suffices here. No primality conditions on M or R. -/
theorem charge {bs : List BandPair.Band} {N M R w : Nat} {xs : List Nat}
    (pn : 0 < N) (fac : M*R = N) (gap : Sparse (2^w) bs)
    (nd : xs.Nodup) (sub : xs ⊆ dvs N) (h : narrow w xs) :
    (xs.length : Rat) ≤ S (dvs M) (discountWeight bs) * ↑(tau R) := by
  have a := rational (bands_discount pn (Nat.pow_pos (by decide)) gap nd sub h)
  change (xs.length : Rat) ≤ discountWeight bs N * ↑(tau N) at a
  have pm := Nat.pos_of_mul_pos_right (fac.symm ▸ pn : 0 < M*R)
  have pr := Nat.pos_of_mul_pos_left (fac.symm ▸ pn : 0 < M*R)
  have b : tau N ≤ tau M * tau R := fac ▸ submul pm pr
  have c := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr b) (nn bs N)
  rw [Rat.natCast_mul,← Rat.mul_assoc] at c
  exact Rat.le_trans a (Rat.le_trans c (Rat.mul_le_mul_of_nonneg_right
    (divisors pn ⟨R,fac.symm⟩ bs) Rat.natCast_nonneg))

#print axioms divisors
#print axioms charge
end Egyptian.BandCharge
