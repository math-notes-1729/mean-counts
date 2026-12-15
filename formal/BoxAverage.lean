import PeriodicMass

/-! A three-dimensional dyadic harmonic box. Periods may be
composite and no independence of the three coordinates is assumed. -/
namespace Egyptian.Harmonic
open Egyptian.Enclosures Egyptian.Selberg
set_option maxHeartbeats 1600000

def W (M A : Nat) (f : Nat → Rat) := (↑M:Rat)*weighted A A f
def BoundedBlock (M A : Nat) (L U : Rat) :=
  ∀ f : Nat → Rat, Periodic M f →
    L*mass 0 M f ≤ W M A f ∧ W M A f ≤ U*mass 0 M f

def lower (k n : Nat) := logApprox 2 n - recp k
def upper (k n : Nat) := logApprox 2 n + recp k

theorem nonneg_bounds {k n : Nat} (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    0 ≤ lower k n ∧ lower k n ≤ logApprox 2 n ∧
      logApprox 2 n ≤ upper k n ∧ upper k n ≤ 2 := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
  have t := nest (1/3) (by decide +kernel) (by decide +kernel) 0 1 i
  have a : (2:Rat)/3 ≤ horner (1/3) 0 0 1 := by decide +kernel
  have b : horner (1/3) 10 0 1 ≤ 2 := by decide +kernel
  have c := decreasing (by decide : 0 < 2) hk
  have d : recp 2 = 1/2 := by decide +kernel
  have p := positive k (by omega)
  have v : logApprox 2 n = horner (1/3) 0 0 (i+1) := by
    rw [logApprox,show ((2:Rat)-1)/(2+1)=1/3 by decide +kernel,Nat.add_comm i,e]
  obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  have s := (nest (1/3) (by decide +kernel) (by decide +kernel) 0 2 j).2
  have r : horner (1/3) 10 0 2 ≤ 1 := by decide +kernel
  rw [show j+2=i+1 by omega] at s
  have lo := Rat.le_trans a t.1
  have hi := Rat.le_trans s r
  rw [d] at c
  unfold lower upper
  rw [v]
  clear a t s r b v e f hk hn
  grind

theorem block_estimate {M A k n : Nat} (p : 0 < M) (ev : ∃ B, 0 < B ∧ A=2*B)
    (pk : 0 < k) (ba : 2*k*(M+1) ≤ A) (hn : 2*k ≤ n) :
    BoundedBlock M A (lower k n) (upper k n) := by
  obtain ⟨B,hb,rfl⟩ := ev
  have pa : 0 < 2*B := by omega
  intro f h
  have t := mass_ge (H := M) (s := 0) h.1
  have u := discrepancy p h pa (2*B)
  have v := dyadic_block hb n
  have l := Rat.mul_le_mul_of_nonneg_right v.1 t
  have r := Rat.mul_le_mul_of_nonneg_right v.2 t
  have a : ((↑M:Rat)+1)*recp (2*B) ≤ recp k/2 := by
    have z := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ba)
      (Rat.le_of_lt (positive _ pa))
    rw [Rat.mul_comm ↑(2*B) (recp _),inverse _ pa,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add] at z
    have g := inverse k pk
    apply Rat.le_of_mul_le_mul_right _ (natpos pk)
    grind
  have b : recp (n+1) ≤ recp k/2 := by
    have e := decreasing (by omega : 0 < 2*k) (by omega : 2*k ≤ n+1)
    have g := inverse k pk
    have w := inverse (2*k) (by omega)
    rw [Rat.natCast_mul] at w
    have e' : recp (2*k) ≤ recp k/2 := Rat.le_of_mul_le_mul_right (by grind) (natpos pk)
    exact Rat.le_trans e e'
  have c := Rat.mul_le_mul_of_nonneg_right a t
  have d := Rat.mul_le_mul_of_nonneg_right b t
  have y := Rat.mul_nonneg (Rat.le_of_lt (positive (2*B) pa)) t
  have z := Rat.mul_nonneg (Rat.le_of_lt (positive k pk)) t
  unfold W lower upper
  unfold error at u
  unfold block at l r
  grind

theorem weighted_mono {A M : Nat} {f g : Nat → Rat}
    (h : ∀ i, A ≤ i → i < A+A → f i ≤ g i) : W M A f ≤ W M A g := by
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  apply mass_mono
  intro i a b
  have pi : 0 < i := by omega
  exact Rat.mul_le_mul_of_nonneg_left (h i a b) (Rat.le_of_lt (positive i pi))

theorem linear (M A : Nat) (c : Rat) (f : Nat → Rat) :
    W M A (fun x => c*f x) = c*W M A f := by
  unfold W weighted mass
  have e : (fun i => recp i * (c*f i)) = (fun i => c*(recp i * f i)) := by
    funext i;grind
  rw [e,smul];grind

theorem weighted_ge {M A : Nat} {f : Nat → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ W M A f := by
  apply Rat.mul_nonneg Rat.natCast_nonneg
  apply sum_nonneg
  intro i a b
  exact Rat.mul_nonneg (Rat.le_of_lt (positive i (by omega))) (h i)

#print axioms nonneg_bounds
#print axioms block_estimate
#print axioms weighted_mono
#print axioms linear
end Egyptian.Harmonic
