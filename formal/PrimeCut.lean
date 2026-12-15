import WindowCount

/-! Ordinary prime cutoffs for the box coefficient. The factorial is
used only to instantiate a uniform estimate and disappears from its output. -/
namespace Egyptian.PrimeCut
open Egyptian.Finite Egyptian.FactorTree Egyptian.Harmonic Egyptian.WindowMean
set_option maxHeartbeats 1600000
variable {b k p n : Nat}

def fac : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fac n

theorem full (n : Nat) : Large n (fac n) := by
  induction n with
  | zero => exact ⟨Nat.one_pos, by intros; omega⟩
  | succ n ih =>
    rw [fac]
    refine ⟨Nat.mul_pos (Nat.succ_pos _) ih.1,?_⟩
    intro i pi hi
    by_cases e : i = n+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih.2 i pi (by omega)) (Nat.dvd_mul_left _ _)

theorem divides (pr : prime p = true) : p ∣ fac n ↔ p ≤ n := by
  have h := big pr
  refine ⟨?_,(full n).2 p (by omega)⟩
  induction n with
  | zero =>
    intro d
    have := Nat.dvd_one.mp d
    omega
  | succ n ih =>
    rw [fac]
    intro a
    by_cases d : p ∣ n+1
    · exact Nat.le_of_dvd (Nat.succ_pos n) d
    exact Nat.le_succ_of_le (ih (((Split.cop pr _).mpr d).dvd_of_dvd_mul_left a))

def primes (k : Nat) : Nat → List Nat
 | 0 => []
 | n+1 => if prime (n+1) = true ∧ ¬ (n+1) ∣ k then (n+1) :: primes k n else primes k n

theorem mem : p ∈ primes k n ↔ p ≤ n ∧ prime p = true ∧ ¬ p ∣ k := by
  induction n with
  | zero =>
    rw [primes]
    have : prime p = true → 1 < p := big
    simp only [List.not_mem_nil]
    grind
  | succ n ih =>
    rw [primes]
    split
    · rw [List.mem_cons,ih]; grind
    · rw [ih]; grind

theorem valid (k n : Nat) : Valid (primes k n) k := by
  refine ⟨?_,fun p h => (mem.mp h).2⟩
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [primes]
    split
    · exact List.nodup_cons.mpr ⟨fun h => Nat.not_succ_le_self _ (mem.mp h).1,ih⟩
    · exact ih

def product (k n : Nat) := euler (primes k n)
def value (k n : Nat) := recp k * (recp k * (recp k * product k n))

theorem factorization (pk : 0 < k) (n : Nat) :
    WindowCount.coefficient k (fac n) = value k n := by
  have pm := (full n).1
  have e : (FirstDensity.factors k (fac n)).Perm (primes k n) := by
    apply (List.perm_ext_iff_of_nodup (factors_valid k pm).1 (valid k n).1).mpr
    intro p
    rw [FirstDensity.mem pm,mem]
    exact ⟨fun ⟨d,h,b⟩ => ⟨(divides h).mp d,h,b⟩,
      fun ⟨d,h,b⟩ => ⟨(divides h).mpr d,h,b⟩⟩
  unfold WindowCount.coefficient value product
  rw [density_eq pk pm]
  unfold euler FirstDensity.den PairProduct.num
  rw [perm_prod e,perm_prod (e.map fun p => p*p-1)]

theorem step (k n : Nat) :
    product k (n+1) = if prime (n+1) = true ∧ ¬ (n+1) ∣ k then
      (1-recp (n+1)*recp (n+1))*product k n else product k n := by
  have v := valid k (n+1)
  unfold product
  rw [primes] at v ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at v
    exact euler_step v
  · rfl

#print axioms full
#print axioms divides
#print axioms factorization
#print axioms step
end Egyptian.PrimeCut
