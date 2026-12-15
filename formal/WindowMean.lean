import ChargeBound

/-! Uniform transition from the arithmetic weight to an integral.
The common multiple can be arbitrarily large relative to the box. -/
namespace Egyptian.WindowMean
open Egyptian.Harmonic Egyptian.HarmonicTail Egyptian.FactorTree
open Egyptian.HarmonicClass Egyptian.DarbouxWindow Egyptian.ClassError
set_option maxHeartbeats 2300000

variable {k a n B F M q : Nat} {J : Rat}

theorem widen (pa : 0 < a) {m : Nat} (h : n ≤ m) :
    hsum a n ≤ hsum a m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have t : 0 ≤ hsum (a+n) d :=
    sum_nonneg (by intro i hi _; exact Rat.le_of_lt (positive _ (by omega)))
  unfold hsum at *
  rw [join]
  grind

theorem harmonic_bound (q : Nat) : hsum 1 (2^q) ≤ ↑(q+1) := by
  induction q with
  | zero => simpa using (h_range (a:=1) (n:=1) (by decide) (by decide)).2
  | succ q ih =>
    have h := (h_range (a:=1+2^q) (n:=2^q) (Nat.le_add_right _ _) (Nat.le_add_left _ _)).2
    unfold hsum at *
    rw [Nat.pow_succ,Nat.mul_two,join,Rat.natCast_add (q+1) 1]
    grind

theorem expand (pk : 0 < k) (pa : 0 < a) (len : n ≤ a) (fin : a+n ≤ B)
    (win : Inside a n J) (T : Nat) {ps : List Nat} (v : Valid ps k) :
    Near (weighted a n (fun t => cell k T 1 t * live ps t))
      (J * recp k * euler ps) (2*recp a * hsum 1 B + recp B) := by
  have h := DivisorExpansion.tree (i:=1) (by rw [Nat.mul_one]; exact v)
    pk Nat.one_pos (by simp) pa len fin win T
  have z := ChargeBound.total pa (by omega : 0 < B) v
  simp only [DivisorExpansion.sum,DivisorExpansion.main,invOne,Rat.one_mul,Rat.mul_one] at h
  unfold Near at *
  grind

def Large (B M : Nat) := 0 < M ∧ ∀ t, 0 < t → t ≤ B → t ∣ M

theorem replace_weight (pk : 0 < k) (pa : 0 < a) (fin : a+n ≤ B)
    (h : Large B M) (T : Nat) :
    weighted a n (factorsWeight k T) =
    recp k * weighted a n (fun t => cell k T 1 t * live (FirstDensity.factors k M) t) := by
  unfold weighted mass
  rw [← Selberg.smul]
  apply Selberg.congr
  intro t ht
  rw [List.mem_range'_1] at ht
  have pt : 0 < t := by omega
  rw [as_weight pk h.1 pt (h.2 _ pt (by omega))]
  grind

def allowance (k a B : Nat) := recp k * (2*recp a * hsum 1 B + recp B)

theorem mean (pk : 0 < k) (pa : 0 < a) (len : n ≤ a) (fin : a+n ≤ B)
    (win : Inside a n J) (h : Large B M) (T : Nat) :
    Near (weighted a n (factorsWeight k T)) (J * LinearBlock.density k M)
      (allowance k a B) := by
  rw [replace_weight pk pa fin h,density_eq pk h.1]
  have g := ClassError.scale (Rat.le_of_lt (positive k pk))
    (expand pk pa len fin win T (factors_valid k h.1))
  unfold allowance
  rw [show J * (recp k * (recp k * euler (FirstDensity.factors k M))) =
    recp k * (J * recp k * euler (FirstDensity.factors k M)) by grind]
  exact g

theorem error_bound (pk : 0 < k) (pf : 0 < F) (lo : F ≤ a) (hq : 2*F ≤ 2^q) :
    allowance k a (2*F) ≤ recp k * (recp F * (2*(↑(q+1):Rat)+1)) := by
  have g := Rat.le_trans (widen Nat.one_pos hq) (harmonic_bound q)
  have d := decreasing pf lo
  have e := decreasing pf (show F ≤ 2*F by omega)
  have r := Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt (positive a (by omega)))
  have t := Rat.mul_le_mul_of_nonneg_right d (Rat.natCast_nonneg (a:=q+1))
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (positive k pk))
  grind

#print axioms harmonic_bound
#print axioms replace_weight
#print axioms mean
#print axioms error_bound
end Egyptian.WindowMean
