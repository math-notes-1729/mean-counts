import PrimeCut

/-! Effective convergence of the Euler factor.  The lower estimate
uses the product over all integers from 2 through n. -/
namespace Egyptian.PrimeCut
open Egyptian.Harmonic Egyptian.ClassError Egyptian.Enclosures
set_option maxHeartbeats 2000000
variable {b k n : Nat}

theorem start (k : Nat) : product k 0 = 1 := by
  change FactorTree.euler [] = 1
  decide +kernel

theorem unit (k n : Nat) : 0 ≤ product k n ∧ product k n ≤ 1 := by
  induction n with
  | zero => rw [start];decide +kernel
  | succ n ih =>
    rw [step]
    split
    · have u := Rat.le_of_lt (positive (n+1) (Nat.succ_pos _))
      have s := Rat.mul_nonneg u u
      have a := atMostOne (Nat.succ_pos n)
      have h := times u a
      exact ⟨Rat.mul_nonneg (by grind) ih.1,
        Rat.le_trans (times (show 0 ≤ 1-recp (n+1)*recp (n+1) by grind) ih.2) (by grind)⟩
    · exact ih

theorem telescope (pn : 0 < n) :
    (1-recp (n+1)*recp (n+1))*(1+recp n) = 1+recp (n+1) := by
  have a := inverse n pn
  have b := inverse (n+1) (Nat.succ_pos _)
  rw [Rat.natCast_add] at b
  grind

theorem lower (k : Nat) (pn : 0 < n) :
    1+recp n ≤ 2*product k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [step]
      have h : Finite.prime 1 ≠ true := by decide +kernel
      rw [ite_eq_right (by simp [h]),invOne,start k]
      decide +kernel
    | succ n =>
      have g := ih (Nat.succ_pos _)
      have e := decreasing (Nat.succ_pos n) (Nat.le_succ _)
      have u := Rat.le_of_lt (positive (n+2) (Nat.succ_pos _))
      have a := atMostOne (Nat.succ_pos (n+1))
      have h := times u a
      have m := Rat.mul_le_mul_of_nonneg_left g
        (show 0 ≤ 1-recp (n+2)*recp (n+2) by grind)
      rw [telescope (Nat.succ_pos _)] at m
      rw [step]
      split <;> grind

theorem tail (k : Nat) (pb : 0 < b) (h : b ≤ n) :
    product k n ≤ product k b ∧ product k b-product k n ≤ recp b - recp n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => simp;grind
  | succ m ih =>
    rw [← Nat.add_assoc,step]
    have r := Rat.le_of_lt (positive (b+m+1) (Nat.succ_pos _))
    have w := ChargeBound.step (show 0 < b+m by omega)
    have z := Rat.mul_nonneg r r
    have v := Rat.mul_nonneg z (unit k (b+m)).1
    have f := times z (unit k (b+m)).2
    split <;> grind

theorem small (pb : 0 < b) {d : Nat} (le : d ≤ b) {x : Rat} (h : x ≤ recp b) :
    (↑d:Rat)*x ≤ 1 := by
  have u := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=d))
  have v := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr le)
    (Rat.le_of_lt (positive _ pb))
  rw [inverse b pb] at v
  grind

theorem cauchy (k : Nat) : CauchyQ (product k) := by
  refine fun d => ⟨d+1,fun m n hm hn => small (Nat.succ_pos d) (Nat.le_succ _) ?_⟩
  have a := (tail k (Nat.succ_pos _) hm).1
  have z := (tail k (Nat.succ_pos _) hn).2
  have p := positive n (by omega)
  grind

#print axioms unit
#print axioms lower
#print axioms tail
#print axioms cauchy
end Egyptian.PrimeCut
