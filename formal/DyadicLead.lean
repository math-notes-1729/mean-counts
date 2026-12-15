import EulerLead
import SievedBox

/-! Uniform dyadic bounds for the three harmonic lengths. The product
over the primes not in Y! is estimated separately. -/
namespace Egyptian.RectangleAbel
open Egyptian.Harmonic Egyptian.Density Egyptian.Fourth Egyptian.Enclosures
open Egyptian.DyadicCut Egyptian.ClassError
set_option maxHeartbeats 2100000
variable {Y k A D F cut : Nat}

def Wide (k A : Nat) := 2*k ≤ A ∧ ∃ B, 0 < B ∧ A=2*B

theorem Wide.pos (h : Wide k A) : 0 < A := by obtain ⟨_,_,_,rfl⟩ := h;omega

theorem block_between (pk : 2 ≤ k) (ny : 2*k ≤ Y) (h : Wide k A) :
    lower k Y ≤ hsum A A ∧ hsum A A ≤ upper k Y := by
  obtain ⟨a,B,p,rfl⟩ := h
  obtain ⟨u,v⟩ := dyadic_block p Y
  have t := decreasing (show 0 < k by omega) (show k ≤ 2*k by omega)
  have c := decreasing (show 0 < 2*k by omega) a
  have d := decreasing (show 0 < 2*k by omega) (show 2*k ≤ Y+1 by omega)
  have z : 2*recp (2*k) = recp k := by
    have w := inverse (2*k) (by omega)
    have e := inverse k (by omega)
    rw [Rat.natCast_mul] at w
    have g := positive k (by omega)
    have r : (0:Rat) < ↑k := Rat.natCast_pos.mpr (by omega)
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ r <;> grind
  have g := positive k (by omega)
  unfold block at *
  unfold lower upper
  grind

theorem prod3 {l v x y z : Rat} (p : 0 ≤ l) (h : l ≤ x ∧ x ≤ v)
    (g : l ≤ y ∧ y ≤ v) (t : l ≤ z ∧ z ≤ v) :
    l^3 ≤ x*y*z ∧ x*y*z ≤ v^3 := by
  have q := Rat.le_trans p h.1
  have b := Rat.le_trans p g.1
  have c := Rat.le_trans p t.1
  have w := Rat.le_trans q h.2
  have r := Rat.mul_nonneg w w
  have a := Rat.mul_nonneg p p
  have u := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.1 p)
    (Rat.mul_le_mul_of_nonneg_left g.1 q)
  have i := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h.2 b)
    (Rat.mul_le_mul_of_nonneg_left g.2 w)
  have e := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left t.1 a)
    (Rat.mul_le_mul_of_nonneg_right u c)
  have j := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right i c)
    (Rat.mul_le_mul_of_nonneg_left t.2 r)
  grind

theorem dyadic_main (pk : 2 ≤ k) (ny : 2*k ≤ Y) (big : Y ≤ cut)
    (a : Wide k A) (b : Wide k D) (t : Wide k F) :
    let u := PrimeCut.product (modulus Y) cut * (block F * block A * block D)
    small k Y ≤ u ∧ u ≤ large k Y := by
  have ⟨l,ll,_,_⟩ := nonneg_bounds pk ny
  have g := prod3 l (block_between pk ny t) (block_between pk ny a) (block_between pk ny b)
  have h := zeta_gap (by omega : 0 < Y) big
  have e := decreasing (by omega : 0 < k) (by omega : k ≤ Y)
  have z := (PrimeCut.unit (modulus Y) cut).1
  have f := Rat.mul_nonneg (Rat.mul_nonneg l l) l
  have w : 0 ≤ lower k Y ^ 3 := by grind
  have q : 0 ≤ upper k Y ^ 3 := Rat.le_trans w (Rat.le_trans g.1 g.2)
  have d := Rat.mul_le_mul_of_nonneg_left g.1 z
  have v := Rat.mul_le_mul_of_nonneg_left g.2 z
  have lo : 1-recp k ≤ PrimeCut.product (modulus Y) cut := by unfold Near at h;grind
  have hi : PrimeCut.product (modulus Y) cut ≤ 1+recp k := by unfold Near at h;grind
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lo w) d,
    Rat.le_trans v (Rat.mul_le_mul_of_nonneg_right hi q)⟩

#print axioms Wide.pos
#print axioms block_between
#print axioms prod3
#print axioms dyadic_main
end Egyptian.RectangleAbel
