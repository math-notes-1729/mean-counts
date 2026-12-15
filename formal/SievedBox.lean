import FourthAxis

namespace Egyptian.Fourth
open Egyptian.Harmonic Egyptian.SecondWindow Egyptian.SecondBoundary
open Egyptian.Enclosures Egyptian.Density
set_option maxHeartbeats 1800000

structure Good (m X i j t M k : Nat) : Prop where
  inside : Safe m X i j t M (2*k)
  A : Long M k (2^i)
  C : Long M k (2^j)
  D : Long M k (2^t)

def small (k Y : Nat) := (1-recp k)*(lower k Y)^3
def large (k Y : Nat) := (1+recp k)*(upper k Y)^3
def observedBox (m X i j t : Nat) (w : PeriodII.W) :=
  rect (2^i) (2^j) (2^t) (count m X w)

variable {M m X i j t k Y q : Nat}

theorem periodic_box {w : PeriodII.W} (p : PeriodII.Periodic M w) (b : Binary w)
    (pm : 0 < M) (pk : 2 ≤ k) (ny : 2*k ≤ Y) (h : Good m X i j t M k) :
    small k Y * ↑X * ↑(PeriodII.cycle M w) ≤
      (↑M:Rat)^4*(↑m*↑(observedBox m X i j t w)) ∧
    (↑M:Rat)^4*(↑m*↑(observedBox m X i j t w)) ≤
      large k Y * ↑X * ↑(PeriodII.cycle M w) := by
  have kp : 0 < k := by omega
  have lo : 0 ≤ 1-recp k := by
    have l := decreasing (by decide : 0 < 1) (by omega : 1 ≤ k)
    rw [show recp 1 = 1 by decide +kernel] at l
    grind
  have hi : 0 ≤ 1+recp k := by have := positive k kp; grind
  have r := aggregate (f := count m X w) (z := (↑m:Rat)*↑M)
    (Rat.mul_nonneg lo (Rat.natCast_nonneg (a := X)))
    (Rat.mul_nonneg hi (Rat.natCast_nonneg (a := X))) pm (rows p) pk ny h.A h.C h.D
    (by
      intro a c d ha hc hd
      have z := safe_interior h.inside (in_cell ha) (in_cell hc) (in_cell hd)
      have g := normalize kp (row_close p b pm kp z)
      exact multiply (mem_cell.mp (in_cell ha)).1 (mem_cell.mp (in_cell hc)).1
        (mem_cell.mp (in_cell hd)).1 g)
  rw [total_rows] at r
  unfold small large observedBox
  clear p b h
  grind

theorem cancel_four {x a l u d : Rat} (p : 0 < M)
    (e : (↑q:Rat)*a = (↑M:Rat)^4 * d)
    (h : l*a ≤ (↑M:Rat)^4*x ∧ (↑M:Rat)^4*x ≤ u*a) :
    l*d ≤ (↑q:Rat)*x ∧ (↑q:Rat)*x ≤ u*d := by
  have pm := natpos p
  have pp : 0 < (↑M:Rat)^4 := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact posmul (posmul (posmul pm pm) pm) pm
  have a1 := Rat.mul_le_mul_of_nonneg_left h.1 (show (0:Rat) ≤ ↑q from Rat.natCast_nonneg)
  have b1 := Rat.mul_le_mul_of_nonneg_left h.2 (show (0:Rat) ≤ ↑q from Rat.natCast_nonneg)
  rw [← Rat.mul_assoc,Rat.mul_comm _ l,Rat.mul_assoc,e] at a1
  rw [← Rat.mul_assoc (↑q:Rat) u,Rat.mul_comm _ u,Rat.mul_assoc u,e] at b1
  constructor <;> apply Rat.le_of_mul_le_mul_left _ pp <;> grind

/-- The actual interval, both endpoint conventions combined.
For the unrestricted sieve take b=q=1, r=0, keeping the true m. -/
theorem sieve_box (b r : Nat) (hq : q ∣ modulus Y) (pk : 2 ≤ k)
    (ny : 2*k ≤ Y) (h : Good m X i j t (modulus Y) k) :
    let N := observedBox m X i j t (PeriodII.sieve b q r Y)
    let d := density b q r Y
    small k Y * ↑X * d ≤ (↑q:Rat)*(↑m*↑N) ∧
      (↑q:Rat)*(↑m*↑N) ≤ large k Y * ↑X * d :=
  cancel_four (modulus_pos Y) (PeriodII.cycle_euler hq b r)
    (periodic_box (PeriodII.periodic (modulus Y) b q r)
      (PeriodII.zero_one (modulus Y) b q r) (modulus_pos Y) pk ny h)

#print axioms periodic_box
#print axioms cancel_four
#print axioms sieve_box
end Egyptian.Fourth
